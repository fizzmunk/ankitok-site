import base64
import hashlib
import html
import ipaddress
import json
import os
import platform
import re
import shutil
import socket
import ssl
import subprocess
import tempfile
import threading
import time
import traceback
import urllib.parse
import urllib.request
import uuid
import zipfile
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

from aqt import mw
from aqt.qt import QAction, QDesktopServices, QDialog, QUrl, QVBoxLayout, qconnect
try:
    from aqt.qt import Qt
except Exception:
    Qt = None
from aqt.utils import showInfo, showWarning

try:
    from aqt.utils import showText
except ImportError:  # in case a future Anki version no longer has it
    def showText(text, title="AnkiTok", copyBtn=False):
        showInfo(text, title=title)

try:
    from aqt.utils import askUser
except ImportError:  # in case a future Anki version no longer has it
    from aqt.qt import QMessageBox

    def askUser(text, parent=None):
        return QMessageBox.question(parent, "AnkiTok", text) == QMessageBox.StandardButton.Yes

from PyQt6.QtWebEngineWidgets import QWebEngineView

try:
    from PyQt6.QtWebEngineCore import QWebEnginePage, QWebEngineProfile
except ImportError:  # the window still works, you would just sign in each time
    QWebEnginePage = QWebEngineProfile = None

# An unusual port, so it rarely clashes with other programs
PORT = 38421

# The "web" folder inside this add-on holds the page (index.html)
WEB_FOLDER = os.path.join(os.path.dirname(__file__), "web")

# Where AnkiTok keeps its own data (login, ffmpeg). This is NOT inside the add-on
# folder, because Windows locks that folder while Anki runs and add-on updates fail.
OLD_DATA_FOLDER = os.path.join(os.path.dirname(__file__), "user_files")
try:
    DATA_FOLDER = os.path.join(mw.pm.base, "ankitok_data")
except Exception:
    DATA_FOLDER = OLD_DATA_FOLDER


# ---------------------------------------------------------------
# Talking to Anki. The page sends a question, this code answers it.
# ---------------------------------------------------------------

def run_on_main(func):
    """Anki may only be touched from its main thread. Run func there and wait."""
    done = threading.Event()
    box = {}

    def wrapper():
        try:
            box["result"] = func()
        except Exception as error:
            box["error"] = error
        finally:
            done.set()

    mw.taskman.run_on_main(wrapper)
    if not done.wait(60):
        raise Exception("Anki took too long to answer")
    if "error" in box:
        raise box["error"]
    return box["result"]


def find_cards(query):
    return list(mw.col.find_cards(query))


def cards_info(card_ids):
    infos = []
    for card_id in card_ids:
        try:
            card = mw.col.get_card(card_id)
        except Exception:
            continue  # skip cards that no longer exist
        note = card.note()
        fields = {}
        for order, name in enumerate(note.keys()):
            fields[name] = {"value": note[name], "order": order}
        infos.append({
            "cardId": card.id,
            "noteId": card.nid,
            "deckName": mw.col.decks.name(card.did),
            "type": card.type,
            "queue": card.queue,
            "due": card.due,
            "interval": card.ivl,
            "reps": card.reps,
            "fields": fields,
        })
    return infos


def answer_cards(answers):
    results = []
    for answer in answers:
        card = mw.col.get_card(answer["cardId"])
        ease = int(answer["ease"])  # 1 Again, 2 Hard, 3 Good, 4 Easy
        card.start_timer()
        sched = mw.col.sched
        if hasattr(sched, "build_answer") and hasattr(sched, "get_scheduling_states"):
            states = sched.get_scheduling_states(card.id)
            built = sched.build_answer(card=card, states=states, rating=ease - 1)
            sched.answer_card(built)
        else:
            sched.answerCard(card, ease)  # older Anki versions
        results.append(True)
    return results


def card_due_ts(card):
    """When Anki will show this card next, as a Unix time in seconds (None if it can't tell)."""
    try:
        if card.queue == 1:      # learning: due is already a time
            return int(card.due)
        if card.queue in (2, 3):  # review / day-learning: due is a day number
            today = getattr(mw.col.sched, "today", None)
            if today is not None:
                return int(time.time() + (card.due - today) * 86400)
    except Exception:
        pass
    return None


def answer_post_card(post_id, ease):
    """Rates the Anki card made from a community post (the same as pressing Again/Hard/Good/Easy in Anki)."""
    post_id = re.sub(r"[^A-Za-z0-9\-]", "", str(post_id or ""))
    ease = int(ease)
    if not post_id or ease not in (1, 2, 3, 4):
        return {"ok": False, "reason": "bad request"}
    notes = notes_for_post(post_id)
    if not notes:
        return {"ok": False, "reason": "not in Anki"}
    cards = mw.col.get_note(notes[0]).cards()
    if not cards:
        return {"ok": False, "reason": "no card"}
    answer_cards([{"cardId": cards[0].id, "ease": ease}])
    return {"ok": True, "dueAt": card_due_ts(mw.col.get_card(cards[0].id))}


def find_media_file(media_dir, filename):
    """Return (name, path) of an existing media file, or None."""
    safe_name = os.path.basename(filename or "")
    path = os.path.join(media_dir, safe_name)
    if safe_name and os.path.isfile(path):
        return safe_name, path
    # Try again without characters Anki never allows in file names, such as [ ] and :
    # (this is what AnkiConnect did quietly, so cards written like [name.webm] still work)
    cleaned = re.sub(r'[\[\]<>:"/\\?*^|\x00-\x1f]', "", safe_name)
    cleaned_path = os.path.join(media_dir, cleaned)
    if cleaned and os.path.isfile(cleaned_path):
        return cleaned, cleaned_path
    return None


def read_media_file(media_dir, filename):
    """Return a media file as base64 text. If it is missing, explain in detail why."""
    found = find_media_file(media_dir, filename)
    if found:
        with open(found[1], "rb") as handle:
            return base64.b64encode(handle.read()).decode("ascii")

    # Not found: gather clues so the problem can be tracked down
    safe_name = os.path.basename(filename or "")
    try:
        names = os.listdir(media_dir)
        similar = [n for n in names if n.lower()[:10] == safe_name.lower()[:10]][:5]
        folder_info = "folder exists, %d files" % len(names)
    except Exception as error:
        similar = []
        folder_info = "folder problem: %s" % error
    raise Exception(
        "looked for %r in %r (%s). Similar names there: %r"
        % (safe_name, media_dir, folder_info, similar)
    )


def handle_action(action, params):
    if action == "findCards":
        return run_on_main(lambda: find_cards(params["query"]))
    if action == "cardsInfo":
        return run_on_main(lambda: cards_info(params["cards"]))
    if action == "answerCards":
        return run_on_main(lambda: answer_cards(params["answers"]))
    if action == "answerPost":
        return run_on_main(lambda: answer_post_card(params.get("postId"), params.get("ease")))
    if action == "deckStats":
        return run_on_main(deck_stats)
    if action == "createDeck":
        return run_on_main(lambda: create_deck(params.get("name")))
    if action == "listDecks":
        return run_on_main(list_decks)
    if action == "listAddedPosts":
        return run_on_main(list_added_posts)
    if action == "trimUpload":
        return trim_upload(params["token"], params["start"], params["end"], params.get("speed", 1.0), params.get("crop"), params.get("overlays"))
    if action == "welcomeStatus":
        return welcome_status(bool(params.get("markSeen")))
    if action == "lookupWord":
        return lookup_word(params.get("word"), params.get("source"), params.get("target"))
    if action == "wordAudio":
        return word_audio(params.get("word"), params.get("language"))
    if action == "translateLines":
        return translate_lines(params.get("lines"), params.get("source"), params.get("target"), bool(params.get("reading")))
    if action == "embeddedSubtitles":
        return embedded_subtitles(params["token"])
    if action == "convertUpload":
        return convert_upload(params["token"])
    if action == "createNote":
        return create_note_from_upload(params)
    if action == "addPost":
        return add_post_to_anki(params)
    if action == "setCardRating":
        return run_on_main(lambda: set_card_rating(params["noteId"], params["rating"]))
    if action == "toggleFullscreen":
        return run_on_main(toggle_fullscreen)
    if action == "recChunk":
        return rec_chunk(params)
    if action == "recFinish":
        return rec_finish()
    if action == "recNativeStart":
        return rec_native_start()
    if action == "recNativeFinish":
        return rec_native_finish(params)
    if action == "recMode":
        _rec_state["mode"] = params.get("mode")
        return {}
    if action == "recInfo":
        try:
            from PyQt6.QtCore import QT_VERSION_STR, PYQT_VERSION_STR
        except Exception:
            QT_VERSION_STR = PYQT_VERSION_STR = "?"
        return {"qt": QT_VERSION_STR, "pyqt": PYQT_VERSION_STR, "pick": _rec_state.get("pick", "never asked")}
    if action == "deleteDeck":
        return run_on_main(lambda: delete_deck(params["name"]))
    if action == "updateCardFields":
        keywords = params.get("keywords")
        if keywords:   # new pictures / clips for keywords are written to files first (off the main thread)
            temp_dir = tempfile.mkdtemp(prefix="ankitok_")
            try:
                prepare_keyword_images(keywords, temp_dir)
                prepare_keyword_audio(keywords, temp_dir, params.get("language"), params.get("subtitle") or "")
                return run_on_main(lambda: update_card_fields(params["noteId"], params))
            finally:
                shutil.rmtree(temp_dir, ignore_errors=True)
        return run_on_main(lambda: update_card_fields(params["noteId"], params))
    if action == "replaceCardVideo":
        return replace_card_video(params["noteId"], params["token"])
    if action == "moveCard":
        return run_on_main(lambda: move_card_note(params["noteId"], params["deck"]))
    if action == "setCardPostId":
        return run_on_main(lambda: set_card_post_id(params["noteId"], params["postId"]))
    if action == "setCardThumb":
        return run_on_main(lambda: set_card_thumb(params["noteId"], params.get("image")))
    if action == "cardThumbs":
        return run_on_main(lambda: get_card_thumbs(params.get("noteIds")))
    if action == "deleteCard":
        return run_on_main(lambda: delete_card_note(params["noteId"]))
    if action == "setDeckThumb":
        return run_on_main(lambda: set_deck_thumb(params["name"], params.get("image")))
    if action == "renameDeck":
        return run_on_main(lambda: rename_deck(params["name"], params["newName"]))
    if action == "setDeckColor":
        return run_on_main(lambda: set_deck_color(params["name"], params.get("color")))
    if action == "setDeckVisibility":
        return run_on_main(lambda: set_deck_visibility(params["name"], params["visibility"]))
    if action == "deckOptions":
        return run_on_main(lambda: open_deck_options(params["name"]))
    if action == "openBrowse":
        return run_on_main(lambda: open_browse(params.get("query")))
    if action == "editCard":
        # Opens Anki's Add (create) window for this card's deck and note type, with its text filled in
        return run_on_main(lambda: open_add_window(int(params["cardId"])))
    if action == "openStats":
        # Opens Anki's own Statistics window
        return run_on_main(lambda: mw.onStats())
    if action == "retrieveMediaFile":
        media_dir = run_on_main(lambda: mw.col.media.dir())
        return read_media_file(media_dir, params["filename"])
    raise Exception("unsupported action: " + str(action))


# ---------------------------------------------------------------
# Add to Anki: turn a community post into a real Anki card
# ---------------------------------------------------------------

ALLOW_PRIVATE_URLS = False          # only changed by tests
MAX_DOWNLOAD_BYTES = 300 * 1024 * 1024
NOTETYPE_NAME = "AnkiTok"
ADD_DECK_NAME = "AnkiTok"
POST_FILE_PATTERN = re.compile(r"_ankitok_([A-Za-z0-9\-]+)\.(?:webm|mp4|mov|m4v|mkv)")


def check_public_url(url):
    """Only plain web links to public servers are allowed."""
    parts = urllib.parse.urlparse(url or "")
    if parts.scheme not in ("http", "https") or not parts.hostname:
        raise Exception("only http(s) video links can be added")
    if ALLOW_PRIVATE_URLS:
        return
    for info in socket.getaddrinfo(parts.hostname, None):
        address = ipaddress.ip_address(info[4][0])
        if address.is_private or address.is_loopback or address.is_link_local or address.is_reserved or address.is_multicast:
            raise Exception("that video link points to a private address")


class SafeRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        check_public_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def guess_video_extension(url, content_type):
    path = urllib.parse.urlparse(url).path.lower()
    for ext in (".webm", ".mp4", ".mov", ".m4v", ".mkv"):
        if path.endswith(ext):
            return ext
    if "webm" in (content_type or ""):
        return ".webm"
    if "quicktime" in (content_type or ""):
        return ".mov"
    return ".mp4"


def download_video(url, folder):
    check_public_url(url)
    opener = urllib.request.build_opener(SafeRedirectHandler())
    request = urllib.request.Request(url, headers={"User-Agent": "AnkiTok"})
    with opener.open(request, timeout=60) as response:
        ext = guess_video_extension(url, response.headers.get("Content-Type", ""))
        path = os.path.join(folder, "download" + ext)
        total = 0
        with open(path, "wb") as handle:
            while True:
                chunk = response.read(1024 * 1024)
                if not chunk:
                    break
                total += len(chunk)
                if total > MAX_DOWNLOAD_BYTES:
                    raise Exception("the video is too large (over 300 MB)")
                handle.write(chunk)
    return path, ext


RATING_FIELD = "Rating"
RATING_LEVELS = ("general", "mature", "explicit")


def clean_rating(value):
    value = str(value or "").strip().lower()
    return value if value in RATING_LEVELS else ""


TIMING_FIELD = "Timing"      # subtitle timing, stored as JSON: [{"start":0,"end":2.5,"text":"..."}]
ROMAJI_FIELD = "Romaji"      # the sentence in romaji (Japanese cards), one line per sentence
DESCRIPTION_FIELD = "Description"   # the caption shown on the post once the card is public (kept even while it is private)
LEVEL_FIELD = "Level"                # "" = work the level tag out automatically, "none", or "1" .. "5" for #jlpt1 .. #jlpt5
EXTRA_FIELDS = (RATING_FIELD, TIMING_FIELD, ROMAJI_FIELD, DESCRIPTION_FIELD, LEVEL_FIELD)


def clean_level(value):
    value = str(value or "").strip().lower()
    return value if value in ("none", "1", "2", "3", "4", "5") else ""



# ---------------------------------------------------------------
# How an AnkiTok card looks inside Anki (front, back, and styling)
# ---------------------------------------------------------------

CARD_DESIGN_MARK = "ankitok-card-v4"

CARD_JS = r"""<script>
(function(){
  // Anki shows the answer in the same page as the question: stop what the question side left running (its video and listeners)
  try { if (window.__akStop) window.__akStop(); } catch (e) {}
  var root = document.documentElement;
  function $(i){ return document.getElementById(i); }
  try { if (localStorage.getItem('akDark') === '1') root.classList.add('ak-dark'); } catch (e) {}
  function label(){
    var dark = root.classList.contains('ak-dark'), bs = document.querySelectorAll('.ak-mode');
    for (var i = 0; i < bs.length; i++) bs[i].textContent = dark ? '☀  Light mode' : '☾  Dark mode';
  }
  window.akToggle = function(){
    var on = root.classList.toggle('ak-dark');
    try { localStorage.setItem('akDark', on ? '1' : '0'); } catch (e) {}
    label();
  };
  label();
  function esc(s){ return String(s == null ? '' : s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;'); }
  function trim(s){ return String(s || '').replace(/^\s+|\s+$/g, ''); }
  function lines(id){
    var el = $(id); if (!el) return [];
    var h = el.innerHTML.replace(/<br\s*\/?>/gi, '\n').replace(/<\/(div|p)>/gi, '\n');
    var t = document.createElement('div'); t.innerHTML = h;
    var parts = (t.textContent || '').split(/\n+/), out = [];
    for (var k = 0; k < parts.length; k++) if (parts[k].replace(/\s+/g, '')) out.push(trim(parts[k]));
    return out;
  }
  function guessLang(t){
    if (/[぀-ヿ]/.test(t)) return 'ja-JP';
    if (/[가-힯]/.test(t)) return 'ko-KR';
    if (/[一-鿿]/.test(t)) return 'zh-CN';
    if (/[Ѐ-ӿ]/.test(t)) return 'ru-RU';
    return '';
  }
  function speak(text){
    try {
      var u = new SpeechSynthesisUtterance(text), l = guessLang(text); if (l) u.lang = l;
      window.speechSynthesis.cancel(); window.speechSynthesis.speak(u);
    } catch (e) {}
  }

  // ---- data: the timing (with the creator's animation), the keywords ----
  var timing = [], clip = null;
  try { var tt = ($('akTim') || {}).textContent || ''; if (tt.replace(/\s+/g, '')) { var tj = JSON.parse(tt); if (tj && tj.length) timing = tj; } } catch (e) {}
  for (var ci = 0; ci < timing.length; ci++) { if (timing[ci] && timing[ci].clip) { clip = timing[ci].clip; break; } }
  var pm = {};
  for (var q0 = 0; q0 < timing.length; q0++) if (timing[q0] && timing[q0].pm) { pm = timing[q0].pm; break; }
  var st = { c: '#ffffff', o: '#000000', f: 'sans', s: 6, j: 0.6, b: 1, bg: 0, rm: 0 };
  if (pm.st) for (var sk in pm.st) st[sk] = pm.st[sk];
  function byT(a, b){ return a.t - b.t; }
  var popKeys = (pm.p || []).filter(function(k){ return k && isFinite(k.t) && isFinite(k.x) && isFinite(k.y); }).sort(byT);
  var camKeys = (pm.cam || []).filter(function(k){ return k && isFinite(k.t) && isFinite(k.x) && isFinite(k.y) && isFinite(k.z); }).sort(byT);
  var camR = +pm.car > 0 ? +pm.car : 0;
  var romL = lines('akRoSrc');

  var kws = [];
  var kwSrc = $('akKwSrc');
  if (kwSrc) {
    var items = kwSrc.innerHTML.split(/<br\s*\/?>/i);
    for (var ii = 0; ii < items.length; ii++) {
      var tmp = document.createElement('div'); tmp.innerHTML = items[ii];
      var f = (tmp.textContent || '').split('|');
      for (var z = 0; z < f.length; z++) f[z] = trim(f[z]);
      if (f[0]) kws.push(f);
    }
  }
  var words = [];
  for (var wi = 0; wi < kws.length; wi++) words.push({ w: kws[wi][0], i: wi });
  words.sort(function(a, b){ return b.w.length - a.w.length; });
  var kwRe = null;
  if (words.length) {
    var pats = [];
    for (var pi = 0; pi < words.length; pi++) pats.push(words[pi].w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
    try { kwRe = new RegExp(pats.join('|'), 'g'); } catch (e) { kwRe = null; }
  }
  function kwIndex(w){ for (var i = 0; i < kws.length; i++) if (kws[i][0] === w) return i; return -1; }
  function tagged(text){   // the sentence, with the keywords glowing (tap one to jump to its breakdown)
    if (!kwRe) return esc(text);
    var out = '', last = 0, m; kwRe.lastIndex = 0;
    while ((m = kwRe.exec(text)) !== null) {
      if (!m[0]) { kwRe.lastIndex++; continue; }
      out += esc(text.slice(last, m.index)) + '<span class="ak-kwtag" data-i="' + kwIndex(m[0]) + '">' + esc(m[0]) + '</span>';
      last = m.index + m[0].length;
    }
    return out + esc(text.slice(last));
  }

  // ---- the video ----
  var frame = $('akFrame'), box = $('akVideo'), v = null, ro2 = null;
  var layer = document.createElement('div'); layer.className = 'ak-layer'; layer.style.display = 'none';
  var sub = document.createElement('div'); sub.className = 'ak-sub'; layer.appendChild(sub);
  var src = $('akSrc');
  if (src && box) {
    var mm = /[^\[\]:\/\\\s]+\.(webm|mp4|mov|m4v|mkv)/i.exec(src.textContent || '');
    if (mm) {
      v = document.createElement('video');
      v.src = mm[0]; v.controls = true; v.autoplay = true; v.loop = !clip; v.setAttribute('playsinline', '');
      box.appendChild(v); if (frame) frame.appendChild(layer);
    }
  }
  var FONTS = { sans: 'inherit', impact: 'Impact, "Arial Black", sans-serif', rounded: '"Arial Rounded MT Bold", "Trebuchet MS", sans-serif', serif: 'Georgia, "Times New Roman", serif', hand: '"Comic Sans MS", "Marker Felt", cursive', mono: '"Courier New", monospace' };
  var CAM_OK = false; try { CAM_OK = !!(window.CSS && CSS.supports && CSS.supports('object-view-box', 'inset(0%)')); } catch (e) {}
  var vbox = null;
  function camView(t){
    var keys = camKeys; if (!keys.length) return null;
    if (t < keys[0].t - 0.001) return keys[0].k ? { x: keys[0].x, y: keys[0].y, z: keys[0].z } : { x: .5, y: .5, z: 1 };
    var a = keys[0], b = null, i;
    for (i = 0; i < keys.length; i++) { if (keys[i].t <= t + 0.001) a = keys[i]; else { b = keys[i]; break; } }
    var kf = !!(a.k || (b && b.k));
    if (!b || (b.t - a.t > 0.35 && !kf)) return { x: a.x, y: a.y, z: a.z };
    var f = (t - a.t) / Math.max(0.001, b.t - a.t); if (kf) f = f * f * (3 - 2 * f);
    return { x: a.x + (b.x - a.x) * f, y: a.y + (b.y - a.y) * f, z: a.z + (b.z - a.z) * f };
  }
  function camApply(view){
    if (!CAM_OK || !v) return;
    var R = camR;
    if (!view || (Math.abs(view.z - 1) <= 0.01 && !R)) { if (v.style.objectViewBox) v.style.objectViewBox = ''; vbox = null; return; }
    var A = v.videoWidth && v.videoHeight ? v.videoWidth / v.videoHeight : 16 / 9; R = R > 0 ? R : A;
    var z = Math.min(4, Math.max(0.25, +view.z || 1)), w = 1, h = 1;
    if (R >= A) h = A / R; else w = R / A; w /= z; h /= z;
    var cx = Math.min(1.5, Math.max(-0.5, +view.x)), cy = Math.min(1.5, Math.max(-0.5, +view.y)), l = cx - w / 2, tp = cy - h / 2;
    function p(n){ return (n * 100).toFixed(2) + '%'; }
    v.style.objectViewBox = 'inset(' + p(tp) + ' ' + p(1 - w - l) + ' ' + p(1 - h - tp) + ' ' + p(l) + ')';
    vbox = (v.videoWidth && v.videoHeight) ? { w: w * v.videoWidth, h: h * v.videoHeight } : null;
  }
  function pictureRect(){   // where the picture really is inside the video element
    var W = v.clientWidth, H = v.clientHeight; if (!W || !H) return null;
    var vw = v.videoWidth, vh = v.videoHeight; if (vbox) { vw = vbox.w; vh = vbox.h; }
    if (!vw || !vh) return { l: 0, t: 0, w: W, h: H };
    var k = Math.min(W / vw, H / vh), w = vw * k, h = vh * k;
    return { l: (W - w) / 2, t: (H - h) / 2, w: w, h: h };
  }
  function applyStyle(el, s, w){
    var px = Math.max(8, w * s.s / 100); el.style.setProperty('--pj', s.j || 0.6); if (s.r) el.style.setProperty('--pr', s.r); else el.style.removeProperty('--pr'); if (s.jc) el.style.setProperty('--pjc', s.jc); else el.style.removeProperty('--pjc'); if (s.rc) el.style.setProperty('--prc', s.rc); else el.style.removeProperty('--prc');
    el.style.fontSize = px + 'px'; el.style.color = s.c; el.style.fontFamily = FONTS[s.f] || FONTS.sans; el.style.fontWeight = s.b ? '800' : '500';
    if (s.bg) { el.style.background = 'rgba(0,0,0,.62)'; el.style.padding = (px * .18) + 'px ' + (px * .45) + 'px'; el.style.borderRadius = (px * .35) + 'px'; el.style.webkitTextStroke = '0'; el.style.textShadow = 'none'; }
    else { el.style.background = 'none'; el.style.padding = '0 4px'; el.style.borderRadius = '0'; el.style.webkitTextStroke = Math.max(1, px / 9) + 'px ' + s.o; el.style.paintOrder = 'stroke fill'; el.style.textShadow = '0 ' + Math.max(1, px / 14) + 'px ' + Math.max(2, px / 5) + 'px rgba(0,0,0,.45)'; }
  }
  function place(el, x, y, w, h){
    var hw = el.offsetWidth / 2, hh = el.offsetHeight / 2;
    var cx = Math.min(Math.max(x * w, hw + 2), Math.max(hw + 2, w - hw - 2)), cy = Math.min(Math.max(y * h, hh + 2), Math.max(hh + 2, h - hh - 44));
    el.style.transform = 'translate(' + (cx - hw) + 'px,' + (cy - hh) + 'px)';
  }
  function popPos(t){
    var k = null; for (var i = 0; i < popKeys.length; i++) { if (popKeys[i].t <= t + 0.001) k = popKeys[i]; else break; }
    return k ? { x: k.x, y: k.y, h: k.h ? 1 : 0 } : { x: 0.5, y: 0.82, h: 0 };
  }

  // ---- which of the three lines show on the video (Original / Romaji / Translation) ----
  var back = !!$('akBack'), subKey = back ? 'akSubB' : 'akSubF';
  var subs = back ? { t: 1, r: 0, e: 1 } : { t: 0, r: 0, e: 0 };
  try { var sv = JSON.parse(localStorage.getItem(subKey) || 'null'); if (sv) subs = { t: sv.t ? 1 : 0, r: sv.r ? 1 : 0, e: sv.e ? 1 : 0 }; } catch (e) {}
  var chips = $('akChips');
  function chipsPaint(){ if (!chips) return; var bs = chips.querySelectorAll('button'); for (var i = 0; i < bs.length; i++) bs[i].className = 'ak-chip' + (subs[bs[i].getAttribute('data-k')] ? ' on' : ''); }
  if (chips && timing.length) {
    var defs = [['t', 'Original'], ['r', 'Romaji'], ['e', 'Translation']];
    for (var di = 0; di < defs.length; di++) {
      if (defs[di][0] === 'r' && !romL.length) continue;
      var cb = document.createElement('button'); cb.type = 'button'; cb.setAttribute('data-k', defs[di][0]); cb.textContent = defs[di][1];
      cb.onclick = function(){ var k = this.getAttribute('data-k'); subs[k] = subs[k] ? 0 : 1; try { localStorage.setItem(subKey, JSON.stringify(subs)); } catch (e) {} chipsPaint(); paint(); };
      chips.appendChild(cb);
    }
    chipsPaint();
  } else if (chips) chips.style.display = 'none';

  // ---- the answer: the whole sentence, then the one being said, keywords lit ----
  var jpL = lines('akSubSrc'), enL = lines('akTrSrc'), nS = jpL.length;
  var linked = nS > 0 && timing.length === nS && (!romL.length || romL.length === nS) && (!enL.length || enL.length === nS);
  var ans = $('akAns');
  if (ans && back) {
    var h = '';
    if (linked) {
      var full = '', cj = '', cr = '', ce = '';
      for (var s = 0; s < nS; s++) {
        full += '<span class="ak-s" data-s="' + s + '">' + tagged(jpL[s]) + '</span> ';
        cj += '<span class="ak-s ak-c' + (s === 0 ? ' cur' : '') + '" data-s="' + s + '">' + tagged(jpL[s]) + '</span>';
        if (romL.length) cr += '<span class="ak-c' + (s === 0 ? ' cur' : '') + '">' + esc(romL[s]) + '</span>';
        if (enL.length) ce += '<span class="ak-c' + (s === 0 ? ' cur' : '') + '">' + esc(enL[s]) + '</span>';
      }
      h = '<div class="ak-ja ak-full">' + full + '</div><div class="ak-cur"><div class="ak-ja">' + cj + '</div>' +
          (cr ? '<div class="ak-ro">' + cr + '</div>' : '') + (ce ? '<div class="ak-en">' + ce + '</div>' : '') + '</div>';
    } else {
      h = '<div class="ak-ja ak-lines">' + tagged(jpL.join('\n')) + '</div>' +
          (romL.length ? '<div class="ak-ro ak-lines">' + esc(romL.join('\n')) + '</div>' : '') +
          (enL.length ? '<div class="ak-en ak-lines">' + esc(enL.join('\n')) + '</div>' : '');
    }
    ans.innerHTML = h;
  }
  function setSentence(i, speaking){
    if (!linked) return;
    var all = document.querySelectorAll('.ak-s'), a;
    for (a = 0; a < all.length; a++) { if (speaking && all[a].getAttribute('data-s') === String(i)) all[a].classList.add('speaking'); else all[a].classList.remove('speaking'); }
    if (i >= 0) {
      var cs = document.querySelectorAll('.ak-c');
      for (a = 0; a < cs.length; a++) {
        var sib = cs[a].parentNode.children, idx = -1;
        for (var b = 0; b < sib.length; b++) if (sib[b] === cs[a]) idx = b;
        if (idx === i) cs[a].classList.add('cur'); else cs[a].classList.remove('cur');
      }
    }
  }
  function light(idx, on){
    var all = document.querySelectorAll('.ak-s[data-s="' + idx + '"]');
    for (var a = 0; a < all.length; a++) { if (on) all[a].classList.add('lit'); else all[a].classList.remove('lit'); }
  }
  function onOver(e){ var t = e.target; if (t && t.classList && t.classList.contains('ak-s')) light(t.getAttribute('data-s'), true); }
  function onOut(e){ var t = e.target; if (t && t.classList && t.classList.contains('ak-s')) light(t.getAttribute('data-s'), false); }
  document.addEventListener('mouseover', onOver); document.addEventListener('mouseout', onOut);

  // ---- keywords: a breakdown for each one; tapping a lit word in the sentence jumps to it ----
  var out = $('akKw');
  function breakdown(i){
    var f = kws[i], card = document.createElement('div'); card.className = 'ak-kw'; card.id = 'akKw_' + i;
    var head = document.createElement('div'); head.className = 'ak-kw-head';
    var w = document.createElement('span'); w.className = 'ak-kw-word'; w.textContent = f[0]; head.appendChild(w);
    if (f[1]) { var rd = document.createElement('span'); rd.className = 'ak-kw-read'; rd.textContent = f[1]; head.appendChild(rd); }
    if (f[6]) { var ro = document.createElement('span'); ro.className = 'ak-kw-read'; ro.textContent = f[6]; head.appendChild(ro); }
    card.appendChild(head);
    if (f[2]) { var d = document.createElement('div'); d.className = 'ak-kw-def'; d.textContent = f[2]; card.appendChild(d); }
    if (f[7] === '1') { var un = document.createElement('div'); un.className = 'ak-kw-unsure'; un.textContent = 'The creator is not sure about this meaning.'; card.appendChild(un); }
    if (f[3] && /^[\w.\-]+\.(jpg|png|webp)$/i.test(f[3])) { var im = document.createElement('img'); im.src = f[3]; card.appendChild(im); }
    if (f[5]) {
      var exs = f[5].split('¶');
      for (var x = 0; x < exs.length; x++) {
        var pr = exs[x].split('⟶'), t1 = trim(pr[0]), t2 = trim(pr[1]);
        if (!t1) continue;
        var ex = document.createElement('div'); ex.className = 'ak-kw-ex'; ex.textContent = t1;
        if (t2) { var tr = document.createElement('div'); tr.className = 'ak-kw-extr'; tr.textContent = t2; ex.appendChild(tr); }
        card.appendChild(ex);
      }
    }
    var ab = document.createElement('button'); ab.className = 'ak-kw-play'; ab.type = 'button'; ab.textContent = '🔊  Play native pronunciation';
    ab.setAttribute('data-w', f[0]); ab.setAttribute('data-f', (f[4] && /^[\w.\-]+\.mp3$/i.test(f[4])) ? f[4] : '');
    ab.onclick = function(){
      var file = this.getAttribute('data-f'), word = this.getAttribute('data-w');
      var online = function(){
        try {
          var l = guessLang(word), c = l ? l.split('-')[0] : 'en'; if (l === 'zh-CN') c = 'zh-CN';
          var au2 = new Audio('https://translate.google.com/translate_tts?ie=UTF-8&client=tw-ob&tl=' + c + '&q=' + encodeURIComponent(word));
          var p3 = au2.play(); if (p3 && p3.catch) p3.catch(function(){ speak(word); });
        } catch (e) { speak(word); }
      };
      if (!file) { online(); return; }
      try { var au = new Audio(file); au.onerror = online; var pr2 = au.play(); if (pr2 && pr2.catch) pr2.catch(online); } catch (e) { online(); }
    };
    card.appendChild(ab);
    return card;
  }
  if (kwSrc && out) {
    for (var ki = 0; ki < kws.length; ki++) out.appendChild(breakdown(ki));
    if (!out.firstChild) { var sec = $('akKwSec'); if (sec) sec.style.display = 'none'; }
  }
  function onClick(e){
    var t = e.target; if (!t || !t.classList) return;
    if (t.classList.contains('ak-kwtag')) {
      var i = parseInt(t.getAttribute('data-i'), 10), el = $('akKw_' + i);
      if (v) { try { v.pause(); } catch (x) {} }
      if (el) {
        try { el.scrollIntoView({ behavior: 'smooth', block: 'center' }); } catch (x) { el.scrollIntoView(); }
        el.classList.remove('flash'); void el.offsetWidth; el.classList.add('flash');
      }
      e.stopPropagation(); return;
    }
    if (t.classList.contains('ak-s') && v && timing.length) {   // tap a sentence: the video plays it
      var s = parseInt(t.getAttribute('data-s'), 10), l = timing[s];
      if (l && document.body.contains(v)) { try { v.currentTime = l.start; var pr = v.play(); if (pr && pr.catch) pr.catch(function(){}); } catch (x) {} }
    }
  }
  document.addEventListener('click', onClick);

  // ---- timing: subtitles, lit sentence, camera ----
  function curIdx(t){ for (var i = 0; i < timing.length; i++) { var l = timing[i]; if (l && t >= l.start && t < l.end) return i; } return -1; }
  var lastKey = '';
  function paint(){
    if (!v) return;
    var t = v.currentTime, i = curIdx(t);
    if (clip && (t >= clip.e || t < clip.s - 0.5)) { try { v.currentTime = clip.s; if (v.paused && !v.ended) v.play(); } catch (x) {} t = clip.s; i = curIdx(t); }
    camApply(camView(t));
    setSentence(i, i >= 0);
    var line = i >= 0 ? timing[i] : null;
    if (!line || !(subs.t || subs.r || subs.e)) { layer.style.display = 'none'; return; }
    var usePop = !!line.pop, pos = usePop ? popPos(t) : { x: .5, y: .8, h: 0 };
    if (pos.h) { layer.style.display = 'none'; return; }
    var r = pictureRect(); if (!r) return;
    layer.style.display = 'block'; layer.style.left = r.l + 'px'; layer.style.top = r.t + 'px'; layer.style.width = r.w + 'px'; layer.style.height = r.h + 'px';
    var main = usePop ? line.pop : (line.translation || ''), hasMain = subs.e && main, jp = subs.t ? (line.text || '') : '', rm = subs.r ? (romL[i] || '') : '';
    var key = [i, hasMain ? 1 : 0, jp, rm, usePop ? 1 : 0].join('\u0001');
    if (key !== lastKey) {
      lastKey = key;
      sub.innerHTML = (hasMain ? '<div class="ak-pop-main">' + esc(main) + '</div>' : '') + (jp ? '<div class="ak-pop-jp">' + tagged(jp) + '</div>' : '') + (rm ? '<div class="ak-pop-rm">' + esc(rm) + '</div>' : '');
    }
    var s = usePop ? { c: line.pc || st.c, o: st.o, f: st.f, s: st.s, j: st.j, r: st.r, jc: st.jc, rc: st.rc, b: st.b, bg: st.bg } : { c: '#ffffff', o: '#000000', f: 'sans', s: 4.4, j: 0.6, b: 1, bg: 1 };
    applyStyle(sub, s, r.w);
    place(sub, pos.x, pos.y, r.w, r.h);
  }
  if (v) {
    var raf = 0;
    var loop = function(){ paint(); raf = (!v.paused && !v.ended) ? requestAnimationFrame(loop) : 0; };
    v.addEventListener('play', function(){ if (!raf) loop(); });
    var evs = ['timeupdate', 'seeked', 'pause'];
    for (var ev = 0; ev < evs.length; ev++) v.addEventListener(evs[ev], paint);
    v.addEventListener('loadedmetadata', function(){
      var r = camR > 0 ? camR : (v.videoWidth && v.videoHeight ? v.videoWidth / v.videoHeight : 0);
      if (r && frame) { r = Math.max(0.43, Math.min(2.33, r)); frame.style.aspectRatio = String(r); frame.style.maxWidth = 'calc(72vh * ' + r + ')'; }
      paint();
    });
    if (typeof ResizeObserver !== 'undefined' && frame) { var ro2 = new ResizeObserver(paint); ro2.observe(frame); }
  }
  window.__akStop = function(){
    document.removeEventListener('mouseover', onOver); document.removeEventListener('mouseout', onOut); document.removeEventListener('click', onClick);
    try { if (ro2) ro2.disconnect(); } catch (e) {}
    try { if (v) { v.pause(); v.removeAttribute('src'); v.load(); } } catch (e) {}
  };
})();
</script>"""

CARD_BRAND = '<div class="ak-brand"><img src="data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAEgAAABICAYAAABV7bNHAAAXDElEQVR42t2ceXhd1Xnuf99a+8ySLFuWBzxh2TEGE9cOYQ5mCjSl0AsJdkgvcCFALrfQDE1SSBqiCmgaMjShSdv0gRsSIC2xacgDIYESYjOEmUBI7YLBNjLGBg9CknXGvdf6+sc+50iyJVmWbZx2P8/5Q1t7n7P2u7/h/d5vrSUckEOF5RhWo3SIr5/+pmaobJuPlhaJ+oUo80Cno9qCkQyqSQBEKngtIrIDZBPCWhXzEpJ+kWTry3xWivXvbFfDAoRleBDd308iBwSYZeLqp76xaQaROU3U/SHeHQPMIpEOEAPqwTtQB6rxJwao+rFgLPVrw1IEdGLsMyr2QQL/Kz43/Y36by1Xu7+B2n8ALVdbB+ZmTVHYcrbgLsb700k35AAISxBVAO9RFEFAQFXikUh1PKooIKKg9F9rDEESEun4slJfHmMeVuztZKf+jE9JebexHHSA2tXU3ah9bRPp3KWCv5IgNR8EKnnwzlUtQwCzj7/o0aqpGWtJ5gCFqPyyYr5HKX8bHfN6dxvbQQBIWK6xO7W3GzKXXyHIX5LIthEWISxVQcH0W8Z+j3WKEgOQSFsSGUxUXB+IfO3a/NRbOjrEV63Jxyi+WwDFb0YB5YbOD0gQfJ1k+jgqRXDlKLYSMbyLhwhewDufCLBpoPxUYNzno2tnPQ4I7SpjsSYZc6xpXxlIes71iLkGExgq+QMGjOzh9RsB5xQiWDQj6adkrX/0bRsUihUvRm/S0rov03FqNJbYtHcAta8M6Dg14oaXZ0ui4YckcydR6IrNXMTub2CsxMB4BWviwboByQ7i81FZaclZvvtHLSxb0IAReGFLyZ12+xbTG4wXovxjPuz7P1w3f0P9GfY7QO0a0CERf7P+ZLGpu7CJKZR2RogEB8hl8GUPRpBA0LKP0UoIQSJGTowQFh1zJya592NTOHxigsiDVyVphb94aAffWtUVJVrGB1FYeUtd+QL+qu2R+rPsN4BqX3jj+qUSpO8EnyQsOcTYAwGOEXChclpbhms/0MyUnOU/tlV4eEORB14r8mZXWDUnOPyQFA9cOIWZTQFe43ujGFd+8VqBs+/cQpDEuSBtwVQ0Kl3Il9pWjBYkGTU416+7UFLZO4jKio8UMeZAWY5GytSmgFevnkE2GDzEnrLnF68V+MGLfTiv3P7hSUzNWRToC5UHXivwkfk5jMB9rxb4kzu3EKQMznuPCYQgJVouXMSX59w5GpCCPcccibjx1aWSyN6BK3vUcaDAqb0x72FaU0A2EJzG50wVp3EpwwULGrhgQcOg+3aWPX/8o7cIEsLSw2NeOmiQYgzqPK6sksreoTe+WuZLsmJPMcmMmK06To244ZUlksjdiat4vONdSd8GNvdFFEPFVoH51tM9PNpZGvLybQXHH/3LWzy+Js+c8Yn6+e5a3JJ+lPAOXMVLIncnN7yypJ7d9sqC2qsE8KtvzhR1d+N9Ehf6A2k5dZqsYAPhza6IJzaVOG12BiPQW/ac/M+beP+cDGfNzbJkZprmtGH1tpCOR95hfVeIyRmyiX6XXP9OiFEIRHB1oiAmfhablCBzt371zfezTDYOx7qDIQvOBQjtGkjUeRfpbCvF3gMWkIeLQ3jlG0/3cPrsDACfPnYc33m2l+c6Szz3einmABYIFQIhnTaUdjqqt2IEZjQF+EgplT1BUvA1iiDGEJUcmaZWKRXu0nZdwgIUVHYtdHe3iGo1LsG668k2H0+xN3o3wQFwHmza8OArBX79Rqkeey79g0ZEIdNgsUnBGCFIG2wgRF7BwOu9EUag4pSL3tvIXRdNZdHUJFHB4yPFmrohWYq9Ednm4yVYdz3LxLF8dzwGP/jS5ZaOIx1fWX+sJNK3Uc7XCKDwLh/GgK8oO0Jl2RENIDC1wfL/X+ojrDqCDvigIIGwsSvktNlZDm2OneO9k5JcvriJQ5oDXthSpifvsIHE94gIYcmTTH+A065+kCsnvMHS5ZY1K3SoNB/XK6wykpj1FMnsUZTz7kAw5FG7mYOGtGHjJ2cwLmVQhfnf28TarRVsInaZ3chlpDSnDd84o4XLFjcO+v/WvOPj927j/pfz2JSJ71d1pHKWSuF5DTuPg1N8vc4c5GLLq0EqMfsSMs1HUclHBwsciAOrLzk+eXQT46oPs6k3YktvhFgZVG4MqO0xgdBdUS7/6VY+eMcWHttYIvRKxSmTcpaffHQyC6el0FAJDCBiqeQjMs1HkZh9CbECYHaJQSosxdP+doPg26kUdD/oNmOvwQxUCo7zFjVywynjCb1iBL7yRDc7dzqsHb54HTjoh1fnOfP2LdzzcoGkFYqREohw5VFN+LInjLT/tkpBBd9O+9sNLMXHAbv2fe2rLCJKsngp2ebpRCX/bssVA8uMqKQsnJHmznMn4TwkjLCys8Stz/WSzNlBxHH3ez3jUsJH39vIjy6cwn9ePYM/mZcl8pCyghF4YlOZ8U0Bi6emqjlLDFHJk22eTrJ4KSJK+ypbjUExUtxMUnauX02QbiMq6cEASKrBtjEhPH35NA5rSeAVXu0KOeaWN+ntc3Fa0RgNm+yPQ0bAlT0Xv6+JG04Zz8xxQ1O87z3fy/+7622uO2ci1y8Zz7x/fINXt4XYhHhvU0JUWq+NbQv4FJWYB7Wvihnzzg1nkW6aE3OegxN7rIGw4PncKS0c1pIg8opX+MT922lKCosPyzIuZbACr/dEvPBGCZM0MTgVZdH0ND/8X62D4xLw8vaQn79a4B+f62X9GyVOWpDjz49qAiAdmJq/GsKSI9M0h52vnwWz76F9ZRCwZptW397HAY2F8oNz+KplLJmRJvSxTm8N3HluK5NylpQd7Ff/8GwvV9+/nUTaEEWeK6pZK/TK2h0h33qyh1+sK7J5Z0RjynBmW4a/O7OFs+dlY61Jd4ll8bOrwMcV7mHNNg1YscxxU+chhP50ynkBtQeB9gxi0Gt2VFgyK10/P6MpqGepgbXAVUc3sXFnxNdWvkMyazh+ejqWjIzw6X/fwS/X5Ln6pPEsPTzH0dNSZAYoA8pQSrnaGANO56bOQ7hm1uY4zjjOIDMuE3cfRA6mBZmk4Qu/7OKO3/WxvejqimLtgWz1I1XGff2S8bRNTpIIhPdMCJCqBf3mrQp/f+4kvvOhFpbMSpMJBOfje3RY5iuCd47MuAyOM+pZTLz7UExFD5571SxELXSXlYv/bSuHffsNfry6DyPgd2GFRuKnTAXCP501kYWtSRqS8fveUfD0lD2LJyeJPFRcDIo1/dLtCGasoFVMIOCbGzMUo2MISxwo7lNLyyKCorGr6OCHrf+tcTM1mTB07YzYXnB1lxhOsz6zLcP8iQlctUh9bkuZwAiHtSQwUv3tvRFbYiyO4ZsbMwEVNx+YFXc89y9A8eCE0Cm+4sFV0apV4hJHShcpJMzAvmoslFkhYWRUHY+ZTQGhU6yNOdPEjKE1Fydjp7Fr1TvaewIoxmIWFTc/QO0ikklLJb/fyGHtzbqK4pwnm7Mcd2iWxVNSHDkpyfRGS0vG1vDhtXdCrvjZdnrLPj430OX2QlhP2JgX3ftKnm29EZ95cAcfX9zIeyclB6ESd0aUYU0T70nmLFFlUSDqF8aTA9B9TV5SrcJjIi68f0aKjx7RwEcOzzG7eXh1d/GUJNc83EVP0WGCoeusEWMX0F3yWIEvrXqH17ZWMCnDtx/v5h+e6+VDczJ85PAcJ85I0zY+EauUVXO1ZsgvVMQg6hcGKPNQD7Jv8BgDzoEveJbMzfCFE5v50NzsoADsBjy5Ealnk0KoOB175hOB217cyd/9ups3+xwmGVf+iawl9Mp9a/LctyZPKmOZOyFg3oQEh7UkmDkuYEufAyu78CEE9aDMC0CnV7XmfWLAUVnJpYQbz57Ip48dV3+zzitG4hooGMAgVPvjgTX7Fue8wl8cN46fvJJny04XvywPkVcMYDLxD5SdsvqtCqvfLMeESoCUiR1oF4RiTHR6gGpLdX6OjIUCBQbComfRtBQ/PG8SCycl67zFCgS7BFklHnjCCPuLU9S+pyVj8V4xDCaEzveDKQlBklJ3GOd193GoShWTFoOQjV/nGDQbI4QFz2nvybLqkkNYOClZb9rtUhXU0/i6rpCTvr+Z7QW317FmT0fodY9Aeu23rmgocOqpUUHIGiBRVbJlrwvLouOEtgz3XTCFcSmD87FFDVtnASs7Szy9Js/nH+7CCOj+7Rbtv6InfnsJM+bWcEWZOynJTz86mWwibvCNFEtq8N+7toBptNz+wk6e3FSulgwHlcDvEfQwHv3oDH6gmd1x3iRas5bI7+5Su5YQVmB7wfHkphI+YfBO+cLKrkHg/f4cqtVBhQalMIidjSadFzyfObGZ46aliEZwq/45c/Hx8o6QHX1xlgnSlkfWFrj7P/PkEub3y4pqEUcpGER2IHZUhWrNtWZPSXLDyePjLqiM5n3EX/1IZwkJFSuCqiKBcM3DXfSWPZnEfg5I+xaCtIrJDgOyCWNHNYVPBDRUPnvcOLLVtsto3MNUL3p8UwmtknavYBLC+u0hn/j5dipVKrbrKKJ6xmGQXHHATchYQDYZhLX1UmMP4ESRMnFCwP8+sqHOc0bDdBV4O+94rLOEJA3eD9R/hB//to+NPUO0cxQaU4bACOlARidX7B98FDEgrA1UzEsyilLDCviycsExDTSn45hhh6m0a0Wm137Z9O+f7SXf5wiypk7c6gE8uXsT0KtCQvjBb3fy3JYyfWUPAqWKp/3kCcyfmKj34A+APiOoR8W8FCDuRSoFF9uUjlzzJIRlh+eqV8mg//lq/9caqZcQNdf65+d7+dpj3dh0v/UMxZGG+r1V64qseqUQyyNFz7xD00xpsKN27zFXlpWCw8qLAUn7MsWokyDZRlT2Q/EtEXCR0tpk+YPJyXrVPlj36Qetu+RZ2xXy7Jtl/nV1H7/eUETGQrmq1pXIGCplz8xpKX510VSa03Gn9QDh4wmShqjcSdK+HPDZmUVuXP8MifSwABnAO2XBxCRN1TbwQNPu7Il4tLPE4xtLvLStwvp3QrbmHVTiC+t98DEepbKnJW2570+nMK0xiEnpgQtEPm6TlJ/hszOLAYAa+4AgFwxXsMbdBphVbcYNLEa/uLKLv/3VO7ELuKo5BWCMYLMG1bFLGSLxOpdcINz7p1M4sjU5Kt61jxxRQFBjH+gvXywPUewpYqwdmlHH+feQRlu3fVNVA698XxPnL2wAD5IypDIGW9VXIr8P4ABGQb3y42WTOWF66sCDgyrGWoo9RSwPxQAtXW65ZtZm4GFSOYXhZ6K3Zu3gkkNg5riAFUsn8/0PT2JazlLOu/6uwz4KcFHJ85UzJvDHc7OEI4AjjKCe7t1rcTEGPMw1szazdLk1HNFaa4l/H5DYxIYexa4PXavgvMKlixr5zf+dxlXHj4u16FDHLIRZiQW4Y9syXHtC84gqwf53L6SKBRzRKoaOUxyo0Hjozyn1riORrq5e2z2jVNzQccJIzHBbs5bvnjWR+y+cwtwJCaKSZyzTPqW65uDyait5tHJ5PtQ9L+wYHp04OJd619F46M9BhY5TnIHqVI9PSVnF3kwyI/2S/+Dj7bwbUR9SjUuDs+ZmefLyQ/jA7AyupHvtbrXJAuNTZjfONdS1tTmJG3siGKtSqaokM6Jib+ZTUo6nv0h1JlXHKQ5VoZK5jUL3JoLBVqTEEyQ7e6IB6+KGfvOBiZW9iRnL8vMnM6HB4t3ecRZBwMczOPYYXar/6i55ukp+jACpJ0gbCt2bqGRuQ2PrGSDCibICQ8fkPsV0kMzKAJUizmtWWLO9Es9A3UPhnTBC6JWpDZaPHJFDK37YsmTY6t/GSwkGMvKRpJS1O0J68i6uB3QM3CeZFcV00DG5jxWY2nTg/gixTDztagg3/IBi9/MkcwGqbiBA67oiNvZG/aDtqeOpcEiD3euY4KqTGJ7oLPG7rZXBrekhwFTgpW0VqEope+lajmQuoNj9POGGH1Qn0fuhZFxlzQqh49RIDVehzlcbrarVrmU57/jlhmJ/MTmaJU0jABiY2BpNtfsx0MisgbDkufWFncPWazV3F4jHtWdRYncHFQPqvBquouPUiDUrBoX5wTlmxTLHcrV8se1pKsWbyI63qHcDzf7O/+gbpPHs6SiEOmwvKyx4orLHlT1hweEqcUC3pgpIUvjJKwUK1RmpOtR0GYHNOx0Pry8OklJGGXoc2fGWSvEmvtj2NMvVsmKZG7kRsAzPcrUazfkyhe4nyTQFqHdOwaQMj28o8uzmclzA6p7V696qTNFvGYIre5ICnz6pmfsunMr9F03l62dN5P0zUriKEhU8TiGVNGzaXuHBdYX6DPzdKn7ge7/ppbfXEeyNN6t3ZJoCCt1PajTny/1r7vfYKRGt7pgQaZC4gLC0jSBtUe+tCD5Uvv5UT33C5YhpH3hpayU2fY2tICo4TpiV4anLpvGtM1s4+z1Zzpqb5XPHj+PZy6bx0MVT+djiRlIC5YIH32+1A422Zj07io5/eq4XScnoyxr1niBtCUvbNEhcQIdErEaH2pBgaBpXW0597bSNGhXPx5gKNkHkvbdpwz2r+3huSxlrhraiWh+yr+LZ0B0igcSz/vOey45pYtUlU1k8JS48XXWqS1QNMh9sy/AvH57E81dM47KjG2lqtPxkdZ7OnigW7XQwQDc90cP2d6J4eYGOMqXbBBhT0ah4PtdO2xgv/Rp6RfTwPLe6spnrDntUw/yF2KTBWETURw4+8bPtcSdTh89ohVDrGnJYdFz3wQncek4rgYnfdi1ID2xR1wBb0Jrk1nNaWfNn07njvEn1ZU5SZe2BgWc2l7n5yR5sZrSxRz3Ggk0aDfMXct1hj9K+MhhpJfSYlmRacRrl1XxySTM3n9lCWO2172r+b/RGzPz2RtICN5/dyicWN8YpfBS9sIGSylCBubfsed8tb7JuRzjkuo0h3WoMSzL3PB/6kQ5Puwb89YQXOeWqNRKkzlWxQcJG7skNJTOxMeD4aWnCXZqHIhA65dV3Im47dxLnvCcbk8xR7sNQq/F8bbaZ9LtupMr5d2/lmc4SQdqMBhxHIm0xQahR6WNcN+eu/beod5hl4RIkp5hSbxSVNbjlvElcvrix3mEdCoB9VQFr4HqF8+9+m3t+20ciZ+uxawQiGJFuDHDhmJaFj77W7pCI9pUBf9X2iIY7T9Co/JjPTQhsUvSKn251Nz3RTVC1jsizm6A/VnBqBbA1sL3oOftf3+Kel/pI5MzI4Gh1z53chABXeUzDnSfE4KwcNTijc7FB7vbDOLv9WWsXJ55zh5JLSJA40aTT9qGXuqPNRcfJszKSScQFo/ex8DUW8aw2kdNW7//1GyXOvestnnq9RCJrBr2E3QIxOFK5ADFKVP6qll67hPaju1iulqtnu4OyuYlNZ46LevqYO0GjG04dby44stEMdA8lnmkmQwTo2orBWi+tNiMN4kVwf/t4N995pifOXsnh+vjqAY9NBSQzUCk9pVH0ea57tzc3GWF7nMCYv4xIt1EssGSmcZ85rokz2rIml9zdhnadJ73rsak34ke/6+O7z/SyaUeIZMwQRevu2+MQFtYr+jWKt95CR8dB2h5nhA2WgmzuUsVf6VxyPgqHNoWcMjPhTpqZ5thpaZneGJhxabNb/72n5FjXHfHExhK/6izy2MYS3b0OEkIiMSje/LfZYImRtujKRFvODkO9OKqEp2NzOVQxQcjEZMT0RuOb01ZTFilGsKUvkm15R1fRC/GGJkpCCAJR7zW2k/+2W3TtYZO38d/YMaNsyqdFFfeHFeeOwessTCoAE0dxdSDxvmw1RVIRPIL+j9rkbRTbBE7/pma6dNt8p5VFRH6hx89TZbqqb1Eko2iyOnnp92abwP8C+eiOW8bEvU8AAAAASUVORK5CYII=" alt=""><span>AnkiTok</span></div>'

CARD_FRONT = (
    '<div class="ak">' + CARD_BRAND +
    '<div id="akFrame" class="ak-frame"><div id="akVideo" class="ak-video"></div></div>'
    '<div id="akChips" class="ak-chips"></div>'
    '<div id="akSrc" class="ak-hidden">{{Video}}</div>'
    '<div id="akTim" class="ak-hidden">{{Timing}}</div>'
    '<button type="button" class="ak-mode" onclick="akToggle()">Dark mode</button>'
    '</div>' + CARD_JS
)

CARD_BACK = (
    '<div class="ak"><span id="akBack"></span>' + CARD_BRAND +
    '<div id="akFrame" class="ak-frame"><div id="akVideo" class="ak-video"></div></div>'
    '<div id="akChips" class="ak-chips"></div>'
    '<div id="akSrc" class="ak-hidden">{{Video}}</div>'
    '<div id="akTim" class="ak-hidden">{{Timing}}</div>'
    '<div id="akSubSrc" class="ak-hidden">{{Subtitle}}</div>'
    '<div id="akRoSrc" class="ak-hidden">{{Romaji}}</div>'
    '<div id="akTrSrc" class="ak-hidden">{{Translation}}</div>'
    '<div id="akAns"></div>'
    '{{#Keywords}}<div id="akKwSec" class="ak-sec">Keywords</div>'
    '<div id="akKwSrc" class="ak-hidden">{{Keywords}}</div><div id="akKw" class="ak-kws"></div>{{/Keywords}}'
    '<button type="button" class="ak-mode" onclick="akToggle()">Dark mode</button>'
    '</div>' + CARD_JS
)

CARD_CSS = """/* ankitok-card-v4 */
.card { margin: 0; padding: 0; font-family: "Segoe UI", "Hiragino Sans", "Noto Sans JP", "Noto Sans", system-ui, sans-serif;
  font-size: 17px; line-height: 1.5; text-align: center; color: #1b1f2a; background: #f4f5fa; }
html.ak-dark, html.ak-dark body, html.ak-dark .card, .nightMode .card { background: #0b1020; color: #e6e9f2; }
.ak { max-width: 680px; margin: 0 auto; padding: 14px 14px 22px; }
.ak-hidden { display: none; }
.ak-frame { position: relative; width: 100%; margin: 0 auto; aspect-ratio: 16 / 9; max-width: calc(72vh * 1.7778); border-radius: 18px; overflow: hidden; background: #000;
  box-shadow: 0 6px 22px rgba(0,0,0,.25); }
.ak-video { position: absolute; left: 0; top: 0; width: 100%; height: 100%; }
.ak-video video { position: absolute; left: 0; top: 0; width: 100%; height: 100%; object-fit: contain; background: #000; }
.ak-layer { position: absolute; pointer-events: none; z-index: 5; overflow: hidden; }
.ak-sub { position: absolute; left: 0; top: 0; max-width: 92%; text-align: center; line-height: 1.15; white-space: pre-wrap; overflow-wrap: anywhere; }
.ak-pop-jp { font-size: calc(var(--pj, .6) * 1em); font-weight: 600; color: var(--pjc, #e5e7eb); opacity: .95; margin-top: .22em; pointer-events: none; -webkit-text-stroke: 0; text-shadow: 0 1px 3px rgba(0,0,0,.9), 0 0 6px rgba(0,0,0,.6); }
.ak-pop-rm { font-size: calc(var(--pr, var(--pj, .6) * .83) * 1em); font-weight: 500; color: var(--prc, #cbd5e1); opacity: .8; margin-top: .15em; -webkit-text-stroke: 0; text-shadow: 0 1px 3px rgba(0,0,0,.9); }
.ak-chips { display: flex; justify-content: center; gap: 8px; margin-top: 10px; flex-wrap: wrap; }
.ak-chip { border: 1px solid rgba(120,128,150,.5); background: transparent; color: inherit; border-radius: 999px; padding: 4px 12px; font-size: .74em; font-weight: 700; cursor: pointer; opacity: .65; }
.ak-chip.on { opacity: 1; background: #fe2c55; border-color: #fe2c55; color: #fff; }
.ak-lines { white-space: pre-line; }
.ak-ja { font-size: 1em; font-weight: 700; margin-top: 14px; }
.ak-ro { font-size: .88em; font-style: italic; color: #6b7280; margin-top: 8px; }
.ak-en { font-size: .98em; color: #394150; margin-top: 10px; padding-top: 10px; border-top: 1px solid rgba(120,128,150,.3); }
html.ak-dark .ak-ro, .nightMode .ak-ro { color: #9aa3b8; }
html.ak-dark .ak-en, .nightMode .ak-en { color: #cdd3e2; }
.ak-s { border-radius: 6px; padding: 1px 3px; transition: background .12s; cursor: pointer; }
.ak-s.lit { background: rgba(34,197,94,.35); }
.ak-s.speaking { background: rgba(250,204,21,.45); }
.ak-cur { margin-top: 12px; padding: 4px 12px 10px; border-radius: 12px; border-left: 3px solid #facc15; background: rgba(250,204,21,.1); }
.ak-c { display: none; }
.ak-c.cur { display: inline; }
.ak-cur .ak-ja { margin-top: 8px; }
.ak-layer .ak-kwtag { pointer-events: auto; }
.ak-brand { display: flex; align-items: center; gap: 7px; margin: 0 2px 8px; opacity: .8; }
.ak-brand img { width: 22px; height: 22px; border-radius: 50%; }
.ak-brand span { font-size: .72em; font-weight: 800; letter-spacing: .02em; }
.ak-kwtag { color: #fe2c55; font-weight: 800; cursor: pointer; text-shadow: 0 0 6px rgba(254,44,85,.55); }
.ak-sec { margin: 20px 0 6px; font-size: .72em; font-weight: 800; letter-spacing: .12em; text-transform: uppercase; color: #fe2c55; }
.ak-kws { text-align: left; }
.ak-kw { background: #ffffff; border: 1px solid #e3e6ef; border-radius: 14px; padding: 10px 14px; margin: 8px 0; scroll-margin-top: 12px; }
html.ak-dark .ak-kw, .nightMode .ak-kw { background: #141a30; border-color: #263052; }
.ak-kw.flash { animation: akflash 1.6s ease; }
@keyframes akflash { 0%, 60% { box-shadow: 0 0 0 3px #fe2c55, 0 0 18px rgba(254,44,85,.55); } 100% { box-shadow: 0 0 0 0 transparent; } }
.ak-kw-head { display: flex; align-items: baseline; gap: 10px; flex-wrap: wrap; }
.ak-kw-word { font-size: 1.1em; font-weight: 800; }
.ak-kw-read { font-size: .85em; color: #6b7280; font-style: italic; }
html.ak-dark .ak-kw-read, .nightMode .ak-kw-read { color: #9aa3b8; }
.ak-kw-def { margin-top: 4px; font-size: .92em; }
.ak-kw-unsure { margin-top: 6px; font-size: .8em; color: #b45309; }
.ak-kw-play { display: block; width: 100%; margin-top: 10px; padding: 9px 12px; border: 0; border-radius: 10px; background: #6366f1; color: #fff; font-weight: 700; font-size: .85em; cursor: pointer; }
.ak-kw-ex { margin-top: 6px; font-size: .9em; }
.ak-kw-extr { opacity: .6; font-size: .92em; }
.ak-kw img { display: block; margin-top: 8px; max-width: 100%; max-height: 220px; border-radius: 10px; }
.ak-mode { margin-top: 20px; padding: 8px 18px; border-radius: 999px; border: 1px solid rgba(120,128,150,.5); background: transparent;
  color: inherit; font-size: .8em; font-weight: 700; cursor: pointer; }
.ak-mode:hover { background: rgba(120,128,150,.18); }
"""

# The layout carries a fingerprint of its own content, so whenever the card code changes in a new version
# every AnkiTok card gets the new layout by itself the next time Anki opens.
import hashlib as _hashlib
CARD_DESIGN_MARK = "ankitok-card-" + _hashlib.sha1((CARD_JS + CARD_FRONT + CARD_BACK + CARD_CSS).encode("utf-8")).hexdigest()[:10]
CARD_CSS = "/* %s */\n" % CARD_DESIGN_MARK + CARD_CSS


def ensure_card_design(model, force=False):
    """Give the AnkiTok note type its card layout (once). Needs the Romaji field to exist."""
    try:
        if not force and CARD_DESIGN_MARK in (model.get("css") or ""):
            return model
        if not any(f["name"] == ROMAJI_FIELD for f in model["flds"]):
            return model
        template = model["tmpls"][0]
        template["qfmt"] = CARD_FRONT
        template["afmt"] = CARD_BACK
        model["css"] = CARD_CSS
        models = mw.col.models
        if hasattr(models, "update_dict"):
            models.update_dict(model)
        else:
            models.save(model)
        return models.by_name(NOTETYPE_NAME)
    except Exception:
        return model



def ensure_rating_field(model):
    """Older AnkiTok note types miss the newer fields (Rating, Timing): add them.
    Existing cards keep everything they already have."""
    models = mw.col.models
    changed = False
    for name in EXTRA_FIELDS:
        if not any(f["name"] == name for f in model["flds"]):
            models.add_field(model, models.new_field(name))
            changed = True
    if not changed:
        return ensure_card_design(model)
    if hasattr(models, "update_dict"):
        models.update_dict(model)
    else:
        models.save(model)
    return ensure_card_design(models.by_name(NOTETYPE_NAME))


def clean_timing(lines):
    """Checks timed subtitle lines from the page; returns a short, safe list."""
    cleaned = []
    for line in (lines or [])[:60]:
        try:
            start, end = round(float(line["start"]), 2), round(float(line["end"]), 2)
        except (KeyError, TypeError, ValueError):
            continue
        if not (0 <= start < end < 6 * 3600):
            continue
        item = {
            "start": start, "end": end,
            "text": str(line.get("text") or "")[:4000],
            "translation": str(line.get("translation") or "")[:4000],
        }
        pop = str(line.get("pop") or "")[:4000]     # naturalized subtitle text
        if pop:
            item["pop"] = pop
            import re as _re
            pc = str(line.get("pc") or "")
            if _re.fullmatch(r"#[0-9a-fA-F]{6}", pc):
                item["pc"] = pc.lower()      # speaker colour of this naturalized line
        pm = clean_pop_meta(line.get("pm"))
        if pm:
            item["pm"] = pm
        clip = clean_clip(line.get("clip"))
        if clip:
            item["clip"] = clip     # this card is a clip a viewer made: only these lines, looping between its bounds
        cleaned.append(item)
    return cleaned


def clean_clip(c):
    """A clip a viewer made on a card: the lines picked, and where they start and end in the video."""
    if not isinstance(c, dict):
        return None
    try:
        a, b = round(float(c["s"]), 2), round(float(c["e"]), 2)
    except (KeyError, TypeError, ValueError):
        return None
    if not (0 <= a < b < 24 * 3600):
        return None
    lines = []
    for x in (c.get("l") or [])[:200]:
        try:
            lines.append(int(x))
        except (TypeError, ValueError):
            pass
    return {"id": re.sub(r"[^A-Za-z0-9\-_]", "", str(c.get("id") or ""))[:40], "s": a, "e": b, "l": lines}


def clean_pop_meta(pm):
    """Style and recorded positions of the naturalized subtitles (kept small and safe)."""
    if not isinstance(pm, dict):
        return None
    import re as _re
    st_in = pm.get("st") if isinstance(pm.get("st"), dict) else {}
    def colour(v, d):
        v = str(v or "")
        return v if _re.fullmatch(r"#[0-9a-fA-F]{6}", v) else d
    def num(v, lo, hi, d):
        try:
            return max(lo, min(hi, float(v)))
        except (TypeError, ValueError):
            return d
    font = str(st_in.get("f") or "sans")
    if font not in ("sans", "impact", "rounded", "serif", "hand", "mono"):
        font = "sans"
    st = {"c": colour(st_in.get("c"), "#ffffff"), "o": colour(st_in.get("o"), "#000000"), "f": font,
          "s": num(st_in.get("s"), 2, 14, 6), "j": num(st_in.get("j"), 0.1, 3, 0.6), "r": (num(st_in.get("r"), 0.1, 3, 0) if st_in.get("r") else 0), "jc": colour(st_in.get("jc"), ""), "rc": colour(st_in.get("rc"), ""), "b": 1 if st_in.get("b") else 0, "bg": 1 if st_in.get("bg") else 0, "rm": 1 if st_in.get("rm") else 0}
    pts = []
    for k in (pm.get("p") or [])[:400]:
        try:
            pt = {"t": round(max(0.0, float(k["t"])), 2), "x": round(num(k["x"], 0, 1, 0.5), 3), "y": round(num(k["y"], 0, 1, 0.8), 3)}
            if k.get("h"):
                pt["h"] = 1      # subtitles hidden from here until the next placement
            pts.append(pt)
        except (KeyError, TypeError, ValueError):
            continue
    cam = []
    for k in (pm.get("cam") or [])[:2000]:
        try:
            item = {"t": round(max(0.0, float(k["t"])), 2), "x": round(num(k["x"], -0.5, 1.5, 0.5), 3), "y": round(num(k["y"], -0.5, 1.5, 0.5), 3), "z": round(num(k["z"], 0.25, 4, 1), 2)}
            if k.get("k"):
                item["k"] = 1      # a keyframe: the camera glides smoothly to the next one
            cam.append(item)
        except (KeyError, TypeError, ValueError):
            continue
    out = {"st": st, "p": pts}
    if cam:
        out["cam"] = cam      # camera movement: where the zoom box looks, over time
        car = num(pm.get("car"), 0, 5, 0)
        if car >= 0.2:
            out["car"] = round(car, 3)      # shape of the camera window (width / height)
    return out


def ensure_notetype():
    """Return the AnkiTok note type, creating it if it does not exist yet."""
    models = mw.col.models
    model = models.by_name(NOTETYPE_NAME)
    if model:
        return ensure_rating_field(model)
    model = models.new(NOTETYPE_NAME)
    names = ["Video", "Subtitle", "Translation", "Keywords", RATING_FIELD, TIMING_FIELD, ROMAJI_FIELD, DESCRIPTION_FIELD, LEVEL_FIELD]
    # Some Anki versions hand back a note type that already has two fields, others one with none at all
    for index, name in enumerate(names):
        existing = model["flds"]
        if index < 2 and index < len(existing):
            models.rename_field(model, existing[index], name)
        else:
            models.add_field(model, models.new_field(name))
    if not model.get("tmpls"):
        if hasattr(models, "new_template"):
            models.add_template(model, models.new_template("Card 1"))
        else:
            model["tmpls"] = [{"name": "Card 1", "qfmt": "", "afmt": "", "ord": 0}]
    template = model["tmpls"][0]
    template["name"] = "Card 1"
    template["qfmt"] = CARD_FRONT
    template["afmt"] = CARD_BACK
    model["css"] = CARD_CSS
    if hasattr(models, "add_dict"):
        models.add_dict(model)
    else:
        models.add(model)
    return models.by_name(NOTETYPE_NAME)


def notes_for_post(post_id, include_clips=False):
    ids = list(mw.col.find_notes('note:%s "Video:*%s*"' % (NOTETYPE_NAME, post_id)))
    if include_clips:
        return ids
    out = []
    for nid in ids:   # the clips a viewer made share the video; they are cards of their own and are not "the" card of the post
        try:
            n = mw.col.get_note(nid)
            if TIMING_FIELD in n.keys() and '"clip"' in (n[TIMING_FIELD] or ""):
                continue
        except Exception:
            pass
        out.append(nid)
    return out


def list_decks():
    """Names of your Anki decks (not counting filtered decks or an empty Default deck)."""
    decks = mw.col.decks
    if hasattr(decks, "all_names_and_ids"):
        names = [d.name for d in decks.all_names_and_ids(skip_empty_default=True, include_filtered=False)]
    else:
        names = list(decks.allNames())
    return sorted(names, key=str.lower)


def anki_deck_search(name):
    """Write a deck name the way Anki's search wants it."""
    escaped = name.replace("\\", "\\\\").replace('"', '\\"').replace("*", "\\*").replace("_", "\\_")
    return '"deck:%s"' % escaped


def deck_stats():
    """For every deck: how many AnkiTok cards it holds, and the New / Learn / Due counts."""
    stats = []
    existing = mw.col.models.by_name(NOTETYPE_NAME)
    if existing:
        ensure_rating_field(existing)
    for name in list_decks():
        base = "note:%s %s" % (NOTETYPE_NAME, anki_deck_search(name))
        total = len(mw.col.find_cards(base))
        new = len(mw.col.find_cards(base + " is:new"))
        learn = len(mw.col.find_cards(base + " is:learn"))
        due = len(mw.col.find_cards(base + " is:review is:due"))
        to_study = len(mw.col.find_cards("note:%s (is:due OR is:new) %s" % (NOTETYPE_NAME, anki_deck_search(name))))
        unrated = len(mw.col.find_cards(base + " %s:" % RATING_FIELD))
        every_card = len(mw.col.find_cards(anki_deck_search(name)))
        stats.append({"name": name, "total": total, "all": every_card, "toStudy": to_study, "new": new, "learn": learn, "due": due, "unrated": unrated,
                      "visibility": deck_visibility(name), "thumb": deck_thumb(name), "color": deck_color(name)})
    return stats


def set_card_rating(note_id, rating):
    rating = clean_rating(rating)
    if not rating:
        raise Exception("rating must be general, mature or explicit")
    note = mw.col.get_note(int(note_id))
    if RATING_FIELD not in note.keys():
        ensure_rating_field(note.note_type() if hasattr(note, "note_type") else mw.col.models.by_name(NOTETYPE_NAME))
        note = mw.col.get_note(int(note_id))
    note[RATING_FIELD] = rating
    if hasattr(mw.col, "update_note"):
        mw.col.update_note(note)
    else:
        note.flush()
    return rating


def delete_deck(name):
    """Delete a deck, with every card in it (and in its sub-decks). Anki's Edit -> Undo can bring it back."""
    name = str(name or "").strip()
    decks = mw.col.decks
    did = None
    for finder in ("id_for_name", "byName"):
        if hasattr(decks, finder):
            found = getattr(decks, finder)(name)
            if found:
                did = found["id"] if isinstance(found, dict) else found
                break
    if not did:
        raise Exception("there is no deck called %s" % name)
    if int(did) == 1:
        raise Exception("Anki's Default deck cannot be deleted")
    removed = len(mw.col.find_cards(anki_deck_search(name)))
    if hasattr(decks, "remove"):
        decks.remove([did])
    else:
        decks.rem(did, cardsToo=True)
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        table = dict(config.get("deck_visibility") or {})
        if name in table:
            table.pop(name)
            config["deck_visibility"] = table
        thumbs = dict(config.get("deck_thumbs") or {})
        if name in thumbs:
            thumbs.pop(name)
            config["deck_thumbs"] = thumbs
        colors = dict(config.get("deck_colors") or {})
        if name in colors:
            colors.pop(name)
            config["deck_colors"] = colors
        mw.addonManager.writeConfig(__name__, config)
    except Exception:
        pass
    try:
        mw.reset()
    except Exception:
        pass
    return {"deleted": name, "cards": removed}


def deck_visibility(name):
    """'public' or 'private' (the default). Only decides what new cards in this deck default to."""
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        return (config.get("deck_visibility") or {}).get(name, "private")
    except Exception:
        return "private"


def deck_color(name):
    """The colour chosen for a deck's name (like #ff4d6d), or '' for the normal white."""
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        return (config.get("deck_colors") or {}).get(name, "")
    except Exception:
        return ""


def set_deck_color(name, color):
    color = str(color or "").strip()
    if color and not re.match(r"^#[0-9a-fA-F]{6}$", color):
        raise Exception("that is not a usable colour")
    config = mw.addonManager.getConfig(__name__) or {}
    table = dict(config.get("deck_colors") or {})
    if color:
        table[name] = color.lower()
    else:
        table.pop(name, None)
    config["deck_colors"] = table
    mw.addonManager.writeConfig(__name__, config)
    return {"name": name, "color": color.lower()}


def find_deck_id(name):
    decks = mw.col.decks
    for finder in ("id_for_name", "byName"):
        if hasattr(decks, finder):
            found = getattr(decks, finder)(name)
            if found:
                return found["id"] if isinstance(found, dict) else found
    return None


def rename_deck(name, new_name):
    """Rename an Anki deck. Its picture, colour and public/private choice move with it."""
    name = str(name or "").strip()
    new_name = re.sub(r"[\x00-\x1f]", "", str(new_name or "")).strip()
    if not new_name:
        raise Exception("the new name is empty")
    if "::" in new_name:
        raise Exception("a deck name cannot contain ::")
    if new_name == name:
        return {"name": name}
    did = find_deck_id(name)
    if not did:
        raise Exception("there is no deck called %s" % name)
    if int(did) == 1:
        raise Exception("Anki's Default deck cannot be renamed")
    if find_deck_id(new_name):
        raise Exception("there is already a deck called %s" % new_name)
    decks = mw.col.decks
    try:
        decks.rename(did, new_name)
    except Exception:
        decks.rename(decks.get(did), new_name)   # older Anki versions take the deck itself
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        for key in ("deck_visibility", "deck_thumbs", "deck_colors"):
            table = dict(config.get(key) or {})
            moved = False
            for old in list(table):
                if old == name:
                    table[new_name] = table.pop(old)
                    moved = True
            if moved:
                config[key] = table
        mw.addonManager.writeConfig(__name__, config)
    except Exception:
        pass
    try:
        mw.reset()
    except Exception:
        pass
    return {"name": new_name}


def deck_thumb(name):
    """The picture chosen for a deck tile (a small data: URL), or ''."""
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        return (config.get("deck_thumbs") or {}).get(name, "")
    except Exception:
        return ""


def update_card_fields(note_id, params):
    """Edit a card's text in place (subtitle, translation, reading, rating)."""
    note = mw.col.get_note(int(note_id))
    if "Video" not in note.keys():
        raise Exception("that is not an AnkiTok card")
    if any(name not in note.keys() for name in EXTRA_FIELDS):
        # an older card whose note type has no Description / Level field yet: add them, or those edits would be dropped
        try:
            ensure_rating_field(note.note_type() if hasattr(note, "note_type") else mw.col.models.by_name(NOTETYPE_NAME))
            note = mw.col.get_note(int(note_id))
        except Exception:
            pass
    if "subtitle" in params:
        note["Subtitle"] = html.escape(str(params["subtitle"] or "")[:3000], quote=False)
    if "translation" in params:
        note["Translation"] = html.escape(str(params["translation"] or "")[:3000], quote=False)
    if "romaji" in params and ROMAJI_FIELD in note.keys():
        note[ROMAJI_FIELD] = html.escape(str(params["romaji"] or "")[:3000], quote=False)
    if "rating" in params and RATING_FIELD in note.keys():
        note[RATING_FIELD] = clean_rating(params["rating"])
    if "description" in params and DESCRIPTION_FIELD in note.keys():
        note[DESCRIPTION_FIELD] = html.escape(str(params["description"] or "")[:4000], quote=False)
    if "level" in params and LEVEL_FIELD in note.keys():
        note[LEVEL_FIELD] = clean_level(params["level"])
    files = None
    if "keywords" in params and "Keywords" in note.keys():
        store_keyword_images(params.get("keywords"))
        store_keyword_audio(params.get("keywords"))
        edited = []
        for k in (params["keywords"] or [])[:60]:
            if isinstance(k, dict):
                edited.append({"word": k.get("word"), "reading": k.get("reading"), "definition": k.get("definition"), "romaji": k.get("romaji"),
                               "imageFile": k.get("imageFile"), "audioFile": k.get("audioFile"), "examples": k.get("examples"), "unsure": k.get("unsure")})
        note["Keywords"] = keywords_to_field(edited)
        files = [[str(k.get("imageFile") or ""), str(k.get("audioFile") or "")] for k in edited if k.get("word")]
    if "timing" in params and TIMING_FIELD in note.keys():
        timing = clean_timing(params["timing"])
        note[TIMING_FIELD] = html.escape(json.dumps(timing, ensure_ascii=False), quote=False) if timing else ""
    if hasattr(mw.col, "update_note"):
        mw.col.update_note(note)
    else:
        note.flush()
    return {"noteId": int(note_id), "files": files}


def replace_card_video(note_id, token):
    """Swap the video of an existing card for a newly prepared one (the text, timing and keywords stay).
    The new file keeps the old file's _ankitok_<id> name, so the card stays linked to its online post."""
    path = find_upload_file(token)
    ext = os.path.splitext(path)[1]

    def apply():
        note = mw.col.get_note(int(note_id))
        if "Video" not in note.keys():
            raise Exception("that is not an AnkiTok card")
        old = re.sub(r"<[^>]*>", "", str(note["Video"])).strip()
        old = os.path.basename(re.sub(r"^\[(?:sound:)?(.*)\]$", r"\1", old).strip())
        match = re.match(r"^_ankitok_([A-Za-z0-9\-]+)\.", old)
        base = "_ankitok_%s" % match.group(1) if match else "_ankitok_r%d_%d" % (int(note_id), int(time.time()))
        named = os.path.join(upload_folder(token), base + ext)
        shutil.copyfile(path, named)
        if old and os.path.isfile(os.path.join(mw.col.media.dir(), old)):
            try:   # free the old name so the new file can take it
                if hasattr(mw.col.media, "trash_files"):
                    mw.col.media.trash_files([old])
                else:
                    os.remove(os.path.join(mw.col.media.dir(), old))
            except Exception:
                pass
        stored = add_to_media(named)
        note["Video"] = stored
        if hasattr(mw.col, "update_note"):
            mw.col.update_note(note)
        else:
            note.flush()
        return stored
    stored = run_on_main(apply)
    shutil.rmtree(upload_folder(token), ignore_errors=True)
    return {"noteId": int(note_id), "videoFile": stored}


CARD_THUMB_FOLDER = os.path.join(DATA_FOLDER, "card_thumbs")


def _card_thumb_path(note_id):
    return os.path.join(CARD_THUMB_FOLDER, "%d.jpg" % int(note_id))


def set_card_thumb(note_id, image):
    """Keep a picture for one card (shown on its tile). An empty image goes back to the automatic one."""
    path = _card_thumb_path(note_id)
    image = str(image or "")
    if not image:
        try:
            os.remove(path)
        except OSError:
            pass
        return {"noteId": int(note_id), "thumb": False}
    match = re.match(r"^data:image/jpeg;base64,([A-Za-z0-9+/=]+)$", image)
    if not match or len(image) > 600000:
        raise Exception("that is not a usable picture")
    os.makedirs(CARD_THUMB_FOLDER, exist_ok=True)
    with open(path, "wb") as f:
        f.write(base64.b64decode(match.group(1)))
    return {"noteId": int(note_id), "thumb": True}


def move_card_note(note_id, deck_name):
    """Move an AnkiTok card to another deck (made first if it does not exist). Works back and forth."""
    name = re.sub(r"[\x00-\x1f]", "", str(deck_name or "")).strip()
    if not name:
        raise Exception("the deck name is empty")
    note = mw.col.get_note(int(note_id))
    if "Video" not in note.keys():
        raise Exception("that is not an AnkiTok card")
    deck_id = ensure_deck_id(name)
    card_ids = list(note.card_ids())
    if hasattr(mw.col, "set_deck"):
        mw.col.set_deck(card_ids, deck_id)
    else:
        mw.col.decks.setDeck(card_ids, deck_id)
    try:
        refresh_anki_window()
    except Exception:
        pass
    return {"deck": name}


def set_card_post_id(note_id, post_id):
    """A private card was published: give its video the new post's id, so the card and the post are linked."""
    post_id = re.sub(r"[^A-Za-z0-9\-]", "", str(post_id or ""))
    if not post_id:
        raise Exception("this post has no id")
    note = mw.col.get_note(int(note_id))
    if "Video" not in note.keys():
        raise Exception("that is not an AnkiTok card")
    name = re.sub(r"<[^>]*>", "", str(note["Video"])).strip()
    name = re.sub(r"^\[(?:sound:)?(.*)\]$", r"\1", name).strip()
    src = os.path.join(mw.col.media.dir(), os.path.basename(name))
    if not os.path.isfile(src):
        raise Exception("the card's video file was not found")
    ext = os.path.splitext(name)[1]
    temp_dir = tempfile.mkdtemp(prefix="ankitok_")
    try:
        dst = os.path.join(temp_dir, "_ankitok_%s%s" % (post_id, ext))
        shutil.copy(src, dst)
        stored = add_to_media(dst)
    finally:
        shutil.rmtree(temp_dir, ignore_errors=True)
    note["Video"] = stored
    if hasattr(mw.col, "update_note"):
        mw.col.update_note(note)
    else:
        note.flush()
    return {"noteId": int(note_id), "video": stored}


def get_card_thumbs(note_ids):
    out = {}
    for nid in list(note_ids or [])[:4000]:
        try:
            with open(_card_thumb_path(nid), "rb") as f:
                out[str(int(nid))] = "data:image/jpeg;base64," + base64.b64encode(f.read()).decode()
        except (OSError, ValueError):
            pass
    return out


def delete_card_note(note_id):
    """Delete a card (its note). Anki's Edit -> Undo can bring it back."""
    nid = int(note_id)
    note = mw.col.get_note(nid)
    if "Video" not in note.keys():
        raise Exception("that is not an AnkiTok card")
    set_card_thumb(nid, "")
    if hasattr(mw.col, "remove_notes"):
        mw.col.remove_notes([nid])
    else:
        mw.col.remNotes([nid])
    try:
        mw.reset()
    except Exception:
        pass
    return {"deleted": nid}


def set_deck_thumb(name, image):
    image = str(image or "")
    if image and not re.match(r"^data:image/(jpeg|png|webp);base64,[A-Za-z0-9+/=]+$", image):
        raise Exception("that is not a usable picture")
    if len(image) > 400000:
        raise Exception("that picture is too big")
    config = mw.addonManager.getConfig(__name__) or {}
    table = dict(config.get("deck_thumbs") or {})
    if image:
        table[name] = image
    else:
        table.pop(name, None)
    config["deck_thumbs"] = table
    mw.addonManager.writeConfig(__name__, config)
    return {"name": name, "thumb": bool(image)}


def set_deck_visibility(name, visibility):
    if visibility not in ("public", "private"):
        raise Exception("visibility must be public or private")
    config = mw.addonManager.getConfig(__name__) or {}
    table = dict(config.get("deck_visibility") or {})
    table[name] = visibility
    config["deck_visibility"] = table
    mw.addonManager.writeConfig(__name__, config)
    return visibility


def open_add_window(card_id):
    """Open Anki's Add window using the AnkiTok note type and the card's deck, with the card's text copied in
    (the video must be added again: Anki's Add window can only make new notes)."""
    from aqt import dialogs
    card = mw.col.get_card(card_id)
    note = card.note()
    model = mw.col.models.by_name(NOTETYPE_NAME)
    deck_id = getattr(card, "odid", 0) or card.did
    dialog = dialogs.open("AddCards", mw)
    try:
        fresh = mw.col.new_note(model)
        for field in ("Subtitle", "Translation", "Keywords", "Rating", ROMAJI_FIELD):
            if field in note.keys() and field in fresh.keys():
                fresh[field] = note[field]
        if hasattr(dialog, "set_note"):
            dialog.set_note(fresh, deck_id)
        else:
            dialog.editor.set_note(fresh)
    except Exception:
        pass   # the window is open either way
    try:
        dialog.activateWindow()
        dialog.raise_()
    except Exception:
        pass
    return True


def open_deck_options(name):
    """Opens Anki's own options screen for a deck."""
    decks = mw.col.decks
    did = decks.id_for_name(name) if hasattr(decks, "id_for_name") else decks.id(name, create=False)
    if not did:
        raise Exception("that deck no longer exists")
    try:
        from aqt.deckoptions import display_options_for_deck_id
        display_options_for_deck_id(did)
    except ImportError:
        decks.select(did)
        mw.onDeckConf()
    return True


def open_browse(query=None):
    """Opens Anki's own Browse window, optionally already searching for something."""
    browser = None
    try:
        from aqt import dialogs
        browser = dialogs.open("Browser", mw)
    except Exception:
        browser = None
    if browser is None:
        # Older/newer Anki versions: use the main window's own Browse command
        mw.onBrowse()
        try:
            from aqt import dialogs
            browser = dialogs._instances.get("Browser")
        except Exception:
            browser = None
    if query and browser is not None:
        try:
            browser.search_for(str(query))
        except Exception:
            try:
                browser.form.searchEdit.lineEdit().setText(str(query))
                browser.onSearchActivated()
            except Exception:
                pass
    return True


def ensure_deck_id(name):
    """The id of a deck, creating it first if it doesn't exist (works on old and new Anki)."""
    decks = mw.col.decks
    if hasattr(decks, "id_for_name"):
        found = decks.id_for_name(name)
        if found:
            return found
    if hasattr(decks, "add_normal_deck_with_name"):
        return decks.add_normal_deck_with_name(name).id
    return decks.id(name)


def create_deck(name):
    name = re.sub(r"[\x00-\x1f]", "", str(name or "")).strip()
    if not name:
        raise Exception("the deck name is empty")
    ensure_deck_id(name)   # creates the deck if it does not exist yet
    refresh_anki_window()
    return name


def existing_deck_for_post(post_id):
    """Name of the deck a post's card is already in, or None."""
    note_ids = notes_for_post(post_id)
    if not note_ids:
        return None
    try:
        card = mw.col.get_note(note_ids[0]).cards()[0]
        return mw.col.decks.name(card.did)
    except Exception:
        return "Anki"


def list_added_posts():
    """Ids of the community posts that are already Anki cards."""
    found = set()
    if not mw.col.models.by_name(NOTETYPE_NAME):
        return []
    for note_id in mw.col.find_notes("note:%s" % NOTETYPE_NAME):
        note = mw.col.get_note(note_id)
        if "Video" in note.keys():
            match = POST_FILE_PATTERN.search(clean_video_field(note["Video"]))
            if match:
                found.add(match.group(1))
    return sorted(found)


KEYWORD_IMAGE_PATTERN = re.compile(r"^_ankitok_kw_[A-Za-z0-9]+\.(jpg|png|webp)$")
KEYWORD_AUDIO_PATTERN = re.compile(r"^_ankitok_kwa_[A-Za-z0-9]+\.mp3$")
MAX_KEYWORD_AUDIO_BYTES = 600 * 1024
MAX_KEYWORD_IMAGE_BYTES = 2 * 1024 * 1024
IMAGE_TYPES = {"image/jpeg": ".jpg", "image/png": ".png", "image/webp": ".webp"}


def prepare_keyword_images(keywords, folder):
    """Runs off the main thread: gets each keyword's picture (a data: URL from the Create tab, or a web
    address from a community post) into a file in `folder`. A picture that cannot be read is skipped."""
    for index, keyword in enumerate(keywords or []):
        if not isinstance(keyword, dict):
            continue
        source = str(keyword.get("image") or "")
        keyword.pop("_path", None)
        if not source:
            continue
        try:
            match = re.match(r"^data:(image/(?:jpeg|png|webp));base64,([A-Za-z0-9+/=]+)$", source)
            if match:
                data, ext = base64.b64decode(match.group(2)), IMAGE_TYPES[match.group(1)]
            elif source.startswith(("http://", "https://")):
                check_public_url(source)
                opener = urllib.request.build_opener(SafeRedirectHandler())
                with opener.open(urllib.request.Request(source, headers={"User-Agent": "AnkiTok"}), timeout=30) as response:
                    ctype = (response.headers.get("Content-Type") or "").split(";")[0].strip().lower()
                    if ctype not in IMAGE_TYPES:
                        continue
                    data, ext = response.read(MAX_KEYWORD_IMAGE_BYTES + 1), IMAGE_TYPES[ctype]
            else:
                continue
            if not data or len(data) > MAX_KEYWORD_IMAGE_BYTES:
                continue
            path = os.path.join(folder, "kwimg_%d%s" % (index, ext))
            with open(path, "wb") as handle:
                handle.write(data)
            keyword["_path"] = path
        except Exception:
            continue


def guess_voice_language(hint, text):
    """The voice language for a card: the one the site sent, else guessed from the letters in its text."""
    if hint and LANGUAGE_CODE.match(str(hint)):
        return str(hint)
    text = str(text or "")
    if re.search(r"[\u3040-\u30ff]", text):
        return "ja"
    if re.search(r"[\uac00-\ud7af]", text):
        return "ko"
    if re.search(r"[\u4e00-\u9fff]", text):
        return "zh-CN"
    if re.search(r"[\u0400-\u04ff]", text):
        return "ru"
    return "en"


def _clip_bytes(source):
    """The bytes of one clip from a data: URL or a web address (empty if it cannot be read)."""
    match = re.match(r"^data:audio/[A-Za-z0-9.+\-]+;base64,([A-Za-z0-9+/=]+)$", source)
    if match:
        return base64.b64decode(match.group(1))
    if source.startswith(("http://", "https://")):
        check_public_url(source)
        opener = urllib.request.build_opener(SafeRedirectHandler())
        with opener.open(urllib.request.Request(source, headers={"User-Agent": "AnkiTok"}), timeout=30) as response:
            return response.read(MAX_KEYWORD_AUDIO_BYTES + 1)
    return b""


def prepare_keyword_audio(keywords, folder, language=None, text=""):
    """Off the main thread: every keyword gets a spoken clip file in `folder`. A clip that came with it (a data: URL
    from Create, or a web address from a community post) is used if it can be read as an mp3; otherwise (or if there
    was none) a spoken one is made with Google's voice, because the computer voice that a browser has is not there
    inside Anki's card window. Problems are written to the AnkiTok problem log."""
    voice = guess_voice_language(language, text)
    for index, keyword in enumerate(keywords or []):
        if not isinstance(keyword, dict):
            continue
        keyword.pop("_audio_path", None)
        word = str(keyword.get("word") or "").strip()
        data = b""
        try:
            source = str(keyword.get("audio") or "")
            if source:
                data = _clip_bytes(source)
                if not data or len(data) > MAX_KEYWORD_AUDIO_BYTES or not (data[:3] == b"ID3" or data[:1] == b"\xff"):
                    data = b""
        except Exception as error:
            log_problem("keywordAudio clip", error)
            data = b""
        if not data and word and not keyword.get("audioFile"):
            try:
                lang = guess_voice_language(None, word) if voice == "en" and not is_latin_text(word) else voice
                data = _clip_bytes(word_audio(word, lang))
            except Exception as error:
                log_problem("keywordAudio voice", error)
                data = b""
        if not data or len(data) > MAX_KEYWORD_AUDIO_BYTES:
            continue
        try:
            path = os.path.join(folder, "kwaudio_%d.mp3" % index)
            with open(path, "wb") as handle:
                handle.write(data)
            keyword["_audio_path"] = path
        except Exception as error:
            log_problem("keywordAudio save", error)


def store_keyword_audio(keywords):
    """Main thread: put the prepared clips into Anki's media folder."""
    for keyword in keywords or []:
        path = keyword.pop("_audio_path", None) if isinstance(keyword, dict) else None
        if not path or not os.path.isfile(path):
            continue
        try:
            with open(path, "rb") as handle:
                digest = hashlib.sha1(handle.read()).hexdigest()[:12]
            named = os.path.join(os.path.dirname(path), "_ankitok_kwa_%s.mp3" % digest)
            os.replace(path, named)
            keyword["audioFile"] = add_to_media(named)
        except Exception:
            continue


def store_keyword_images(keywords):
    """Main thread: put the prepared pictures into Anki's media folder."""
    for keyword in keywords or []:
        path = keyword.pop("_path", None) if isinstance(keyword, dict) else None
        if not path or not os.path.isfile(path):
            continue
        try:
            with open(path, "rb") as handle:
                digest = hashlib.sha1(handle.read()).hexdigest()[:12]
            named = os.path.join(os.path.dirname(path), "_ankitok_kw_%s%s" % (digest, os.path.splitext(path)[1]))
            os.replace(path, named)
            keyword["imageFile"] = add_to_media(named)
        except Exception:
            continue


def keywords_to_field(keywords):
    """One line per keyword:  word | reading | meaning | picture | audio | example ¶ example
    (an example is written  sentence ⟶ translation; empty parts stay empty so the positions never move)"""
    lines = []
    clean = lambda value: str(value or "").replace("|", "/").replace("\n", " ").replace("¶", " ").strip()
    for keyword in keywords or []:
        parts = [clean(keyword.get(key)) for key in ("word", "reading", "definition")]
        if parts[1] == parts[0]:
            parts[1] = ""
        image = str(keyword.get("imageFile") or "")
        audio = str(keyword.get("audioFile") or "")
        examples = []
        for example in (keyword.get("examples") or [])[:3]:
            if isinstance(example, dict) and clean(example.get("t")):
                line = clean(example.get("t")) + " ⟶ " + clean(example.get("tr"))[:200]
                if clean(example.get("r")):
                    line += " ⟶ " + clean(example.get("r"))[:4000]
                examples.append(line)
        if not parts[0]:
            continue
        parts.append(image if KEYWORD_IMAGE_PATTERN.match(image) else "")
        parts.append(audio if KEYWORD_AUDIO_PATTERN.match(audio) else "")
        parts.append(" ¶ ".join(examples))
        parts.append(clean(keyword.get("romaji"))[:120])
        parts.append("1" if keyword.get("unsure") else "")
        while parts and not parts[-1]:
            parts.pop()
        lines.append(" | ".join(html.escape(p, quote=False) for p in parts))
    return "<br>".join(lines)


def refresh_anki_window():
    """Tell Anki's main window that decks / cards changed (so a new deck appears there right away)."""
    try:
        mw.reset()
    except Exception:
        try:
            mw.deckBrowser.refresh()
        except Exception:
            pass


def finish_add(post_id, video_path, params, stored_override=None):
    """Runs on the main thread: store the video, then create the note."""
    if stored_override:      # a second copy of a card in another deck reuses the video that is already stored
        stored_name = stored_override
    else:
        stored_name = add_to_media(video_path)
        store_keyword_images(params.get("keywords"))
        store_keyword_audio(params.get("keywords"))
    model = ensure_notetype()
    deck_name = re.sub(r"[\x00-\x1f]", "", str(params.get("deckName") or ADD_DECK_NAME)).strip()
    if not deck_name:
        raise Exception("the deck name is empty")
    deck_id = ensure_deck_id(deck_name)   # creates the deck if it does not exist yet
    if hasattr(mw.col, "new_note"):
        note = mw.col.new_note(model)
    else:
        from anki.notes import Note  # older Anki versions
        note = Note(mw.col, model)
    note["Video"] = stored_name
    note["Subtitle"] = html.escape(str(params.get("subtitle") or ""), quote=False)
    note["Translation"] = html.escape(str(params.get("translation") or ""), quote=False)
    note["Keywords"] = keywords_to_field(params.get("keywords"))
    if RATING_FIELD in note.keys():
        note[RATING_FIELD] = clean_rating(params.get("rating"))
    if ROMAJI_FIELD in note.keys():
        note[ROMAJI_FIELD] = html.escape(str(params.get("romaji") or "")[:3000], quote=False)
    if DESCRIPTION_FIELD in note.keys():
        note[DESCRIPTION_FIELD] = html.escape(str(params.get("description") or "")[:4000], quote=False)
    if LEVEL_FIELD in note.keys():
        note[LEVEL_FIELD] = clean_level(params.get("level"))
    timing = clean_timing(params.get("timing"))
    if timing and TIMING_FIELD in note.keys():
        note[TIMING_FIELD] = html.escape(json.dumps(timing, ensure_ascii=False), quote=False)
    if hasattr(mw.col, "add_note"):
        mw.col.add_note(note, deck_id)
    else:
        note.model()["did"] = deck_id
        mw.col.addNote(note)
    thumb = params.get("thumb")
    if thumb:
        try:   # the picture chosen in Create becomes the card's thumbnail
            set_card_thumb(note.id, thumb)
        except Exception:
            pass
    refresh_anki_window()   # so a deck made just now shows up in Anki's own deck list
    return stored_name


def refresh_existing_notes(post_id, params):
    """Sync pressed again: bring the Anki copy of a post up to date with the online one (text, timing / animation, keywords)."""
    try:
        ids = run_on_main(lambda: list(notes_for_post(post_id)))
        if not ids:
            return
        keywords = params.get("keywords")
        temp_dir = tempfile.mkdtemp(prefix="ankitok_")
        try:
            if keywords:
                prepare_keyword_images(keywords, temp_dir)
                prepare_keyword_audio(keywords, temp_dir, params.get("language"), params.get("subtitle") or "")

            def apply():
                store_keyword_images(keywords)
                store_keyword_audio(keywords)
                fields = {}
                for key in ("subtitle", "translation", "romaji", "rating", "timing"):
                    if key in params:
                        fields[key] = params[key]
                if keywords is not None:
                    fields["keywords"] = keywords
                for nid in ids:
                    update_card_fields(nid, fields)
            run_on_main(apply)
        finally:
            shutil.rmtree(temp_dir, ignore_errors=True)
    except Exception:
        pass


def add_post_to_anki(params):
    post_id = re.sub(r"[^A-Za-z0-9\-]", "", str(params.get("postId") or ""))
    if not post_id:
        raise Exception("this post has no id")
    clip = clean_clip(params.get("clip")) if params.get("clip") else None
    if clip:
        tl = [dict(x) for x in (params.get("timing") or []) if isinstance(x, dict)]
        if not tl:
            raise Exception("this card has no timed lines to clip")
        tl[0]["clip"] = clip
        params = dict(params)
        params["timing"] = tl
        target = re.sub(r"[\x00-\x1f]", "", str(params.get("deckName") or ADD_DECK_NAME)).strip()

        def look_clip():
            stored = None
            for nid in notes_for_post(post_id, True):
                note = mw.col.get_note(nid)
                if stored is None:
                    stored = clean_video_field(note["Video"])
                if TIMING_FIELD in note.keys() and ('"id": "%s"' % clip["id"]) in (note[TIMING_FIELD] or ""):
                    for card in note.cards():
                        if mw.col.decks.name(card.did) == target:
                            return ("exists", stored)
            return ("new", stored)
        state, stored = run_on_main(look_clip)
        if state == "exists":
            return {"status": "exists", "deck": target}
        if stored:
            run_on_main(lambda: finish_add(post_id, None, params, stored))
            return {"status": "added", "clip": True}
    if params.get("multiDeck") and not clip:
        # Saved decks: the same card may live in more than one deck (the all deck and the deck it came from)
        target = re.sub(r"[\x00-\x1f]", "", str(params.get("deckName") or ADD_DECK_NAME)).strip()

        def look():
            ids = notes_for_post(post_id)
            if not ids:
                return None
            for nid in ids:
                for card in mw.col.get_note(nid).cards():
                    if mw.col.decks.name(card.did) == target:
                        return ("exists", target)
            return ("copy", clean_video_field(mw.col.get_note(ids[0])["Video"]))
        seen = run_on_main(look)
        if seen and seen[0] == "exists":
            if params.get("refresh"):
                refresh_existing_notes(post_id, params)
            return {"status": "exists", "deck": seen[1]}
        if seen and seen[0] == "copy":
            run_on_main(lambda: finish_add(post_id, None, params, seen[1]))
            return {"status": "added", "converted": True}
        existing_deck = None
    elif not clip:
        existing_deck = run_on_main(lambda: existing_deck_for_post(post_id))
    else:
        existing_deck = None
    if existing_deck:
        if params.get("refresh"):
            refresh_existing_notes(post_id, params)
        return {"status": "exists", "deck": existing_deck}

    temp_dir = tempfile.mkdtemp(prefix="ankitok_")
    try:
        path, ext = download_video(params.get("videoUrl"), temp_dir)
        converted = True
        if ext == ".webm":
            final_path = os.path.join(temp_dir, "_ankitok_%s.webm" % post_id)
            os.replace(path, final_path)
        else:
            ffmpeg = find_ffmpeg()
            if ffmpeg:
                final_path = os.path.join(temp_dir, "_ankitok_%s.webm" % post_id)
                run_ffmpeg(ffmpeg, path, final_path)
            else:
                # No ffmpeg: keep the original; it can be converted later from the Tools menu
                final_path = os.path.join(temp_dir, "_ankitok_%s%s" % (post_id, ext))
                os.replace(path, final_path)
                converted = False
        prepare_keyword_images(params.get("keywords"), temp_dir)
        prepare_keyword_audio(params.get("keywords"), temp_dir, params.get("language"), params.get("subtitle") or "")
        run_on_main(lambda: finish_add(post_id, final_path, params))
        return {"status": "added", "converted": converted}
    finally:
        shutil.rmtree(temp_dir, ignore_errors=True)


# ---------------------------------------------------------------
# Videos chosen in the Creator tab: upload, convert, then make the card
# ---------------------------------------------------------------

UPLOAD_ROOT = os.path.join(tempfile.gettempdir(), "ankitok_uploads")
MAX_UPLOAD_BYTES = 1024 * 1024 * 1024
TOKEN_PATTERN = re.compile(r"^[0-9a-f]{32}$")
UPLOAD_EXTENSIONS = (".webm", ".mp4", ".mov", ".m4v", ".mkv")
CONTENT_TYPES = {".webm": "video/webm", ".mp4": "video/mp4", ".m4v": "video/mp4",
                 ".mov": "video/quicktime", ".mkv": "video/x-matroska",
                 ".jpg": "image/jpeg", ".png": "image/png", ".webp": "image/webp", ".mp3": "audio/mpeg"}


def upload_folder(token):
    if not TOKEN_PATTERN.match(token or ""):
        raise Exception("bad upload id")
    return os.path.join(UPLOAD_ROOT, token)


def find_upload_file(token):
    """The newest version of an uploaded video: the WebM if there is one."""
    folder = upload_folder(token)
    trimmed = os.path.join(folder, "trimmed.webm")
    if os.path.isfile(trimmed):
        return trimmed          # the cut the person chose
    webm = os.path.join(folder, "video.webm")
    if os.path.isfile(webm):
        return webm
    for name in sorted(os.listdir(folder)):
        if name.startswith("video."):
            return os.path.join(folder, name)
    raise Exception("the uploaded video was not found")


def cleanup_old_uploads():
    """Remove leftovers from earlier sessions (older than a day)."""
    try:
        for name in os.listdir(UPLOAD_ROOT):
            folder = os.path.join(UPLOAD_ROOT, name)
            if os.path.isdir(folder) and (time.time() - os.path.getmtime(folder)) > 86400:
                shutil.rmtree(folder, ignore_errors=True)
    except OSError:
        pass


TATOEBA_CODES = {"ja": "jpn", "en": "eng", "es": "spa", "fr": "fra", "de": "deu", "it": "ita", "pt": "por", "nl": "nld", "ko": "kor",
                 "zh-CN": "cmn", "zh": "cmn", "ru": "rus", "uk": "ukr", "pl": "pol", "tr": "tur", "ar": "ara", "iw": "heb", "hi": "hin",
                 "th": "tha", "vi": "vie", "id": "ind", "sv": "swe", "no": "nob", "da": "dan", "fi": "fin", "el": "ell", "cs": "ces",
                 "hu": "hun", "ro": "ron", "la": "lat", "eo": "epo", "bg": "bul", "hr": "hrv", "sk": "slk", "sl": "slv", "sr": "srp",
                 "ca": "cat", "eu": "eus", "ga": "gle", "af": "afr", "fa": "pes", "ur": "urd", "bn": "ben", "ta": "tam", "ms": "zsm",
                 "sw": "swa", "tl": "tgl", "lt": "lit", "lv": "lav", "et": "est", "is": "isl", "be": "bel", "kk": "kaz", "ka": "kat"}
LANGUAGE_CODE = re.compile(r"^[A-Za-z]{2,3}(-[A-Za-z]{2,4})?$")


def web_json(url, timeout=10, limit=2 * 1024 * 1024):
    request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 AnkiTok", "Accept": "application/json"})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        return json.loads(response.read(limit).decode("utf-8", "replace"))


def lookup_jisho(word):
    data = web_json("https://jisho.org/api/v1/search/words?" + urllib.parse.urlencode({"keyword": word}))
    entries = data.get("data") or []
    if not entries:
        return None
    best = entries[0]
    for entry in entries:
        if any((j.get("word") == word or j.get("reading") == word) for j in entry.get("japanese", [])):
            best = entry
            break
    reading = ""
    for j in best.get("japanese", []):
        if j.get("word") == word or not j.get("word"):
            reading = j.get("reading") or ""
            break
    if not reading and best.get("japanese"):
        reading = best["japanese"][0].get("reading") or ""
    meanings = []
    for sense in best.get("senses", []):
        defs = [d for d in sense.get("english_definitions", []) if d]
        if defs and "Wikipedia definition" not in (sense.get("parts_of_speech") or []):
            meanings.append("; ".join(defs[:4]))
        if len(meanings) >= 6:
            break
    return {"reading": reading, "meanings": meanings}


def lookup_google_word(word, source, target):
    query = urllib.parse.urlencode([("client", "gtx"), ("sl", source), ("tl", target), ("dt", "t"), ("dt", "bd"), ("dt", "rm"), ("q", word)])
    data = web_json("https://translate.googleapis.com/translate_a/single?" + query)
    translated, reading = "", ""
    for part in (data[0] or []):
        if isinstance(part, list) and part:
            if part[0]:
                translated += part[0]
            else:
                for slot in (3, 2):
                    candidate = part[slot] if len(part) > slot and isinstance(part[slot], str) else ""
                    if candidate and is_latin_text(candidate) and candidate.strip().lower() != translated.strip().lower():
                        reading += candidate.strip() + " "
                        break
    meanings = [translated.strip()] if translated.strip() else []
    if len(data) > 1 and isinstance(data[1], list):
        for entry in data[1]:
            try:
                for term in entry[1][:4]:
                    if term and term.lower() not in [m.lower() for m in meanings]:
                        meanings.append(term)
            except Exception:
                continue
    return {"reading": reading.strip(), "meanings": meanings[:6]}


def lookup_examples(word, source, target):
    src = TATOEBA_CODES.get(source)
    if not src:
        return []
    dst = TATOEBA_CODES.get(target, "eng")
    query = urllib.parse.urlencode({"from": src, "to": dst, "query": word, "orphans": "no", "unapproved": "no", "sort": "relevance"})
    data = web_json("https://tatoeba.org/en/api_v0/search?" + query)
    found = []
    for item in data.get("results") or []:
        text = str(item.get("text") or "").strip()
        if not text or len(text) > 70 or word not in text:
            continue
        translation = ""
        for group in item.get("translations") or []:
            for tr in (group if isinstance(group, list) else [group]):
                if isinstance(tr, dict) and tr.get("lang") == dst and tr.get("text"):
                    translation = str(tr["text"]).strip()
                    break
            if translation:
                break
        if translation and len(translation) <= 120:
            found.append({"t": text, "tr": translation})
        if len(found) >= 4:
            break
    return found


def lookup_word(word, source, target):
    """Everything useful about one word, from public dictionary websites:
    {"reading", "meanings": [...], "examples": [{"t", "tr"}]}. A part that can't be reached is just left empty."""
    word = re.sub(r"\s+", " ", str(word or "")).strip()[:60]
    if not word:
        raise Exception("no word to look up")
    source = source if source and LANGUAGE_CODE.match(str(source)) else "auto"
    target = target if target and LANGUAGE_CODE.match(str(target)) else "en"
    out = {"reading": "", "meanings": [], "examples": [], "problems": []}
    jobs = {}

    def run(name, func):
        try:
            jobs[name] = func()
        except Exception as error:
            jobs[name] = None
            out["problems"].append("%s: %s" % (name, str(error) or type(error).__name__))

    threads = []
    if source == "ja" and target.startswith("en"):
        threads.append(threading.Thread(target=run, args=("jisho", lambda: lookup_jisho(word))))
    threads.append(threading.Thread(target=run, args=("google", lambda: lookup_google_word(word, source, target))))
    threads.append(threading.Thread(target=run, args=("examples", lambda: lookup_examples(word, source, target))))
    for t in threads:
        t.start()
    for t in threads:
        t.join(25)
    main = jobs.get("jisho") or jobs.get("google")
    if main:
        out["reading"], out["meanings"] = main.get("reading", ""), main.get("meanings", [])
        if jobs.get("jisho") and jobs.get("google") and not out["reading"]:
            out["reading"] = jobs["google"].get("reading", "")
    out["examples"] = jobs.get("examples") or []
    out["romaji"] = ""
    # Romaji (or pinyin etc.) for the word and for every example sentence, from the same translator the sentence box uses
    if source != "en" and not is_latin_text(word):
        try:
            lines = [word] + [str(e.get("t") or "") for e in out["examples"]]
            readings = translate_lines(lines, source, target, True)
            out["romaji"] = readings[0]["r"]
            for example, reading in zip(out["examples"], readings[1:]):
                example["r"] = reading["r"]
        except Exception as error:
            out["problems"].append("romaji: %s" % (str(error) or type(error).__name__))
    return out


def word_audio(word, language):
    """A spoken version of the word as an mp3 (data: URL), from Google's text-to-speech voice, so it sounds the same everywhere."""
    word = re.sub(r"\s+", " ", str(word or "")).strip()[:100]
    if not word:
        raise Exception("no word to speak")
    language = language if language and LANGUAGE_CODE.match(str(language)) else "en"
    query = urllib.parse.urlencode({"ie": "UTF-8", "client": "tw-ob", "tl": language, "q": word})
    request = urllib.request.Request("https://translate.google.com/translate_tts?" + query,
                                     headers={"User-Agent": "Mozilla/5.0 AnkiTok", "Referer": "https://translate.google.com/"})
    try:
        with urllib.request.urlopen(request, timeout=15) as response:
            data = response.read(600 * 1024 + 1)
    except Exception as error:
        raise Exception("could not reach the voice service (%s)" % (str(error) or type(error).__name__))
    if not data or len(data) > 600 * 1024 or not (data[:3] == b"ID3" or data[:1] == b"\xff"):
        raise Exception("the voice service did not return audio")
    return "data:audio/mpeg;base64," + base64.b64encode(data).decode("ascii")


def is_latin_text(text):
    import unicodedata
    letters = [c for c in text if c.isalpha()]
    return bool(letters) and all(unicodedata.name(c, "").startswith("LATIN") for c in letters)


def translate_lines(lines, source, target, want_reading):
    """Ask Google Translate (its free web endpoint) to translate each line, and optionally give the
    source line's reading (romaji / pinyin / ...). Returns [{"t": translation, "r": reading}, ...]."""
    if not isinstance(lines, list) or len(lines) > 80:
        raise Exception("too many lines to translate at once")
    code = re.compile(r"^[A-Za-z]{2,3}(-[A-Za-z]{2,4})?$")
    source = source if source and code.match(str(source)) else "auto"
    target = str(target or "en")
    if not code.match(target):
        raise Exception("bad target language")
    results = []
    for line in lines:
        text = str(line or "").strip()[:600]
        if not text:
            results.append({"t": "", "r": ""})
            continue
        query = urllib.parse.urlencode([("client", "gtx"), ("sl", source), ("tl", target), ("dt", "t"), ("dt", "rm"), ("q", text)])
        request = urllib.request.Request("https://translate.googleapis.com/translate_a/single?" + query, headers={"User-Agent": "Mozilla/5.0 AnkiTok"})
        try:
            with urllib.request.urlopen(request, timeout=12) as response:
                data = json.loads(response.read(1024 * 1024).decode("utf-8", "replace"))
        except Exception as error:
            raise Exception("could not reach Google Translate (%s)" % (str(error) or type(error).__name__))
        translated, reading = "", ""
        for part in (data[0] or []) if isinstance(data, list) and data else []:
            if not isinstance(part, list) or not part:
                continue
            if part[0]:
                translated += part[0]
            else:
                # the reading entry: [null, null, <reading>, <other reading or the sentence>]; which slot holds the
                # source's reading depends on the languages, so take the Latin-letter one that isn't the translation
                for slot in (3, 2):
                    candidate = part[slot] if len(part) > slot and isinstance(part[slot], str) else ""
                    if candidate and is_latin_text(candidate) and candidate.strip().lower() != translated.strip().lower():
                        reading += candidate.strip() + " "
                        break
        results.append({"t": translated.strip(), "r": reading.strip() if want_reading else ""})
    return results


TEXT_SUB_CODECS = ("subrip", "srt", "ass", "ssa", "mov_text", "webvtt", "text", "subviewer", "microdvd")


def embedded_subtitles(token):
    """Subtitle tracks stored inside the chosen video file (mkv / mp4 / webm), as .srt text.
    Picture-based tracks (DVD / Blu-ray) can't be turned into text, so they are skipped."""
    folder = upload_folder(token)
    source = None
    if os.path.isdir(folder):
        for name in sorted(os.listdir(folder)):
            if name.startswith("video.") and not name.endswith(".webm"):
                source = os.path.join(folder, name)
        if not source and os.path.isfile(os.path.join(folder, "video.webm")):
            source = os.path.join(folder, "video.webm")
    ffmpeg = find_ffmpeg()
    if not source or not ffmpeg:
        return {"tracks": []}
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    probe = subprocess.run([ffmpeg, "-nostdin", "-protocol_whitelist", "file", "-i", source], capture_output=True, timeout=60, creationflags=flags)
    text = probe.stderr.decode("utf-8", "replace")
    tracks = []
    ordinal = 0
    for m in re.finditer(r"Stream #\d+:(\d+)(?:\(([^)]*)\))?[^\n]*?: Subtitle: (\w+)([^\n]*)", text):
        this = ordinal
        ordinal += 1
        codec = m.group(3).lower()
        if codec not in TEXT_SUB_CODECS or len(tracks) >= 8:
            continue
        title = ""
        t = re.search(r"title\s*:\s*([^\n]+)", text[m.end():m.end() + 400])
        if t:
            title = t.group(1).strip()[:60]
        try:
            out = subprocess.run([ffmpeg, "-nostdin", "-v", "error", "-protocol_whitelist", "file", "-i", source,
                                  "-map", "0:s:%d" % this, "-f", "srt", "-"], capture_output=True, timeout=120, creationflags=flags)
        except Exception:
            continue
        srt = out.stdout.decode("utf-8", "replace")
        if len(srt) > 2 * 1024 * 1024 or "-->" not in srt:
            continue
        tracks.append({"lang": (m.group(2) or "").strip(), "title": title, "codec": codec, "srt": srt})
    return {"tracks": tracks}


def convert_upload(token):
    path = find_upload_file(token)
    ext = os.path.splitext(path)[1]
    if ext == ".webm":
        return {"converted": True, "ext": ".webm"}
    ffmpeg = find_ffmpeg()
    if not ffmpeg:
        return {"converted": False, "ext": ext}
    run_ffmpeg(ffmpeg, path, os.path.join(upload_folder(token), "video.webm"))
    return {"converted": True, "ext": ".webm"}


def trim_upload(token, start, end, speed=1.0, crop=None, overlays=None):
    """Keep only the part of an uploaded video between start and end (seconds),
    optionally played faster or slower."""
    start, end, speed = float(start), float(end), float(speed or 1.0)
    if not (0.25 <= speed <= 4.0):
        raise Exception("the speed must be between 0.25x and 4x")
    if not (0 <= start < end) or end - start < 0.3 or end > 6 * 3600:
        raise Exception("choose a start and an end at least a third of a second apart")
    folder = upload_folder(token)
    source = os.path.join(folder, "video.webm")
    if not os.path.isfile(source):
        raise Exception("the video has not been prepared yet (is ffmpeg set up?)")
    ffmpeg = find_ffmpeg()
    if not ffmpeg:
        raise Exception("trimming needs ffmpeg: use Tools -> AnkiTok: set up ffmpeg")
    crop_box = None
    if crop:
        cx, cy, cw, ch = (float(crop[k]) for k in ("x", "y", "w", "h"))
        if not (0 <= cx < 1 and 0 <= cy < 1 and 0.05 <= cw <= 1 and 0.05 <= ch <= 1 and cx + cw <= 1.0001 and cy + ch <= 1.0001):
            raise Exception("the frame you chose is not inside the video")
        crop_box = (cx, cy, cw, ch)
    out = os.path.join(folder, "trimmed.tmp.webm")
    prepared = prepare_overlays(ffmpeg, source, folder, overlays, end - start)
    try:
        run_ffmpeg(ffmpeg, source, out, start=start, duration=end - start, speed=speed, crop=crop_box, overlays=prepared)
    finally:
        for o in prepared or []:
            try: os.remove(o["path"])
            except OSError: pass
    os.replace(out, os.path.join(folder, "trimmed.webm"))
    return {"start": start, "end": end, "speed": speed}


def describe_error(error):
    """Some errors have no message at all; always give the person something to read."""
    text = str(error).strip()
    if not text:
        return type(error).__name__
    return text if type(error) is Exception else "%s: %s" % (type(error).__name__, text)


def log_problem(where, error):
    """Keep the details of a failure in a small file next to the add-on's data (for bug reports)."""
    try:
        os.makedirs(DATA_FOLDER, exist_ok=True)
        with open(os.path.join(DATA_FOLDER, "last_error.txt"), "w", encoding="utf-8") as handle:
            handle.write("%s  %s\n%s" % (time.strftime("%Y-%m-%d %H:%M:%S"), where, "".join(traceback.format_exception(type(error), error, error.__traceback__))))
    except Exception:
        pass


def create_note_from_upload(params):
    token = params.get("token")
    path = find_upload_file(token)
    ext = os.path.splitext(path)[1]
    post_id = re.sub(r"[^A-Za-z0-9\-]", "", str(params.get("postId") or "")) or "local-" + token[:12]
    existing_deck = run_on_main(lambda: existing_deck_for_post(post_id))
    if existing_deck:
        return {"status": "exists", "deck": existing_deck}
    final_path = os.path.join(upload_folder(token), "_ankitok_%s%s" % (post_id, ext))
    # Copy, don't move: on Windows a file that the preview is still reading cannot be moved,
    # and if anything goes wrong below the original must still be there for another try.
    shutil.copyfile(path, final_path)
    try:
        prepare_keyword_images(params.get("keywords"), upload_folder(token))
        prepare_keyword_audio(params.get("keywords"), upload_folder(token), params.get("language"), params.get("subtitle") or "")
        run_on_main(lambda: finish_add(post_id, final_path, params))
    except Exception as error:
        try:
            os.remove(final_path)
        except OSError:
            pass
        log_problem("createNote", error)
        raise Exception(describe_error(error))
    shutil.rmtree(upload_folder(token), ignore_errors=True)
    return {"status": "added", "converted": ext == ".webm", "postId": post_id}


# ---------------------------------------------------------------
# The mini web server
# ---------------------------------------------------------------

class QuietHandler(SimpleHTTPRequestHandler):
    """Hands out the page, and answers the page's questions at /api."""

    def log_message(self, format, *args):
        pass

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def _reply(self, status, payload):
        body = json.dumps(payload).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _is_local_request(self, need_header=True):
        """Only our own page may ask. A custom header and the Host check keep
        other websites in your browser from controlling Anki. (A <video> tag cannot send
        a custom header, so video downloads rely on the Host check plus their secret,
        unguessable upload id instead.)"""
        allowed_hosts = ("localhost:%d" % PORT, "127.0.0.1:%d" % PORT)
        if (need_header and self.headers.get("X-AnkiTok") != "1") or self.headers.get("Host") not in allowed_hosts:
            self.send_error(403)
            return False
        return True

    def do_GET(self):
        if self.path.startswith("/converted/"):
            if not self._is_local_request(need_header=False):
                return
            try:
                token = self.path.split("/")[2].split("?")[0]
                self._serve_ranged(find_upload_file(token))
            except Exception:
                self.send_error(404)
            return
        if self.path.startswith("/anki-media/"):
            # Videos of AnkiTok cards that are in Anki's media folder (for the card grids and previews)
            if not self._is_local_request(need_header=False):
                return
            try:
                name = urllib.parse.unquote(self.path.split("/", 2)[2].split("?")[0])
                if not (re.match(r"^_ankitok_[A-Za-z0-9._\-]+\.(webm|mp4|mov)$", name) or KEYWORD_IMAGE_PATTERN.match(name) or KEYWORD_AUDIO_PATTERN.match(name)):
                    raise Exception("not an AnkiTok file")
                media_dir = run_on_main(lambda: mw.col.media.dir())
                path = os.path.join(media_dir, name)
                if os.path.dirname(os.path.abspath(path)) != os.path.abspath(media_dir):
                    raise Exception("bad name")
                self._serve_ranged(path)
            except (ConnectionError, BrokenPipeError, TimeoutError):
                pass   # the page stopped loading the video (normal for previews); nothing to report
            except Exception:
                try:
                    self.send_error(404)
                except Exception:
                    pass
            return
        super().do_GET()

    def _serve_ranged(self, path):
        """Send a video file, in pieces if the player asks (so that scrubbing works)."""
        ext = os.path.splitext(path)[1]
        size = os.path.getsize(path)
        start, end, status = 0, size - 1, 200
        match = re.match(r"bytes=(\d*)-(\d*)$", self.headers.get("Range", "").strip())
        if match and (match.group(1) or match.group(2)):
            if match.group(1):
                start = int(match.group(1))
                if match.group(2):
                    end = min(int(match.group(2)), size - 1)
            else:
                start = max(0, size - int(match.group(2)))
            if start >= size or start > end:
                self.send_response(416)
                self.send_header("Content-Range", "bytes */%d" % size)
                self.end_headers()
                return
            status = 206
        self.send_response(status)
        self.send_header("Content-Type", CONTENT_TYPES.get(ext, "application/octet-stream"))
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(end - start + 1))
        if status == 206:
            self.send_header("Content-Range", "bytes %d-%d/%d" % (start, end, size))
        self.end_headers()
        with open(path, "rb") as handle:
            handle.seek(start)
            remaining = end - start + 1
            while remaining > 0:
                chunk = handle.read(min(65536, remaining))
                if not chunk:
                    break
                self.wfile.write(chunk)
                remaining -= len(chunk)

    def do_POST(self):
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path not in ("/api", "/upload"):
            self.send_error(404)
            return
        if not self._is_local_request():
            return
        try:
            if parsed.path == "/upload":
                self._reply(200, {"result": self._save_upload(parsed), "error": None})
                return
            length = int(self.headers.get("Content-Length", "0"))
            request = json.loads(self.rfile.read(length) or b"{}")
            result = handle_action(request.get("action"), request.get("params", {}))
            self._reply(200, {"result": result, "error": None})
        except Exception as error:
            self._reply(200, {"result": None, "error": describe_error(error)})

    def _save_upload(self, parsed):
        length = int(self.headers.get("Content-Length", "0"))
        if length <= 0 or length > MAX_UPLOAD_BYTES:
            raise Exception("the video is empty or too large (over 1 GB)")
        name = urllib.parse.parse_qs(parsed.query).get("name", [""])[0].lower()
        ext = os.path.splitext(name)[1]
        if ext not in UPLOAD_EXTENSIONS:
            ext = ".mp4"
        token = uuid.uuid4().hex
        folder = upload_folder(token)
        os.makedirs(folder)
        remaining = length
        with open(os.path.join(folder, "video" + ext), "wb") as handle:
            while remaining > 0:
                chunk = self.rfile.read(min(1024 * 1024, remaining))
                if not chunk:
                    break
                handle.write(chunk)
                remaining -= len(chunk)
        if remaining > 0:
            shutil.rmtree(folder, ignore_errors=True)
            raise Exception("the upload was interrupted")
        return {"token": token, "ext": ext}


_server = None


def ensure_server():
    """Start the mini web server the first time it is needed."""
    global _server
    if _server is not None:
        return True
    try:
        handler = partial(QuietHandler, directory=WEB_FOLDER)
        class QuietServer(ThreadingHTTPServer):
            def handle_error(self, request, client_address):
                import sys
                if isinstance(sys.exc_info()[1], (ConnectionError, BrokenPipeError, TimeoutError)):
                    return   # the browser closed the connection early; not an error
                super().handle_error(request, client_address)
        _server = QuietServer(("127.0.0.1", PORT), handler)
    except OSError:
        return False
    cleanup_old_uploads()
    thread = threading.Thread(target=_server.serve_forever, daemon=True)
    thread.start()
    return True


# ---------------------------------------------------------------
# Converting videos to WebM (Anki's window cannot play MP4)
# ---------------------------------------------------------------

def find_ffmpeg():
    """Look for ffmpeg: the copy AnkiTok set up, then the PATH, then the usual install places."""
    if os.path.isfile(own_ffmpeg_path()):
        return own_ffmpeg_path()
    old_exe = os.path.join(OLD_FFMPEG_FOLDER, "ffmpeg.exe")   # installed by an earlier version
    if os.path.isfile(old_exe):
        return old_exe
    path = shutil.which("ffmpeg")
    if path:
        return path
    candidates = [
        os.path.join(os.environ.get("LOCALAPPDATA", ""), "Microsoft", "WinGet", "Links", "ffmpeg.exe"),
        r"C:\ffmpeg\bin\ffmpeg.exe",
        "/opt/homebrew/bin/ffmpeg",
        "/usr/local/bin/ffmpeg",
        "/usr/bin/ffmpeg",
    ]
    for candidate in candidates:
        if candidate and os.path.isfile(candidate):
            return candidate
    return None


def clean_video_field(value):
    """Turn what is in the Video field into a plain file name."""
    text = re.sub(r"<[^>]+>", "", value or "")
    text = html.unescape(text).replace("\xa0", " ").strip()
    match = re.match(r"^\[(?:sound:)?(.*)\]$", text)
    if match:
        text = match.group(1)
    return text.strip()


def atempo_chain(speed):
    """ffmpeg's atempo filter only accepts 0.5 to 2.0 each time, so bigger changes are chained."""
    parts = []
    while speed > 2.0:
        parts.append("atempo=2.0")
        speed /= 2.0
    while speed < 0.5:
        parts.append("atempo=0.5")
        speed /= 0.5
    parts.append("atempo=%.4f" % speed)
    return ",".join(parts)


MAX_OVERLAYS = 12
MAX_OVERLAY_BYTES = 6 * 1024 * 1024


def probe_video_size(ffmpeg, path):
    """The width and height of a video, read from what `ffmpeg -i` prints."""
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    result = subprocess.run([ffmpeg, "-nostdin", "-i", path], capture_output=True, timeout=60, creationflags=flags)
    text = result.stderr.decode("utf-8", "replace")
    m = re.search(r"Video:.*?,\s*(\d{2,5})x(\d{2,5})", text)
    if not m:
        raise Exception("could not read the video size")
    return int(m.group(1)), int(m.group(2))


def prepare_overlays(ffmpeg, source, folder, overlays, length):
    """Check the shapes sent by the page and save their pictures next to the video.
    Each overlay: {kind: solid|blur|mosaic, png: data URL, start, end (seconds into the clip), strength (pixels)}."""
    if not overlays:
        return None
    if not isinstance(overlays, list) or len(overlays) > MAX_OVERLAYS:
        raise Exception("at most %d shapes can be added" % MAX_OVERLAYS)
    width, height = probe_video_size(ffmpeg, source)
    out = []
    for n, o in enumerate(overlays):
        kind = o.get("kind")
        if kind not in ("solid", "blur", "mosaic"):
            raise Exception("unknown shape type")
        data = o.get("png") or ""
        prefix = "data:image/png;base64,"
        if not data.startswith(prefix):
            raise Exception("a shape picture is missing")
        raw = base64.b64decode(data[len(prefix):])
        if len(raw) > MAX_OVERLAY_BYTES or raw[:8] != b"\x89PNG\r\n\x1a\n":
            raise Exception("a shape picture is not valid")
        path = os.path.join(folder, "overlay%d.png" % n)
        with open(path, "wb") as f:
            f.write(raw)
        a = o.get("start"); b = o.get("end")
        a = 0.0 if a is None else max(0.0, float(a))
        b = float(length) + 1 if b is None else min(float(b), float(length) + 1)
        if not (b > a):
            continue
        strength = max(2, min(120, int(float(o.get("strength") or 20))))
        out.append({"kind": kind, "path": path, "start": a, "end": b, "strength": strength, "w": width, "h": height})
    return out or None


def run_ffmpeg(ffmpeg, in_path, out_path, start=None, duration=None, speed=1.0, crop=None, overlays=None):
    """Convert one video file to WebM (VP9 + Opus, at most 720 pixels wide).
    With start/duration (seconds) only that part of the video is kept.
    speed: 1.0 is normal, 2.0 plays twice as fast, 0.5 half as fast."""
    command = [
        ffmpeg, "-y", "-nostdin",
        "-protocol_whitelist", "file",          # a video may not make ffmpeg open anything else
    ]
    if start is not None:
        command += ["-ss", "%.3f" % start]
    if duration is not None:
        command += ["-t", "%.3f" % duration]   # (before -i: how much of the ORIGINAL video to read)
    command += ["-i", in_path]
    video_filter = "scale='min(720,iw)':-2"
    if crop:
        # crop is (x, y, w, h) as fractions of the picture; sizes are kept even, as video needs
        cx, cy, cw, ch = crop
        video_filter = ("crop=w='trunc(iw*%.5f/2)*2':h='trunc(ih*%.5f/2)*2':"
                        "x='min(trunc(iw*%.5f/2)*2,iw-ow)':y='min(trunc(ih*%.5f/2)*2,ih-oh)',%s"
                        % (cw, ch, cx, cy, video_filter))
    if abs(speed - 1.0) > 0.001:
        video_filter = "setpts=PTS/%.4f,%s" % (speed, video_filter)
        audio_args = ["-af", atempo_chain(speed)]
    else:
        audio_args = []
    if overlays:
        # Shapes are laid over the picture first, so they follow the framing and the speed
        for o in overlays:
            command += ["-loop", "1", "-i", o["path"]]
        parts, label = [], "[0:v]"
        for n, o in enumerate(overlays, start=1):
            nxt = "[s%d]" % n
            enable = "enable='between(t,%.3f,%.3f)'" % (o["start"], o["end"])
            w, h = o["w"], o["h"]
            parts.append("[%d:v]scale=%d:%d,format=rgba[p%d]" % (n, w, h, n))
            if o["kind"] == "solid":
                parts.append("%s[p%d]overlay=0:0:shortest=1:%s%s" % (label, n, enable, nxt))
            else:
                if o["kind"] == "blur":
                    effect = "gblur=sigma=%d" % max(1, o["strength"] // 2)
                else:
                    effect = "scale=%d:%d:flags=bilinear,scale=%d:%d:flags=neighbor" % (
                        max(1, w // o["strength"]), max(1, h // o["strength"]), w, h)
                parts.append("%ssplit[b%d][e%d]" % (label, n, n))
                parts.append("[p%d]alphaextract[m%d]" % (n, n))
                parts.append("[e%d]%s[f%d]" % (n, effect, n))
                parts.append("[f%d][m%d]alphamerge[g%d]" % (n, n, n))
                parts.append("[b%d][g%d]overlay=0:0:shortest=1:%s%s" % (n, n, enable, nxt))
            label = nxt
        parts.append("%s%s[vout]" % (label, video_filter))
        command += ["-filter_complex", ";".join(parts), "-map", "[vout]", "-map", "0:a?"]
    else:
        command += ["-vf", video_filter]
    command += audio_args + [
        "-c:v", "libvpx-vp9", "-crf", "34", "-b:v", "0",
        "-deadline", "realtime", "-cpu-used", "8", "-row-mt", "1",
        "-pix_fmt", "yuv420p",
        "-c:a", "libopus", "-b:a", "96k",
        "-f", "webm", out_path,
    ]
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)  # no black window flashing up on Windows
    result = subprocess.run(command, capture_output=True, timeout=1800, creationflags=flags)
    if result.returncode != 0 or not os.path.isfile(out_path):
        tail = result.stderr.decode("utf-8", "replace").strip().splitlines()[-3:]
        raise Exception(" | ".join(tail) or "ffmpeg failed")


def add_to_media(path):
    """Put a file into Anki's media folder and return the name Anki stored it under."""
    media = mw.col.media
    if hasattr(media, "add_file"):
        return media.add_file(path)
    if hasattr(media, "addFile"):
        return media.addFile(path)
    name = os.path.basename(path)
    shutil.copy(path, os.path.join(media.dir(), name))
    return name


_profile = None


def _handle_download(download):
    """Saves downloads (such as a feed video) into the Downloads folder."""
    try:
        folder = os.path.join(os.path.expanduser("~"), "Downloads")
        os.makedirs(folder, exist_ok=True)
        name = os.path.basename(download.downloadFileName() or "ankitok-video.webm")
        base, ext = os.path.splitext(name)
        candidate, n = name, 1
        while os.path.exists(os.path.join(folder, candidate)):   # never overwrite an existing file
            n += 1
            candidate = "%s (%d)%s" % (base, n, ext)
        download.setDownloadDirectory(folder)
        download.setDownloadFileName(candidate)
        download.accept()
    except Exception:
        try:
            download.cancel()
        except Exception:
            pass


def get_profile():
    """A browser profile that remembers its data (such as your login) between Anki sessions."""
    global _profile
    if _profile is None:
        storage = os.path.join(DATA_FOLDER, "webdata")
        os.makedirs(storage, exist_ok=True)
        profile = QWebEngineProfile("ankitok", mw)
        profile.setPersistentStoragePath(storage)
        profile.setCachePath(os.path.join(storage, "cache"))
        profile.setPersistentCookiesPolicy(QWebEngineProfile.PersistentCookiesPolicy.ForcePersistentCookies)
        try:
            profile.downloadRequested.connect(_handle_download)
        except Exception:
            pass
        _profile = profile
    return _profile


# ---------------------------------------------------------------
# Setting up ffmpeg for the user (Windows)
# ---------------------------------------------------------------
# One exact, known file is downloaded. It is only used if its size and
# SHA-256 fingerprint match what is written here.

FFMPEG_VERSION = "9.0.2"
FFMPEG_URL = "https://github.com/GyanD/codexffmpeg/releases/download/9.0.2/ffmpeg-9.0.2-essentials_build.zip"
FFMPEG_SHA256 = "60f467265b1e312373dbcd92200c2618a74850f98d3d078e94296bb3fa2047ba"
FFMPEG_ZIP_BYTES = 114768076
FFMPEG_FOLDER = os.path.join(DATA_FOLDER, "ffmpeg")
OLD_FFMPEG_FOLDER = os.path.join(OLD_DATA_FOLDER, "ffmpeg")


def own_ffmpeg_path():
    return os.path.join(FFMPEG_FOLDER, "ffmpeg.exe")


def can_auto_install_ffmpeg():
    return platform.system() == "Windows" and platform.machine().lower() in ("amd64", "x86_64")


def download_ffmpeg_zip(update):
    """Download the zip and check it. Returns the path, or raises an error."""
    free = shutil.disk_usage(tempfile.gettempdir()).free
    if free < 400 * 1024 * 1024:
        raise Exception("there is not enough free disk space (about 400 MB are needed)")
    zip_path = os.path.join(tempfile.gettempdir(), "ankitok_ffmpeg_%s.zip" % FFMPEG_VERSION)
    fingerprint = hashlib.sha256()
    total = 0
    try:
        last_problem = None
        # Up to 3 tries. If the computer cannot check GitHub's certificate (common behind some
        # antivirus / school / work networks) the last try skips that check; this is safe here
        # because the file is only used if its size and SHA-256 fingerprint match exactly.
        for attempt in range(3):
            total = 0
            fingerprint = hashlib.sha256()
            try:
                context = ssl._create_unverified_context() if attempt == 2 else None
                request = urllib.request.Request(FFMPEG_URL, headers={"User-Agent": "AnkiTok"})
                with urllib.request.urlopen(request, timeout=60, context=context) as response, open(zip_path, "wb") as out:
                    while True:
                        chunk = response.read(1024 * 1024)
                        if not chunk:
                            break
                        total += len(chunk)
                        if total > FFMPEG_ZIP_BYTES:
                            raise Exception("the download is larger than expected")
                        fingerprint.update(chunk)
                        out.write(chunk)
                        update("Downloading ffmpeg... %d%%%s" % (int(total * 100 / FFMPEG_ZIP_BYTES), "" if attempt == 0 else " (try %d)" % (attempt + 1)))
                if total != FFMPEG_ZIP_BYTES:
                    raise Exception("the download was incomplete")
                last_problem = None
                break
            except Exception as error:
                last_problem = error
                time.sleep(2)
        if last_problem is not None:
            raise last_problem
        if total != FFMPEG_ZIP_BYTES:
            raise Exception("the download was incomplete")
        if fingerprint.hexdigest() != FFMPEG_SHA256:
            raise Exception("the downloaded file does not match the expected fingerprint, so it was not used")
    except Exception:
        try:
            os.remove(zip_path)
        except OSError:
            pass
        raise
    return zip_path


def unpack_ffmpeg(zip_path, update):
    """Take ffmpeg.exe out of the zip, test it, and put it in AnkiTok's folder."""
    update("Unpacking ffmpeg...")
    os.makedirs(FFMPEG_FOLDER, exist_ok=True)
    new_exe = os.path.join(FFMPEG_FOLDER, "ffmpeg_new.exe")
    with zipfile.ZipFile(zip_path) as archive:
        names = archive.namelist()
        exe_names = [n for n in names if n.endswith("/bin/ffmpeg.exe")]
        if len(exe_names) != 1:
            raise Exception("ffmpeg.exe was not found in the download")
        with archive.open(exe_names[0]) as source, open(new_exe, "wb") as target:
            shutil.copyfileobj(source, target)
        license_names = [n for n in names if n.count("/") == 1 and n.endswith("/LICENSE")]
        if license_names:
            with archive.open(license_names[0]) as source, open(os.path.join(FFMPEG_FOLDER, "LICENSE.txt"), "wb") as target:
                shutil.copyfileobj(source, target)
    try:
        os.chmod(new_exe, 0o755)
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        version = subprocess.run([new_exe, "-version"], capture_output=True, timeout=30, creationflags=flags)
        encoders = subprocess.run([new_exe, "-hide_banner", "-encoders"], capture_output=True, timeout=30, creationflags=flags)
        first_line = version.stdout.decode("utf-8", "replace").splitlines()[0] if version.stdout else ""
        encoder_text = encoders.stdout.decode("utf-8", "replace")
        if "ffmpeg version" not in first_line or "libvpx-vp9" not in encoder_text or "libopus" not in encoder_text:
            raise Exception("the downloaded ffmpeg did not pass its self-test (an antivirus program may have blocked it)")
        os.replace(new_exe, own_ffmpeg_path())
    finally:
        try:
            os.remove(new_exe)
        except OSError:
            pass


def install_ffmpeg_now():
    """Download and set up ffmpeg in the background, then report."""
    def work():
        def update(label):
            try:
                mw.taskman.run_on_main(lambda: mw.progress.update(label=label))
            except Exception:
                pass
        zip_path = download_ffmpeg_zip(update)
        try:
            unpack_ffmpeg(zip_path, update)
        finally:
            try:
                os.remove(zip_path)
            except OSError:
                pass

    def done(future):
        try:
            future.result()
        except Exception as error:
            log_problem("ffmpeg setup", error)
            showWarning("ffmpeg could not be set up.\n\nThe reason: %s\n(%s)\n\nTwo other ways:\n"
                        "1) Download ffmpeg yourself, unzip it, then use Tools \u2192 AnkiTok: choose ffmpeg file... and pick ffmpeg.exe (it is in the bin folder).\n"
                        "2) %s\n\nThe details were saved in last_error.txt in AnkiTok's data folder."
                        % (describe_error(error) if "describe_error" in globals() else error, type(error).__name__, ffmpeg_install_hint()))
            return
        showInfo("ffmpeg %s is set up. AnkiTok can now convert videos, with no restart needed." % FFMPEG_VERSION)

    mw.taskman.with_progress(work, done, label="Downloading ffmpeg (about 115 MB)...", parent=mw)


def choose_ffmpeg_file():
    """Menu item: pick an ffmpeg.exe you downloaded yourself. AnkiTok tests it and keeps a copy."""
    from aqt.utils import getFile
    path = getFile(mw, "Choose ffmpeg (ffmpeg.exe)", None, key="ankitok_ffmpeg")
    if not path:
        return
    try:
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        test = subprocess.run([path, "-version"], capture_output=True, timeout=30, creationflags=flags)
        first = test.stdout.decode("utf-8", "replace").splitlines()[0] if test.stdout else ""
        if "ffmpeg version" not in first:
            raise Exception("that file does not look like ffmpeg")
        encoders = subprocess.run([path, "-hide_banner", "-encoders"], capture_output=True, timeout=30, creationflags=flags).stdout.decode("utf-8", "replace")
        os.makedirs(FFMPEG_FOLDER, exist_ok=True)
        shutil.copyfile(path, own_ffmpeg_path())
        note = "" if ("libvpx-vp9" in encoders and "libopus" in encoders) else \
            "\n\nNote: this build has no VP9/Opus encoder, so some conversions may fail. The 'essentials' or 'full' build from gyan.dev works."
        showInfo("ffmpeg is set up (%s).%s" % (first, note))
    except Exception as error:
        log_problem("choose ffmpeg", error)
        showWarning("That file could not be used: %s" % error)


def ffmpeg_question():
    return (
        "AnkiTok will download ffmpeg %s (about 115 MB) from github.com/GyanD/codexffmpeg and keep it "
        "inside the add-on's own folder. The file is checked against a known size and fingerprint, "
        "and thrown away if it does not match.\n\nContinue?" % FFMPEG_VERSION
    )


def setup_ffmpeg():
    """Menu item: Tools -> AnkiTok: set up ffmpeg"""
    existing = find_ffmpeg()
    if existing:
        showInfo("ffmpeg is already set up:\n%s" % existing)
        return
    if not can_auto_install_ffmpeg():
        showInfo("Automatic setup is only available on 64-bit Windows.\n\n" + ffmpeg_install_hint())
        return
    if askUser(ffmpeg_question(), parent=mw):
        install_ffmpeg_now()


# ---------------------------------------------------------------
# Help for first-time users, and a setup check for bug reports
# ---------------------------------------------------------------

def ffmpeg_install_hint():
    system = platform.system()
    if system == "Windows":
        how = "Open the Command Prompt and run:   winget install Gyan.FFmpeg"
    elif system == "Darwin":
        how = "In the Terminal, run:   brew install ffmpeg   (this needs Homebrew, from brew.sh)"
    else:
        how = "In a terminal, install the ffmpeg package, for example:   sudo apt install ffmpeg"
    return how + "\n\nThen close Anki completely and open it again."


def welcome_status(mark_seen):
    """Has the first-run tip already been shown? With markSeen it is remembered for next time."""
    config = mw.addonManager.getConfig(__name__) or {}
    seen = bool(config.get("welcome_shown"))
    if mark_seen and not seen:
        config["welcome_shown"] = True
        mw.addonManager.writeConfig(__name__, config)
    return {"seen": seen}


def show_ffmpeg_hint_once():
    """Tell new users about ffmpeg one time, if it is missing."""
    if find_ffmpeg():
        return
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        if config.get("ffmpeg_hint_shown"):
            return
        config["ffmpeg_hint_shown"] = True
        mw.addonManager.writeConfig(__name__, config)
    except Exception:
        pass
    intro = (
        "AnkiTok works best with ffmpeg, a free tool that converts videos so they play "
        "inside Anki's window. It was not found on this computer.\n\n"
        "Without it, videos from the feed and your own MP4 files won't play in this window "
        "(you can still open AnkiTok in your browser from the Tools menu).\n\n"
    )
    if can_auto_install_ffmpeg():
        if askUser(intro + ffmpeg_question(), parent=mw):
            install_ffmpeg_now()
        else:
            showInfo("No problem. You can set it up any time with Tools \u2192 AnkiTok: set up ffmpeg.")
        return
    showInfo(intro + ffmpeg_install_hint())


def check_setup():
    """A short report that helps when something does not work."""
    lines = ["AnkiTok: %s" % ADDON_VERSION]
    try:
        from aqt import appVersion
        lines.append("Anki: %s" % appVersion)
    except Exception:
        lines.append("Anki: (version unknown)")
    lines.append("System: %s" % platform.platform())
    lines.append("Python: %s" % platform.python_version())
    try:
        from aqt.qt import PYQT_VERSION_STR, QT_VERSION_STR
        lines.append("Qt: %s, PyQt: %s" % (QT_VERSION_STR, PYQT_VERSION_STR))
    except Exception:
        pass

    ffmpeg = find_ffmpeg()
    if not ffmpeg:
        lines.append("ffmpeg: NOT FOUND")
        lines.append("  " + ffmpeg_install_hint().replace("\n", "\n  "))
    else:
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            version = subprocess.run([ffmpeg, "-version"], capture_output=True, timeout=20, creationflags=flags)
            lines.append("ffmpeg: %s%s" % (ffmpeg, "  (set up by AnkiTok)" if ffmpeg == own_ffmpeg_path() else ""))
            lines.append("  " + version.stdout.decode("utf-8", "replace").splitlines()[0])
            encoders = subprocess.run([ffmpeg, "-hide_banner", "-encoders"], capture_output=True, timeout=20, creationflags=flags)
            text = encoders.stdout.decode("utf-8", "replace")
            for name in ("libvpx-vp9", "libopus"):
                lines.append("  encoder %s: %s" % (name, "yes" if name in text else "MISSING (conversion will fail)"))
        except Exception as error:
            lines.append("ffmpeg found at %s but it could not be run: %s" % (ffmpeg, error))

    lines.append("Page server: %s (port %d)" % ("running" if _server is not None else "not started yet", PORT))
    try:
        notetype = mw.col.models.by_name(NOTETYPE_NAME)
        lines.append("AnkiTok note type: %s" % ("found" if notetype else "not created yet (made on first Add to Anki)"))
        if notetype:
            lines.append("AnkiTok cards: %d" % len(mw.col.find_cards("note:%s" % NOTETYPE_NAME)))
        lines.append("Decks: %d" % len(list_decks()))
        lines.append("Media folder: %s" % mw.col.media.dir())
    except Exception as error:
        lines.append("Collection: could not be read (%s)" % error)

    report = "\n".join(lines)
    try:
        showText(report, title="AnkiTok setup check", copyBtn=True)
    except TypeError:
        showText(report, title="AnkiTok setup check")


_ankitok_window = None
_ankitok_view = None


def open_ankitok():
    if not ensure_server():
        showWarning(
            "AnkiTok could not start its page server on port %d.\n\n"
            "If another program (or your own local server) is using it, stop it and try again." % PORT
        )
        return

    show_ffmpeg_hint_once()

    # Already open? Bring it to the front instead of opening a second one.
    global _ankitok_window
    if _ankitok_window is not None:
        try:
            _ankitok_window.show()
            _ankitok_window.raise_()
            _ankitok_window.activateWindow()
            return
        except Exception:
            _ankitok_window = None

    dialog = QDialog(mw)
    dialog.setWindowTitle("AnkiTok")
    try:
        from aqt.qt import QIcon
        dialog.setWindowIcon(QIcon(os.path.join(os.path.dirname(__file__), "icon.png")))
    except Exception:
        pass
    # Default shape: a tall phone-like window, nearly the full height of the screen, centred
    width, height = 500, 830
    area = None
    try:
        area = mw.screen().availableGeometry()
        height = int(area.height() * 0.955)
        width = min(int(height * 0.6), int(area.width() * 0.9))
    except Exception:
        pass
    dialog.resize(width, height)
    try:
        if area is not None:
            dialog.move(area.x() + (area.width() - width) // 2, area.y())
    except Exception:
        pass
    # Give the window a maximize button (double-clicking its title bar maximizes it too)
    try:
        dialog.setWindowFlags(dialog.windowFlags() | Qt.WindowType.WindowMaximizeButtonHint | Qt.WindowType.WindowMinimizeButtonHint)
    except Exception:
        pass

    layout = QVBoxLayout(dialog)
    layout.setContentsMargins(0, 0, 0, 0)

    view = QWebEngineView(dialog)
    if QWebEngineProfile is not None:
        try:
            page = QWebEnginePage(get_profile(), view)
            view.setPage(page)
            hook_capture(page)
        except Exception:
            pass  # fall back to the default profile
    view.load(QUrl("http://localhost:%d/" % PORT))
    layout.addWidget(view)
    global _ankitok_view
    _ankitok_view = view

    # Lets the page (double-click on its top bar, or F11) switch full screen on and off
    global _ankitok_window_ref_for_fullscreen
    _ankitok_window_ref_for_fullscreen = dialog

    # show() (not exec()) keeps Anki's own window usable while AnkiTok is open.
    # Keep a reference so Python doesn't throw the window away.
    _ankitok_window = dialog

    def _forget(*_args):
        global _ankitok_window
        _ankitok_window = None

    try:
        qconnect(dialog.finished, _forget)
    except Exception:
        pass
    dialog.show()


_ankitok_window_ref_for_fullscreen = None


# ---------------------------------------------------------------
# Screen recorder: the page records itself, these pieces save the file
# ---------------------------------------------------------------
_rec_state = {"path": None}


def rec_folder():
    base = os.path.join(os.path.expanduser("~"), "Videos")
    if not os.path.isdir(base):
        base = os.path.expanduser("~")
    folder = os.path.join(base, "AnkiTok recordings")
    os.makedirs(folder, exist_ok=True)
    return folder


def rec_chunk(params):
    """One piece of the recording arrives (base64). The first piece starts a new file."""
    data = base64.b64decode(params.get("data") or "")
    if params.get("kind") == "audio":
        apath = _rec_state.get("apath")
        if not apath:
            return {"bytes": 0}
        with open(apath, "ab") as fh:
            fh.write(data)
        return {"bytes": len(data)}
    if params.get("first") or not _rec_state["path"]:
        _rec_state["path"] = os.path.join(rec_folder(), "AnkiTok-" + time.strftime("%Y-%m-%d-%H%M%S") + ".webm")
        open(_rec_state["path"], "wb").close()
    with open(_rec_state["path"], "ab") as fh:
        fh.write(data)
    return {"bytes": len(data)}


def rec_finish():
    """The recording is complete: make it an mp4 if ffmpeg is there, then show the folder."""
    path = _rec_state["path"]
    _rec_state["path"] = None
    if not path or not os.path.isfile(path):
        raise Exception("there is no recording to finish")
    final, converted = path, False
    ffmpeg = find_ffmpeg()
    if ffmpeg:
        mp4 = os.path.splitext(path)[0] + ".mp4"
        try:
            flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
            subprocess.run([ffmpeg, "-y", "-i", path, "-c:v", "libx264", "-preset", "veryfast", "-crf", "23", "-pix_fmt", "yuv420p",
                            "-c:a", "aac", "-movflags", "+faststart", mp4], check=True, timeout=1800,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=flags)
            if os.path.isfile(mp4) and os.path.getsize(mp4) > 1000:
                os.remove(path)
                final, converted = mp4, True
        except Exception:
            pass
    folder = os.path.dirname(final)
    try:
        run_on_main(lambda: QDesktopServices.openUrl(QUrl.fromLocalFile(folder)))
    except Exception:
        pass
    return {"path": final, "folder": folder, "mp4": converted}


def rec_native_start():
    """Fallback recorder: ffmpeg films the AnkiTok window area of the desktop (Windows)."""
    if platform.system() != "Windows":
        raise Exception("this fallback recorder only works on Windows")
    ffmpeg = find_ffmpeg()
    if not ffmpeg:
        raise Exception("ffmpeg is not installed yet. Open AnkiTok's video tools once so it can download it, then try again")
    def geometry():
        w = _ankitok_window_ref_for_fullscreen
        r = w.frameGeometry()
        d = w.devicePixelRatioF()
        x, y, wd, ht = int(r.x() * d), int(r.y() * d), int(r.width() * d), int(r.height() * d)
        return max(x, 0), max(y, 0), wd - wd % 2, ht - ht % 2
    x, y, wd, ht = run_on_main(geometry)
    stamp = time.strftime("%Y-%m-%d-%H%M%S")
    folder = rec_folder()
    video = os.path.join(folder, "AnkiTok-" + stamp + "-video.mp4")
    _rec_state["apath"] = os.path.join(folder, "AnkiTok-" + stamp + "-audio.webm")
    open(_rec_state["apath"], "wb").close()
    _rec_state["video"] = video
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    _rec_state["proc"] = subprocess.Popen(
        [ffmpeg, "-y", "-f", "gdigrab", "-framerate", "30", "-draw_mouse", "1", "-offset_x", str(x), "-offset_y", str(y),
         "-video_size", "%dx%d" % (wd, ht), "-i", "desktop", "-c:v", "libx264", "-preset", "ultrafast", "-crf", "23",
         "-pix_fmt", "yuv420p", video],
        stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=flags)
    # note the moment the first picture is written, so the sound can be lined up with it later
    t_end = time.time() + 6
    while time.time() < t_end:
        if _rec_state["proc"].poll() is not None:
            break
        try:
            if os.path.getsize(video) > 0:
                break
        except Exception:
            pass
        time.sleep(0.01)
    _rec_state["vstart"] = time.time()
    if _rec_state["proc"].poll() is not None:
        _rec_state["proc"] = None
        raise Exception("ffmpeg could not start recording the screen")
    return {"ok": True}


def rec_native_finish(params=None):
    proc = _rec_state.pop("proc", None)
    video = _rec_state.pop("video", None)
    apath = _rec_state.pop("apath", None)
    vstart = _rec_state.pop("vstart", None)
    offset = 0.0
    try:
        if vstart and params and params.get("aStart"):
            offset = float(params["aStart"]) / 1000.0 - vstart   # seconds the sound started after the picture
            if abs(offset) > 10:
                offset = 0.0
    except Exception:
        offset = 0.0
    if not proc or not video:
        raise Exception("there is no recording to finish")
    try:
        proc.stdin.write(b"q")
        proc.stdin.flush()
        proc.wait(timeout=60)
    except Exception:
        try:
            proc.kill()
        except Exception:
            pass
    if not os.path.isfile(video) or os.path.getsize(video) < 1000:
        raise Exception("the screen video came out empty")
    final = video[:-len("-video.mp4")] + ".mp4"
    ffmpeg = find_ffmpeg()
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    try:
        if apath and os.path.getsize(apath) > 500:
            shift = ["-itsoffset", "%.3f" % offset] if offset > 0 else (["-ss", "%.3f" % -offset] if offset < 0 else [])
            subprocess.run([ffmpeg, "-y", "-i", video] + shift + ["-i", apath, "-c:v", "copy", "-c:a", "aac", "-shortest", final],
                           check=True, timeout=1800, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=flags)
            os.remove(video)
        else:
            os.replace(video, final)
    except Exception:
        final = video
    try:
        if apath and os.path.isfile(apath):
            os.remove(apath)
    except Exception:
        pass
    folder = os.path.dirname(final)
    try:
        run_on_main(lambda: QDesktopServices.openUrl(QUrl.fromLocalFile(folder)))
    except Exception:
        pass
    return {"path": final, "folder": folder, "mp4": True}


def hook_capture(page):
    """Lets the page record its own window (Qt 6.7 and newer asks which window to share: pick AnkiTok)."""
    def pick(request):
        _rec_state["pick"] = "asked"
        try:
            windows = request.windowsModel()
            names = []
            for row in range(windows.rowCount() if _rec_state.get("mode") != "screen" else 0):
                index = windows.index(row, 0)
                names.append(str(windows.data(index)))
                if "ankitok" in names[-1].lower():
                    _rec_state["pick"] = "window " + names[-1]
                    request.selectWindow(index)
                    return
            screens = request.screensModel()
            _rec_state["pick"] = "screen (windows: %s)" % ", ".join(names[:6])
            request.selectScreen(screens.index(0, 0))
        except Exception as exc:
            _rec_state["pick"] = "error " + repr(exc)
            try:
                request.cancel()
            except Exception:
                pass

    try:
        page.desktopMediaRequested.connect(pick)
    except Exception:
        pass

    def allow(url, feature):
        try:
            names = ("MediaAudioCapture", "MediaVideoCapture", "MediaAudioVideoCapture", "DesktopVideoCapture", "DesktopAudioVideoCapture")
            if feature.name in names and url.host() in ("localhost", "127.0.0.1"):
                page.setFeaturePermission(url, feature, QWebEnginePage.PermissionPolicy.PermissionGrantedByUser)
        except Exception:
            pass

    try:
        page.featurePermissionRequested.connect(allow)
    except Exception:
        pass


def toggle_fullscreen():
    window = _ankitok_window_ref_for_fullscreen
    if window is None:
        raise Exception("the AnkiTok window is not open")
    if window.isFullScreen():
        window.showNormal()
        return {"fullscreen": False}
    window.showFullScreen()
    return {"fullscreen": True}


def open_in_browser():
    """Open the same page in your normal browser, which plays MP4 videos."""
    if not ensure_server():
        showWarning(
            "AnkiTok could not start its page server on port %d.\n\n"
            "If another program (or your own local server) is using it, stop it and try again." % PORT
        )
        return
    QDesktopServices.openUrl(QUrl("http://localhost:%d/" % PORT))


# ---------------------------------------------------------------
# Card files: a .ankitokcard (a zip with card.json + the video) becomes cards in Anki
# ---------------------------------------------------------------

CARD_FILE_MAX_BYTES = 400 * 1024 * 1024


def import_card_file(path):
    """Add the cards in a card file to Anki. Returns (added, skipped_names). Runs on the main thread."""
    if not zipfile.is_zipfile(path):
        raise Exception("that is not an AnkiTok card file")
    added, skipped = [], []
    with zipfile.ZipFile(path) as zf:
        names = {os.path.basename(i.filename): i for i in zf.infolist() if not i.is_dir()}
        if sum(i.file_size for i in zf.infolist()) > CARD_FILE_MAX_BYTES:
            raise Exception("this card file is too big")
        if "card.json" not in names:
            raise Exception("card.json is missing from this card file")
        spec = json.loads(zf.read(names["card.json"]).decode("utf-8"))
        cards = spec.get("cards")
        if not isinstance(cards, list) or not cards or len(cards) > 100:
            raise Exception("this card file has no cards in it")
        pack_id = re.sub(r"[^A-Za-z0-9\-]", "", str(spec.get("packId") or "")) or hashlib.sha1(path.encode("utf-8")).hexdigest()[:12]
        for index, card in enumerate(cards):
            video_name = os.path.basename(str(card.get("video") or ""))
            ext = os.path.splitext(video_name)[1].lower()
            if ext not in (".webm", ".mp4", ".mov") or video_name not in names:
                raise Exception("card %d: the video file is missing" % (index + 1))
            post_id = "local-" + hashlib.sha1(("%s-%d" % (pack_id, index)).encode("utf-8")).hexdigest()[:12]
            existing = existing_deck_for_post(post_id)
            if existing:
                skipped.append(card.get("subtitle", "")[:30] or video_name)
                continue
            temp_dir = tempfile.mkdtemp(prefix="ankitok_")
            try:
                video_path = os.path.join(temp_dir, "_ankitok_%s%s" % (post_id, ext))
                with zf.open(names[video_name]) as src, open(video_path, "wb") as dst:
                    shutil.copyfileobj(src, dst)
                thumb = ""
                thumb_name = os.path.basename(str(card.get("thumb") or ""))
                if thumb_name and thumb_name in names and names[thumb_name].file_size < 400000:
                    thumb = "data:image/jpeg;base64," + base64.b64encode(zf.read(names[thumb_name])).decode()
                keywords = []
                for k in (card.get("keywords") or [])[:40]:
                    keywords.append({"word": str(k.get("word") or "")[:100], "reading": str(k.get("reading") or "")[:100],
                                     "definition": str(k.get("definition") or "")[:4000], "unsure": bool(k.get("unsure"))})
                params = {
                    "deckName": card.get("deckName") or spec.get("deckName") or ADD_DECK_NAME,
                    "subtitle": str(card.get("subtitle") or "")[:3000],
                    "translation": str(card.get("translation") or "")[:3000],
                    "romaji": str(card.get("romaji") or "")[:3000],
                    "description": str(card.get("description") or "")[:4000],
                    "level": card.get("level") or "",
                    "rating": card.get("rating") or "",
                    "keywords": keywords,
                    "timing": card.get("timing") or [],
                    "thumb": thumb,
                }
                finish_add(post_id, video_path, params)
                added.append(params["deckName"])
            finally:
                shutil.rmtree(temp_dir, ignore_errors=True)
    return added, skipped


def import_card_file_dialog():
    from aqt.qt import QFileDialog
    path, _filter = QFileDialog.getOpenFileName(mw, "Choose an AnkiTok card file", "", "AnkiTok card file (*.ankitokcard *.zip)")
    if not path:
        return
    try:
        added, skipped = import_card_file(path)
    except Exception as error:
        showWarning("Could not add the cards: %s" % error)
        return
    try:
        mw.reset()
    except Exception:
        pass
    text = "Added %d card(s) to the deck \"%s\"." % (len(added), added[0]) if added else "Nothing new was added."
    if skipped:
        text += "\n%d card(s) were already in Anki and were skipped." % len(skipped)
    showInfo(text)



# ---------------------------------------------------------------
# Updates over the internet
# AnkiTok looks for a small file (latest.json) on the update page. If a newer
# version is listed, it offers to download it, checks the file's fingerprint
# (SHA-256) and installs it. Your cards, login and settings are not touched.
# ---------------------------------------------------------------

ADDON_VERSION = "1.114.5"
UPDATE_BASE = "https://oltqhflvczilymtxsuhe.supabase.co/storage/v1/object/public/updates/"
UPDATE_CHECK_EVERY = 24 * 60 * 60   # automatic check at most once a day


def version_tuple(text):
    return tuple(int(x) for x in re.findall(r"\d+", str(text)))[:4]


def fetch_update_info(base=None):
    """Read latest.json from the update page. Returns a checked dict, or raises."""
    base = base or UPDATE_BASE
    request = urllib.request.Request(base + "latest.json?t=%d" % int(time.time()), headers={"User-Agent": "AnkiTok-updater"})
    with urllib.request.urlopen(request, timeout=15) as response:
        info = json.loads(response.read(200000).decode("utf-8"))
    version = str(info.get("version", ""))
    name = str(info.get("file", ""))
    sha = str(info.get("sha256", "")).lower()
    if not version_tuple(version):
        raise ValueError("The update information has no version number")
    if not re.fullmatch(r"[A-Za-z0-9._-]+\.ankiaddon", name):
        raise ValueError("The update information has an unexpected file name")
    if not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise ValueError("The update information has no fingerprint")
    return {"version": version, "file": name, "sha256": sha, "notes": str(info.get("notes", ""))[:1500], "base": base,
            "restart": info.get("restart", True) is not False}


def update_is_newer(info):
    return version_tuple(info["version"]) > version_tuple(ADDON_VERSION)


def download_update(info, dest_folder=None):
    """Download the new .ankiaddon and check its fingerprint. Returns the file path."""
    folder = dest_folder or tempfile.mkdtemp(prefix="ankitok_update_")
    path = os.path.join(folder, info["file"])
    digest = hashlib.sha256()
    request = urllib.request.Request(info["base"] + info["file"], headers={"User-Agent": "AnkiTok-updater"})
    with urllib.request.urlopen(request, timeout=60) as response, open(path, "wb") as out:
        total = 0
        while True:
            chunk = response.read(65536)
            if not chunk:
                break
            total += len(chunk)
            if total > 60 * 1024 * 1024:
                raise ValueError("The update file is far bigger than expected")
            digest.update(chunk)
            out.write(chunk)
    if digest.hexdigest() != info["sha256"]:
        os.remove(path)
        raise ValueError("The downloaded file did not match its fingerprint, so it was not installed")
    return path


def install_update_file(path):
    """Hand the checked file to Anki's own add-on installer."""
    result = mw.addonManager.install(path)
    if result.__class__.__name__ == "InstallOk":
        return True, ""
    return False, str(getattr(result, "errmsg", "") or result)


def _remember_update_check():
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        config["last_update_check"] = int(time.time())
        mw.addonManager.writeConfig(__name__, config)
    except Exception:
        pass


def check_for_updates(silent=False):
    """Menu item (and the automatic check). With silent, nothing is shown unless there is an update."""
    def work():
        return fetch_update_info()

    def done(future):
        try:
            info = future.result()
        except Exception as error:
            if not silent:
                showWarning("AnkiTok could not look for updates (are you online?)\n\n%s" % error)
            return
        _remember_update_check()
        if not update_is_newer(info):
            if not silent:
                showInfo("AnkiTok is up to date (version %s)." % ADDON_VERSION)
            return
        text = "A new version of AnkiTok is available: %s (you have %s)." % (info["version"], ADDON_VERSION)
        if info["notes"]:
            text += "\n\nWhat's new:\n" + info["notes"]
        text += "\n\nUpdate now? Your cards, login and settings are kept."
        if askUser(text, parent=mw):
            apply_update(info)

    mw.taskman.run_in_background(work, done)


def refresh_ankitok_window():
    """Reload the open AnkiTok window so it shows the page that was just installed. True if there was one."""
    view = globals().get("_ankitok_view")
    if view is None or globals().get("_ankitok_window") is None:
        return False
    try:
        view.reload()
        return True
    except Exception:
        return False


def apply_update(info):
    def work():
        return download_update(info)

    def done(future):
        try:
            path = future.result()
        except Exception as error:
            showWarning("The update could not be downloaded.\n\n%s" % error)
            return
        ok, message = install_update_file(path)
        if ok:
            if not info.get("restart", True) and refresh_ankitok_window():
                showInfo("AnkiTok %s is installed and already running: the open AnkiTok window was refreshed, so there is no need to restart Anki." % info["version"])
            else:
                showInfo("AnkiTok %s is installed.\n\nClose Anki completely and open it again to start using it." % info["version"])
        else:
            showWarning("The update could not be installed.\n\n%s" % message)

    mw.taskman.with_progress(work, done, label="Downloading the AnkiTok update...", parent=mw)


def auto_check_for_updates():
    try:
        config = mw.addonManager.getConfig(__name__) or {}
        if config.get("auto_update_check") is False:
            return
        if time.time() - float(config.get("last_update_check", 0)) < UPDATE_CHECK_EVERY:
            return
    except Exception:
        return
    check_for_updates(silent=True)


browser_action = QAction("AnkiTok (open in browser)", mw)
qconnect(browser_action.triggered, open_in_browser)
mw.form.menuTools.addAction(browser_action)

ffmpeg_action = QAction("AnkiTok: set up ffmpeg", mw)
qconnect(ffmpeg_action.triggered, setup_ffmpeg)
choose_ffmpeg_action = QAction("AnkiTok: choose ffmpeg file...", mw)
qconnect(choose_ffmpeg_action.triggered, choose_ffmpeg_file)

import_action = QAction("AnkiTok: add cards from a card file", mw)
qconnect(import_action.triggered, import_card_file_dialog)

update_action = QAction("AnkiTok: check for updates", mw)
qconnect(update_action.triggered, lambda: check_for_updates(silent=False))
mw.form.menuTools.addAction(update_action)

def refresh_cards_now():
    """Tools > AnkiTok: refresh card layout: puts the newest card layout on every AnkiTok card again."""
    try:
        model = mw.col.models.by_name(NOTETYPE_NAME)
        if not model:
            showInfo("There are no AnkiTok cards in this collection yet.")
            return
        ensure_card_design(model, force=True)
        try:
            mw.reset()
        except Exception:
            pass
        showInfo("AnkiTok cards now use the newest layout (version %s). Open a card to see it." % ADDON_VERSION)
    except Exception as error:
        showWarning("Could not refresh the cards: %s" % error)


refresh_action = QAction("AnkiTok: refresh card layout", mw)
qconnect(refresh_action.triggered, refresh_cards_now)
mw.form.menuTools.addAction(refresh_action)

check_action = QAction("Check setup", mw)
qconnect(check_action.triggered, check_setup)
mw.form.menuTools.addAction(check_action)



# ---------------------------------------------------------------
# AnkiTok link in Anki's own top bar, and a menu in the Browse window
# Each one is optional: if this Anki version lacks a hook, the others still work.
# ---------------------------------------------------------------

def _install_anki_buttons():
    try:
        from aqt import gui_hooks
    except Exception:
        return

    # 1. The top bar (Decks / Add / Browse / Stats / Sync), on every main screen
    def add_toolbar_link(links, toolbar):
        try:
            links.append(toolbar.create_link("ankitok", "AnkiTok", open_ankitok, tip="Open AnkiTok", id="ankitok"))
        except Exception:
            pass
    try:
        gui_hooks.top_toolbar_did_init_links.append(add_toolbar_link)
    except Exception:
        pass

    # 2. The Browse window gets an "AnkiTok" menu
    def add_browser_menu(browser):
        try:
            menu = browser.form.menubar.addMenu("AnkiTok")
            item = QAction("Open AnkiTok", browser)
            qconnect(item.triggered, open_ankitok)
            menu.addAction(item)
        except Exception:
            pass
    try:
        gui_hooks.browser_menus_did_init.append(add_browser_menu)
    except Exception:
        pass


def refresh_card_design():
    """Give an AnkiTok note type made by an older version the newest card layout."""
    try:
        if mw.col:
            model = mw.col.models.by_name(NOTETYPE_NAME)
            if model:
                ensure_card_design(model)
    except Exception:
        pass


_install_anki_buttons()
try:
    from aqt import gui_hooks as _gh
    _gh.profile_did_open.append(lambda *a: mw.progress.single_shot(2500, refresh_card_design, False))
except Exception:
    pass
try:
    mw.progress.single_shot(5000, refresh_card_design, False)
except Exception:
    pass
try:
    mw.progress.single_shot(8000, auto_check_for_updates, False)
except Exception:
    pass
