from concurrent.futures import ThreadPoolExecutor, TimeoutError as FuturesTimeoutError
import base64
from collections import deque
import gc
import gzip
import hashlib
import html
import json
import os
import re
import shutil
import ssl
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import yt_dlp

IS_RAILWAY = bool(os.getenv("RAILWAY_ENVIRONMENT") or os.getenv("RAILWAY_PROJECT_ID") or os.getenv("RAILWAY_SERVICE_ID"))
DOWNLOAD_DIR = (
    os.getenv("DOWNLOAD_DIR", "").strip()
    or ("/tmp/yyrz_downloads" if IS_RAILWAY else "downloads")
)
os.makedirs(DOWNLOAD_DIR, exist_ok=True)
print(f"[AudioEngine] Loaded v2.15_clean_meta (dir={DOWNLOAD_DIR}, railway={IS_RAILWAY})", flush=True)

DEFAULT_AUDIO_BITRATE = os.getenv("AUDIO_BITRATE", "320k").strip() or "320k"
# پیش‌فرض خاموش تا همه آهنگ‌ها دقیقاً مثل سورس اصلی با 48kHz / 320k و بدون هدر VBR/ID3v2 تمیز شوند
FAST_MP3_PASSTHROUGH = os.getenv("FAST_MP3_PASSTHROUGH", "0").strip().lower() in ("1", "true", "yes")
PARSSOURCE_ONLY = os.getenv("PARSSOURCE_ONLY", "0").strip().lower() in ("1", "true", "yes")
FFMPEG_THREADS = str(max(0, min(8, int(os.getenv("FFMPEG_THREADS", "4") or 4))))
RADIO_FFMPEG_THREADS = str(max(1, min(4, int(os.getenv("RADIO_FFMPEG_THREADS", "2") or 2))))
MAX_CACHED_DOWNLOADS = max(2, int(os.getenv("MAX_CACHED_DOWNLOADS", "6" if IS_RAILWAY else "8") or 6))
_DEFAULT_COOKIES_PATH = "/tmp/yyrz_cookies.txt" if IS_RAILWAY else "cookies.txt"
COOKIES_FILE = os.getenv("COOKIES_FILE", _DEFAULT_COOKIES_PATH).strip() or _DEFAULT_COOKIES_PATH

UA_DESKTOP = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/133.0.0.0 Safari/537.36"
)
UA_MOBILE = (
    "Mozilla/5.0 (Linux; Android 14; Pixel 8) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/133.0.0.0 Mobile Safari/537.36"
)

_RE_YT_ID = re.compile(r"(?:v=|youtu\.be/|shorts/|embed/)([A-Za-z0-9_-]{11})")
_RE_YT_INITIAL_DATA = re.compile(r"var ytInitialData = (\{.*?\});</script>", re.S)
_RE_YT_VID_FALLBACK = re.compile(r'"videoId":"([A-Za-z0-9_-]{11})"')
_RE_HTML_TAGS = re.compile(r"<[^>]+>")
_RE_MULTI_SPACE = re.compile(r"\s+")
_RE_DIRECT_AUDIO_EXT = re.compile(r"\.(?:mp3|m4a|ogg|opus|wav|flac|aac)(?:\?|$)", re.I)

_CACHE_LOCK = threading.Lock()
_STATE_LOCK = threading.Lock()
_HARD_TIMEOUT_POOL = ThreadPoolExecutor(max_workers=max(2, min(8, int(os.getenv("DOWNLOAD_WORKERS", "4") or 4))), thread_name_prefix="audio_dl")

_YT_SEARCH_CACHE = {}
_GOOGLE_SEARCH_CACHE = {}
_YT_TITLE_CACHE = {}
_RADIO_SEARCH_CACHE = {}
_RADIO_DEAD_URL_COOLDOWN = {}
_PARSSOURCE_SEARCH_CACHE = {}
_YTDLP_STRATEGY_COOLDOWN = {}
_YT_LAYER_COOLDOWN = {}
_LAST_WORKING_YTDLP_STRATEGY = None
_LAST_WORKING_YT_LAYER = None
_POT_CHECK_CACHE = {"url": "", "ok": False, "exp": 0.0}

_CACHE_MAX_SIZE = 128
_CACHE_TTL_SEC = 600


# ==================== ابزارهای پایه و FFmpeg ====================
def _stable_id(value, length=12):
    """تولید شناسه پایدار SHA-1 که بین ریستارت‌های پایتون تغییر نمی‌کند."""
    raw = str(value or "").encode("utf-8", errors="ignore")
    return hashlib.sha1(raw).hexdigest()[:length]


def _cache_get(cache_dict, key):
    now = time.time()
    with _CACHE_LOCK:
        entry = cache_dict.get(key)
        if entry and entry[0] > now:
            return entry[1]
        if entry:
            cache_dict.pop(key, None)
    return None


def _cache_set(cache_dict, key, value, ttl=_CACHE_TTL_SEC):
    now = time.time()
    with _CACHE_LOCK:
        if len(cache_dict) >= _CACHE_MAX_SIZE:
            expired = [k for k, v in cache_dict.items() if v[0] <= now]
            for k in expired:
                cache_dict.pop(k, None)
            if len(cache_dict) >= _CACHE_MAX_SIZE:
                oldest = sorted(cache_dict.items(), key=lambda kv: kv[1][0])[: max(1, _CACHE_MAX_SIZE // 4)]
                for k, _ in oldest:
                    cache_dict.pop(k, None)
        cache_dict[key] = (now + ttl, value)


def get_audio_duration(file_path):
    """استخراج دقیق مدت‌زمان فایل صوتی با ffprobe."""
    if not file_path or not os.path.exists(file_path):
        return 0
    try:
        cmd = [
            "ffprobe", "-v", "error",
            "-show_entries", "format=duration",
            "-of", "default=noprint_wrappers=1:nokey=1",
            str(file_path),
        ]
        out = subprocess.check_output(cmd, stderr=subprocess.DEVNULL, timeout=8)
        val = out.decode("utf-8", errors="ignore").strip()
        return max(0, int(round(float(val)))) if val else 0
    except Exception:
        return 0


def cleanup_downloads(folder=None, max_files=None, max_age_seconds=3600, keep_paths=None):
    """پاک‌سازی سریع فایل‌های قدیمی پوشه downloads با os.scandir (بدون حذف فایل‌های فعال)."""
    folder = folder or DOWNLOAD_DIR
    if not os.path.isdir(folder):
        return 0
    if max_files is None:
        max_files = MAX_CACHED_DOWNLOADS
    keep = {os.path.abspath(p) for p in (keep_paths or []) if p}
    now = time.time()
    files, removed = [], 0
    try:
        with os.scandir(folder) as it:
            for entry in it:
                if not entry.is_file():
                    continue
                abs_path = os.path.abspath(entry.path)
                if abs_path in keep or entry.name.endswith((".part", ".tmp")):
                    continue
                try:
                    mtime = entry.stat().st_mtime
                except OSError:
                    continue
                if max_age_seconds and (now - mtime) > max_age_seconds:
                    try:
                        os.remove(abs_path)
                        removed += 1
                    except OSError:
                        pass
                else:
                    files.append((mtime, abs_path))
    except OSError:
        return removed

    if max_files is not None and len(files) > max_files:
        files.sort(key=lambda x: x[0])
        for _, path in files[: len(files) - max_files]:
            try:
                os.remove(path)
                removed += 1
            except OSError:
                pass
    if removed:
        gc.collect()
    return removed


def _safe_remove(path, keep_path=None):
    if not path or not os.path.exists(path):
        return
    if keep_path and os.path.abspath(path) == os.path.abspath(keep_path):
        return
    try:
        os.remove(path)
    except OSError:
        pass


def _read_http_text(resp):
    """خواندن پاسخ HTTP با پشتیبانی از فشرده‌سازی gzip."""
    raw = resp.read()
    enc = (resp.headers.get("Content-Encoding") or "").lower()
    if "gzip" in enc or raw[:2] == b"\x1f\x8b":
        try:
            raw = gzip.decompress(raw)
        except Exception:
            pass
    return raw.decode("utf-8", errors="ignore")


def _mask_secret_url(url):
    return re.sub(r"((?:api_key|apikey|key)=)[^&\s]+", r"\1***", str(url), flags=re.I)


def _sanitize_http_url(url):
    """کدگذاری امن فاصله‌ها و کاراکترهای فارسی و یکسان‌سازی پروتکل (Https -> https)."""
    raw = str(url or "").strip()
    if not raw:
        return ""
    raw = re.sub(r"^https?://", lambda m: m.group(0).lower(), raw, flags=re.I)
    # اگر لینک از قبل تماماً ASCII و بدون فاصله/کاراکتر کنترلی است، دست‌نخورده برمی‌گردانیم
    try:
        raw.encode("ascii")
        if not any(ch in raw for ch in (" ", "\t", "\r", "\n", "<", ">", '"', "{", "}", "|", "^", "`")):
            return raw
    except UnicodeEncodeError:
        pass
    try:
        parsed = urllib.parse.urlsplit(raw)
        path = urllib.parse.quote(parsed.path, safe="/%:@!$&'()*+,;=-._~")
        query = urllib.parse.quote(parsed.query, safe="=%&/:@!$'()*+,;?-._~")
        frag = urllib.parse.quote(parsed.fragment, safe="%-._~")
        netloc = parsed.netloc
        try:
            netloc.encode("ascii")
        except UnicodeEncodeError:
            netloc = netloc.encode("idna").decode("ascii")
        return urllib.parse.urlunsplit((parsed.scheme, netloc, path, query, frag))
    except Exception:
        return raw.replace(" ", "%20")


def _get_parssource_proxy():
    return (os.getenv("PARSSOURCE_PROXY") or os.getenv("IRAN_PROXY") or "").strip()


def _open_url_smart(req, timeout=10, ctx=None, proxy_url=""):
    if proxy_url and proxy_url.startswith(("http://", "https://")):
        handlers = [urllib.request.ProxyHandler({"http": proxy_url, "https": proxy_url})]
        if ctx is not None:
            handlers.append(urllib.request.HTTPSHandler(context=ctx))
        return urllib.request.build_opener(*handlers).open(req, timeout=timeout)
    return urllib.request.urlopen(req, timeout=timeout, context=ctx)


def _http_get_json(url, headers=None, timeout=10, retries=1, proxy_url=""):
    req_headers = {
        "User-Agent": UA_DESKTOP,
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "fa-IR,fa;q=0.9,en;q=0.8",
        "Accept-Encoding": "gzip",
        "Connection": "close",
    }
    if headers:
        req_headers.update(headers)
    clean_url = _sanitize_http_url(url)
    safe_url = _mask_secret_url(clean_url)
    last_err = None
    ssl_unverified = False
    max_tries = max(1, int(retries))

    for attempt in range(1, max_tries + 2):
        ctx = ssl._create_unverified_context() if ssl_unverified else None
        try:
            req = urllib.request.Request(clean_url, headers=req_headers)
            with _open_url_smart(req, timeout=timeout, ctx=ctx, proxy_url=proxy_url) as resp:
                raw = _read_http_text(resp)
                if not raw.strip():
                    raise RuntimeError(f"پاسخ خالی از {safe_url}")
                return json.loads(raw)
        except urllib.error.HTTPError as e:
            body = ""
            try:
                body = e.read().decode("utf-8", errors="ignore")[:180]
            except Exception:
                pass
            raise RuntimeError(f"HTTP {e.code}: {body or e.reason}")
        except (urllib.error.URLError, ssl.SSLError, TimeoutError, ConnectionError, OSError) as e:
            last_err = e
            err_low = str(e).lower()
            if (not ssl_unverified) and any(k in err_low for k in ("certificate_verify_failed", "ssl", "cert")):
                ssl_unverified = True
                continue
            if attempt < max_tries:
                time.sleep(0.6)
            else:
                break
    raise last_err or RuntimeError(f"خطا در اتصال به {safe_url}")


def _looks_like_html(chunk_bytes):
    head = (chunk_bytes or b"").lstrip()[:64].lower()
    return head.startswith((b"<!doctype html", b"<html", b"<head", b"<body", b"<?xml"))


def _download_binary(url, dest_path, headers=None, timeout=15, retries=1, max_total_seconds=35, max_bytes=120 * 1024 * 1024, proxy_url=""):
    """دانلود اتمیک فایل باینری با کدگذاری امن لینک فارسی/فاصله، پشتیبانی SSL سایت‌های ایرانی و رد HTML."""
    req_headers = {
        "User-Agent": UA_DESKTOP,
        "Accept": "audio/mpeg, audio/*;q=0.9, */*;q=0.8",
        "Accept-Language": "fa-IR,fa;q=0.9,en;q=0.8",
        "Connection": "close",
    }
    if headers:
        for hk, hv in headers.items():
            if hv:
                req_headers[hk] = _sanitize_http_url(hv) if hk.lower() == "referer" else hv
    clean_url = _sanitize_http_url(url)
    parent = os.path.dirname(os.path.abspath(dest_path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    part_path = f"{dest_path}.{os.getpid()}.{threading.get_ident() % 100000}.part"
    last_err = None
    ssl_unverified = False

    for attempt in range(1, max(1, retries) + 2):
        req = urllib.request.Request(clean_url, headers=req_headers)
        started = time.monotonic()
        total_written = 0
        ctx = ssl._create_unverified_context() if ssl_unverified else None
        try:
            with _open_url_smart(req, timeout=timeout, ctx=ctx, proxy_url=proxy_url) as resp:
                ctype = (resp.headers.get("Content-Type") or "").lower()
                if "text/html" in ctype or "application/xhtml" in ctype:
                    raise RuntimeError("آدرس خروجی صفحه HTML برگرداند نه فایل صوتی.")
                with open(part_path, "wb") as out_f:
                    first_chunk = True
                    while True:
                        if max_total_seconds and (time.monotonic() - started) > max_total_seconds:
                            raise TimeoutError(f"مهلت دانلود ({max_total_seconds}s) تمام شد.")
                        chunk = resp.read(65536)
                        if not chunk:
                            break
                        if first_chunk:
                            first_chunk = False
                            if _looks_like_html(chunk):
                                raise RuntimeError("محتوای دانلودشده فایل صوتی معتبر نیست (HTML).")
                        total_written += len(chunk)
                        if max_bytes and total_written > max_bytes:
                            raise RuntimeError("حجم فایل صوتی بیش از حد مجاز است.")
                        out_f.write(chunk)
            if os.path.exists(part_path) and os.path.getsize(part_path) > 1024:
                os.replace(part_path, dest_path)
                return True
            _safe_remove(part_path)
        except (urllib.error.URLError, ssl.SSLError, TimeoutError, ConnectionError, OSError, RuntimeError) as e:
            _safe_remove(part_path)
            last_err = e
            err_low = str(e).lower()
            if (not ssl_unverified) and any(k in err_low for k in ("certificate_verify_failed", "ssl", "cert")):
                ssl_unverified = True
                continue
            if attempt < max(1, retries):
                time.sleep(0.6)
            else:
                break
    if last_err:
        raise last_err
    return False


def _extract_media_url(obj):
    if isinstance(obj, str) and obj.startswith(("http://", "https://")):
        return obj
    if isinstance(obj, dict):
        for k in ("download_url", "audio_url", "mp3_url", "stream_url", "url", "link", "file", "download"):
            val = obj.get(k)
            if isinstance(val, str) and val.startswith(("http://", "https://")):
                return val
        for k in ("data", "result", "track", "audio", "item"):
            val = obj.get(k)
            if isinstance(val, (dict, list)):
                found = _extract_media_url(val)
                if found:
                    return found
    if isinstance(obj, list):
        for item in obj:
            found = _extract_media_url(item)
            if found:
                return found
    return None


def _run_with_hard_timeout(fn, timeout_sec=None):
    """اجرای تابع با سقف زمانی واقعی در ThreadPool مشترک."""
    if not timeout_sec or timeout_sec <= 0:
        return fn()
    fut = _HARD_TIMEOUT_POOL.submit(fn)
    try:
        return fut.result(timeout=float(timeout_sec))
    except FuturesTimeoutError as exc:
        fut.cancel()
        raise TimeoutError(f"مهلت اجرا ({timeout_sec}s) تمام شد.") from exc


_COOKIES_ENV_HASH = ""


def _ensure_cookies_file():
    """تأمین فایل کوکی یوتیوب از COOKIES_TXT_B64، COOKIES_TXT یا مسیر /data/cookies.txt."""
    global _COOKIES_ENV_HASH, COOKIES_FILE
    b64_cookies = (os.getenv("COOKIES_TXT_B64") or os.getenv("YOUTUBE_COOKIES_B64") or "").strip()
    env_cookies = ""
    if b64_cookies:
        try:
            env_cookies = base64.b64decode(b64_cookies).decode("utf-8", errors="ignore").strip()
        except Exception as e:
            print(f"[Cookies] Base64 decode failed: {e}", flush=True)
    if not env_cookies:
        env_cookies = (
            os.getenv("COOKIES_TXT")
            or os.getenv("YOUTUBE_COOKIES")
            or os.getenv("COOKIES")
            or ""
        ).strip()
        if "\\n" in env_cookies and "\n" not in env_cookies:
            env_cookies = env_cookies.replace("\\n", "\n")

    if env_cookies:
        h = _stable_id(env_cookies, 16)
        with _STATE_LOCK:
            if _COOKIES_ENV_HASH != h or not (os.path.exists(COOKIES_FILE) and os.path.getsize(COOKIES_FILE) > 0):
                parent = os.path.dirname(os.path.abspath(COOKIES_FILE))
                if parent:
                    os.makedirs(parent, exist_ok=True)
                with open(COOKIES_FILE, "w", encoding="utf-8") as f:
                    f.write(env_cookies + "\n")
                _COOKIES_ENV_HASH = h
        return

    # fallback به فایل کوکی موجود در /data یا پوشه پروژه
    if not (os.path.exists(COOKIES_FILE) and os.path.getsize(COOKIES_FILE) > 0):
        for cand in ("/data/cookies.txt", "cookies.txt"):
            if os.path.exists(cand) and os.path.getsize(cand) > 0:
                COOKIES_FILE = cand
                break


def _get_configured_proxy():
    """دریافت پروکسی خارجی و نادیده‌گرفتن پروکسی لوکال خراب wireproxy."""
    proxy = (os.getenv("YT_PROXY") or os.getenv("WARP_PROXY") or "").strip()
    if not proxy:
        return ""
    allow_local = os.getenv("ALLOW_LOCAL_WARP", "").strip().lower() in ("1", "true", "yes")
    if not allow_local and any(h in proxy for h in ("127.0.0.1:40000", "127.0.0.1:40001", "localhost:40000", "localhost:40001")):
        return ""
    return proxy


def _get_healthy_pot_url():
    pot_url = os.getenv("POT_SERVER_URL", "").strip()
    if not pot_url:
        return ""
    now = time.time()
    with _STATE_LOCK:
        if _POT_CHECK_CACHE["url"] == pot_url and _POT_CHECK_CACHE["exp"] > now:
            return pot_url if _POT_CHECK_CACHE["ok"] else ""
    ok = False
    try:
        with urllib.request.urlopen(urllib.request.Request(pot_url, headers={"User-Agent": UA_DESKTOP}), timeout=2):
            ok = True
    except urllib.error.HTTPError:
        ok = True
    except Exception:
        ok = False
    with _STATE_LOCK:
        _POT_CHECK_CACHE.update({"url": pot_url, "ok": ok, "exp": now + 300})
    return pot_url if ok else ""


def _extract_yt_id(url):
    m = _RE_YT_ID.search(str(url or ""))
    return m.group(1) if m else None


def _canonical_youtube_url(url):
    vid_id = _extract_yt_id(url)
    return (f"https://www.youtube.com/watch?v={vid_id}", vid_id) if vid_id else ((url or "").strip(), None)


def _clean_music_query(title):
    t = (title or "").strip()
    if not t:
        return ""
    t = re.sub(
        r"[\[\(][^\]\)]*(?:official|video|audio|lyric|lyrics|mv|hd|4k|8k|visualizer|clip|live|full|version|remaster|موزیک\s*ویدیو|آهنگ\s*جدید|کیفیت)[^\]\)]*[\]\)]",
        " ",
        t,
        flags=re.I,
    )
    if "|" in t:
        first_part = t.split("|", 1)[0].strip()
        if len(first_part) >= 4:
            t = first_part
    t = re.sub(
        r"\b(?:official\s+music\s+video|official\s+video|official\s+audio|music\s+video|lyrics|lyric\s+video|hd|4k|full\s+hd)\b",
        " ",
        t,
        flags=re.I,
    )
    return _RE_MULTI_SPACE.sub(" ", t).strip(" -–—|:") or (title or "").strip()


def _is_proxy_or_ssl_error(err_text):
    low = str(err_text or "").lower()
    return any(
        k in low
        for k in (
            "unexpected_eof_while_reading", "sslerror", "proxyerror",
            "unable to connect to proxy", "socks", "connection refused",
            "connection reset", "timed out",
        )
    )


def _run_ffmpeg_atomic(cmd_builder, dest_path, timeout=35):
    """اجرای FFmpeg با نوشتن در فایل موقت و جایگزینی اتمیک + ثبت دقیق خطای stderr."""
    parent = os.path.dirname(os.path.abspath(dest_path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    base, ext = os.path.splitext(dest_path)
    ext = ext or ".mp3"
    tmp_out = f"{base}.{os.getpid()}.{threading.get_ident() % 100000}.tmp{ext}"
    cmd = cmd_builder(tmp_out)
    try:
        proc = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, timeout=timeout)
        if proc.returncode != 0:
            err_lines = [ln.strip() for ln in (proc.stderr or "").splitlines() if ln.strip()]
            msg = err_lines[-1][:200] if err_lines else f"FFmpeg exit code {proc.returncode}"
            raise RuntimeError(f"خطای FFmpeg: {msg}")
        if not os.path.isfile(tmp_out) or os.path.getsize(tmp_out) <= 1024:
            raise RuntimeError("FFmpeg خروجی صوتی معتبر تولید نکرد.")
        os.replace(tmp_out, dest_path)
        return dest_path
    except subprocess.TimeoutExpired as exc:
        raise TimeoutError(f"تبدیل FFmpeg پس از {timeout} ثانیه متوقف شد.") from exc
    finally:
        _safe_remove(tmp_out, keep_path=dest_path)


def _is_ready_mp3(file_path):
    """بررسی سریع سلامت فایل MP3 با ffprobe (برای حذف تبدیل تکراری و کاهش چشمگیر تاخیر شروع پخش)."""
    if not file_path or not os.path.isfile(file_path) or os.path.getsize(file_path) <= 4096:
        return False
    try:
        cmd = [
            "ffprobe", "-v", "error",
            "-select_streams", "a:0",
            "-show_entries", "stream=codec_name,sample_rate,channels:format=duration",
            "-of", "json",
            str(file_path),
        ]
        out = subprocess.check_output(cmd, stderr=subprocess.DEVNULL, timeout=5)
        info = json.loads(out.decode("utf-8", errors="ignore") or "{}")
        streams = info.get("streams") or []
        dur = float((info.get("format") or {}).get("duration") or 0)
        if not streams or dur <= 1.0:
            return False
        st = streams[0]
        codec = str(st.get("codec_name") or "").lower()
        sr = int(st.get("sample_rate") or 0)
        ch = int(st.get("channels") or 0)
        return codec == "mp3" and sr in (44100, 48000) and ch in (1, 2)
    except Exception:
        return False


def convert_video_to_mp3(video_path, mp3_path=None, bitrate=None, force_reencode=False):
    """تبدیل فوق‌سریع به MP3؛ فایل‌های MP3 سالم بدون Re-encode سنگین در کسری از ثانیه آماده می‌شوند."""
    if not mp3_path:
        base, _ = os.path.splitext(video_path)
        mp3_path = f"{base}.mp3"

    if FAST_MP3_PASSTHROUGH and not force_reencode and _is_ready_mp3(video_path):
        parent = os.path.dirname(os.path.abspath(mp3_path))
        if parent:
            os.makedirs(parent, exist_ok=True)
        if os.path.abspath(video_path) != os.path.abspath(mp3_path):
            try:
                os.replace(video_path, mp3_path)
            except OSError:
                shutil.copy2(video_path, mp3_path)
        return mp3_path

    br = str(bitrate or DEFAULT_AUDIO_BITRATE)

    def _build(out_file):
        return [
            "ffmpeg", "-y", "-nostdin", "-hide_banner", "-loglevel", "error", "-threads", FFMPEG_THREADS,
            "-i", str(video_path), "-vn",
            "-af", "aresample=48000:async=1:first_pts=0,highpass=f=25,alimiter=limit=0.95:attack=5:release=50",
            "-codec:a", "libmp3lame", "-b:a", br, "-compression_level", "7",
            "-ar", "48000", "-ac", "2", "-write_xing", "0", "-id3v2_version", "0",
            str(out_file),
        ]

    return _run_ffmpeg_atomic(_build, mp3_path, timeout=40)


def build_ffmpeg_filter(volume=100, speed=1.0, bass=0, treble=0):
    vol = max(1, min(200, float(volume))) / 100.0
    spd = max(0.5, min(5.0, float(speed)))
    bass_db = (max(0, min(100, float(bass))) / 100.0) * 15.0
    treble_db = (max(0, min(100, float(treble))) / 100.0) * 15.0

    filters = ["highpass=f=25", f"volume={vol:.3f}"]
    if abs(spd - 1.0) > 1e-3:
        rem = spd
        while rem > 2.0:
            filters.append("atempo=2.0")
            rem /= 2.0
        while rem < 0.5:
            filters.append("atempo=0.5")
            rem /= 0.5
        filters.append(f"atempo={rem:.3f}")
    if bass_db > 0:
        filters.append(f"bass=g={bass_db:.1f}:f=95:w=0.6")
    if treble_db > 0:
        filters.append(f"treble=g={treble_db:.1f}:f=3200:w=0.6")
    filters.extend(["aresample=48000:async=1:first_pts=0", "alimiter=limit=0.95:attack=5:release=50"])
    return ",".join(filters)


def apply_audio_effects(input_file, output_file, volume=100, speed=1.0, bass=0, treble=0, seek_sec=0, bitrate=None):
    af = build_ffmpeg_filter(volume, speed, bass, treble)
    br = str(bitrate or DEFAULT_AUDIO_BITRATE)

    def _build(out_file):
        cmd = ["ffmpeg", "-y", "-nostdin", "-hide_banner", "-loglevel", "error", "-threads", FFMPEG_THREADS]
        if seek_sec and seek_sec > 0:
            cmd += ["-ss", str(seek_sec)]
        cmd += [
            "-i", str(input_file), "-vn", "-af", af,
            "-codec:a", "libmp3lame", "-b:a", br, "-compression_level", "7",
            "-ar", "48000", "-ac", "2", "-write_xing", "0", "-id3v2_version", "0",
            str(out_file),
        ]
        return cmd

    return _run_ffmpeg_atomic(_build, output_file, timeout=40)


def apply_8d_ffmpeg(input_file, output_file=None, bitrate=None):
    """ساخت افکت 8D استودیویی با چرخش سینوسی استریو، بازکردن فضا و ریورب ملایم."""
    if not output_file:
        base, _ = os.path.splitext(input_file)
        output_file = f"{base}_8d.mp3"
    br = str(bitrate or DEFAULT_AUDIO_BITRATE)

    def _build(out_file):
        return [
            "ffmpeg", "-y", "-nostdin", "-hide_banner", "-loglevel", "error", "-threads", FFMPEG_THREADS,
            "-i", str(input_file), "-vn",
            "-af", (
                "highpass=f=25,apulsator=mode=sine:hz=0.125:amount=0.85,"
                "extrastereo=m=1.35,aecho=0.8:0.88:35:0.22,"
                "aresample=48000:async=1:first_pts=0,alimiter=limit=0.95:attack=5:release=50"
            ),
            "-codec:a", "libmp3lame", "-b:a", br, "-compression_level", "7",
            "-ar", "48000", "-ac", "2", "-write_xing", "0", "-id3v2_version", "0",
            str(out_file),
        ]

    return _run_ffmpeg_atomic(_build, output_file, timeout=45)


# ==================== کاتالوگ سبک (Deezer / iTunes / GFw Music) ====================
GFW_MUSIC_SEARCH_BASE = os.getenv("GFW_MUSIC_SEARCH_BASE", "https://api.gfwdev.ir/music/search").strip().rstrip("/")


def _get_gfw_music_search_key():
    return (os.getenv("GFW_MUSIC_SEARCH_API_KEY") or os.getenv("GFW_API_KEY") or "").strip()


def search_deezer_music(query, max_results=5):
    results = []
    try:
        url = f"https://api.deezer.com/search?q={urllib.parse.quote(query)}&limit={int(max_results)}"
        data = _http_get_json(url, timeout=8, retries=1)
        for item in (data.get("data") or [])[:max_results]:
            title = (item.get("title") or "").strip()
            artist = ((item.get("artist") or {}).get("name") or "").strip()
            full_title = f"{artist} - {title}".strip(" -") if artist else (title or query)
            link = item.get("link") or item.get("preview") or ""
            if link:
                results.append({
                    "id": len(results) + 1, "title": full_title, "url": link,
                    "duration": int(item.get("duration") or 0), "source": "Deezer",
                })
    except Exception as e:
        print(f"[Deezer] {e}", flush=True)
    return results


def search_itunes_music(query, max_results=5):
    results = []
    try:
        url = f"https://itunes.apple.com/search?term={urllib.parse.quote(query)}&entity=song&limit={int(max_results)}"
        data = _http_get_json(url, timeout=8, retries=1)
        for item in (data.get("results") or [])[:max_results]:
            title = (item.get("trackName") or "").strip()
            artist = (item.get("artistName") or "").strip()
            full_title = f"{artist} - {title}".strip(" -") if artist else (title or query)
            link = item.get("trackViewUrl") or item.get("previewUrl") or ""
            if link:
                results.append({
                    "id": len(results) + 1, "title": full_title, "url": link,
                    "duration": int((item.get("trackTimeMillis") or 0) / 1000), "source": "iTunes",
                })
    except Exception as e:
        print(f"[iTunes] {e}", flush=True)
    return results


def search_gfw_music(query, max_results=5):
    api_key = _get_gfw_music_search_key()
    if not api_key:
        return []
    q_enc = urllib.parse.quote(query, safe="")
    k_enc = urllib.parse.quote(api_key, safe="")
    ep = f"{GFW_MUSIC_SEARCH_BASE}?q={q_enc}&apikey={k_enc}"
    data = _http_get_json(ep, headers={"Authorization": f"Bearer {api_key}", "X-API-Key": api_key}, timeout=7, retries=1)

    items = []
    if isinstance(data, list):
        items = data
    elif isinstance(data, dict):
        if isinstance(data.get("track"), dict):
            items = [data["track"]]
        else:
            for k in ("results", "data", "items", "tracks", "songs", "result"):
                v = data.get(k)
                if isinstance(v, list):
                    items = v
                    break
                if isinstance(v, dict):
                    if isinstance(v.get("track"), dict):
                        items = [v["track"]]
                        break
                    for kk in ("results", "items", "tracks", "songs"):
                        if isinstance(v.get(kk), list):
                            items = v[kk]
                            break
                    if items:
                        break

    results = []
    for item in items[:max_results]:
        if not isinstance(item, dict):
            continue
        title = (item.get("title") or item.get("name") or item.get("track") or "").strip()
        artist = item.get("artist") or item.get("singer") or ""
        if isinstance(artist, dict):
            artist = artist.get("name") or ""
        artist = str(artist).strip()
        full_title = f"{artist} - {title}".strip(" -") if artist else (title or query)
        link = (
            item.get("url") or item.get("download_url") or item.get("audio_url")
            or item.get("mp3_url") or item.get("link") or ""
        )
        if full_title and link:
            results.append({
                "id": len(results) + 1, "title": full_title, "url": link,
                "duration": int(item.get("duration") or 0), "source": "GFw Music",
            })
    return results


def download_via_gfw_music(query_or_url, out_path=None):
    target = (query_or_url or "").strip()
    if not target:
        raise RuntimeError("نام آهنگ یا لینک خالی است.")
    title, duration = target, 0
    if target.startswith(("http://", "https://")) and "api.gfwdev.ir/music/download/" in target.lower():
        dl_url = target
    else:
        results = search_gfw_music(target, max_results=1)
        if not results:
            raise RuntimeError(f"نتیجه‌ای برای «{target}» پیدا نشد.")
        first = results[0]
        dl_url = first.get("url") or ""
        title = first.get("title") or target
        duration = int(first.get("duration") or 0)

    safe_id = _stable_id(dl_url)
    raw_file = os.path.join(DOWNLOAD_DIR, f"gfw_m_{safe_id}.raw")
    dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"gfw_m_{safe_id}_ready.mp3")
    if os.path.exists(dest_mp3) and os.path.getsize(dest_mp3) > 10240:
        dur = get_audio_duration(dest_mp3)
        if dur > 0:
            return {
                "title": str(title), "file": dest_mp3, "url": dl_url,
                "duration": duration or dur, "source": "GFw Music (Cache)",
            }

    try:
        if _download_binary(dl_url, raw_file, timeout=10, retries=1, max_total_seconds=25):
            mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
            cleanup_downloads(keep_paths=[mp3_path])
            return {
                "title": str(title), "file": mp3_path, "url": dl_url,
                "duration": duration or get_audio_duration(mp3_path), "source": "GFw Music",
            }
    finally:
        _safe_remove(raw_file, keep_path=dest_mp3)
    raise RuntimeError("دانلود فایل صوتی ناموفق بود.")


# ==================== جست‌وجو و دانلود مستقیم یوتیوب ====================
def _search_youtube_html(query, max_results=5):
    """جست‌وجوی مستقیم و فوق‌سریع روی خود یوتیوب با gzip و فیلتر ویدیو."""
    headers = {
        "User-Agent": UA_DESKTOP,
        "Accept-Language": "en-US,en;q=0.9,fa;q=0.8",
        "Accept-Encoding": "gzip",
        "Cookie": "CONSENT=YES+cb.20240101-01-p0.en+FX+111; SOCS=CAI",
    }
    url = f"https://www.youtube.com/results?search_query={urllib.parse.quote(query)}&sp=EgIQAQ%3D%3D"
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=6) as resp:
        page_html = _read_http_text(resp)

    results, seen = [], set()
    m = _RE_YT_INITIAL_DATA.search(page_html)
    if m:
        try:
            data = json.loads(m.group(1))
            sections = (
                data.get("contents", {})
                .get("twoColumnSearchResultsRenderer", {})
                .get("primaryContents", {})
                .get("sectionListRenderer", {})
                .get("contents", [])
            )
            for section in sections:
                for item in section.get("itemSectionRenderer", {}).get("contents", []):
                    vr = item.get("videoRenderer")
                    if not vr:
                        continue
                    vid = vr.get("videoId")
                    if not vid or vid in seen:
                        continue
                    seen.add(vid)
                    runs = (vr.get("title") or {}).get("runs") or []
                    title = "".join(r.get("text", "") for r in runs).strip() or query
                    dur_text = ((vr.get("lengthText") or {}).get("simpleText") or "").strip()
                    duration = 0
                    for p in (int(x) for x in dur_text.split(":") if x.isdigit()):
                        duration = duration * 60 + p
                    results.append({
                        "id": len(results) + 1, "title": title,
                        "url": f"https://www.youtube.com/watch?v={vid}",
                        "duration": duration, "source": "YouTube",
                    })
                    if len(results) >= max_results:
                        return results
        except Exception as e:
            print(f"[YT HTML Parse] {e}", flush=True)

    for vid in _RE_YT_VID_FALLBACK.findall(page_html):
        if vid in seen:
            continue
        seen.add(vid)
        results.append({
            "id": len(results) + 1, "title": query,
            "url": f"https://www.youtube.com/watch?v={vid}",
            "duration": 0, "source": "YouTube",
        })
        if len(results) >= max_results:
            break
    return results


def _search_youtube_ytdlp_flat(query, max_results=5):
    opts = {
        "quiet": True, "no_warnings": True, "extract_flat": "in_playlist",
        "skip_download": True, "socket_timeout": 7, "retries": 1,
        "extractor_args": {"youtube": {"player_client": ["android_vr", "ios"]}},
    }
    with yt_dlp.YoutubeDL(opts) as ydl:
        info = ydl.extract_info(f"ytsearch{int(max_results)}:{query}", download=False)
    results = []
    for entry in (info or {}).get("entries") or []:
        if not isinstance(entry, dict):
            continue
        vid = entry.get("id") or _extract_yt_id(entry.get("url") or "")
        if not vid or len(str(vid)) != 11:
            continue
        results.append({
            "id": len(results) + 1,
            "title": (entry.get("title") or query).strip(),
            "url": f"https://www.youtube.com/watch?v={vid}",
            "duration": int(entry.get("duration") or 0),
            "source": "YouTube",
        })
        if len(results) >= max_results:
            break
    return results


def search_youtube_music(query, max_results=5):
    """جست‌وجوی مستقیم در یوتیوب با کش ۱۰ دقیقه‌ای Thread-Safe."""
    target = (query or "").strip()
    if not target:
        return []
    key = (target.lower(), int(max_results))
    cached = _cache_get(_YT_SEARCH_CACHE, key)
    if cached is not None:
        return [dict(x) for x in cached]

    for label, fn in (("HTML", _search_youtube_html), ("yt-dlp", _search_youtube_ytdlp_flat)):
        try:
            res = fn(target, max_results=max_results)
            if res:
                _cache_set(_YT_SEARCH_CACHE, key, [dict(x) for x in res], ttl=600)
                print(f"[YouTube Search OK via {label}] {len(res)} results", flush=True)
                return res
        except Exception as e:
            print(f"[YouTube Search] {label} failed: {e}", flush=True)
    return []


def google_search_music(query, max_results=5):
    """جست‌وجوی عمومی (Parssource smusic -> یوتیوب مستقیم -> GFw Music -> Deezer -> iTunes)."""
    for fn in (search_parssource_music, search_youtube_music, search_gfw_music, search_deezer_music, search_itunes_music):
        try:
            res = fn(query, max_results=max_results)
            if res:
                return res
        except Exception:
            pass
    return []


def _get_youtube_title_oembed(youtube_url):
    clean_url, vid_id = _canonical_youtube_url(youtube_url)
    cache_key = vid_id or clean_url
    cached = _cache_get(_YT_TITLE_CACHE, cache_key)
    if cached:
        return cached
    try:
        ep = "https://www.youtube.com/oembed?url=" + urllib.parse.quote(clean_url, safe="") + "&format=json"
        data = _http_get_json(ep, timeout=4, retries=1)
        title = (data.get("title") or "").strip()
        if title:
            _cache_set(_YT_TITLE_CACHE, cache_key, title, ttl=3600)
            return title
    except Exception:
        pass
    return None


def _is_drm_error(err_text):
    low = str(err_text or "").lower()
    return any(k in low for k in ("drm protected", "drm-protected", "widevine", "encrypted hls"))


def _cleanup_prefix_files(out_prefix):
    try:
        for entry in os.scandir(DOWNLOAD_DIR):
            if entry.is_file() and entry.name.startswith(out_prefix + "."):
                _safe_remove(entry.path)
    except OSError:
        pass


def _run_ytdlp_cli(
    target,
    out_prefix,
    use_cookies=False,
    clients=None,
    proxy_url="",
    timeout_sec=20,
    allow_playlist=False,
    ignore_errors=False,
    max_downloads=None,
    match_filter=None,
):
    """اجرای yt-dlp در پراسس جداگانه با Kill قطعی و پشتیبانی از ردکردن ترک‌های DRM در جست‌وجو."""
    os.makedirs(DOWNLOAD_DIR, exist_ok=True)
    out_tmpl = os.path.join(DOWNLOAD_DIR, f"{out_prefix}.%(ext)s")
    print_spec = "after_move:%(title)s|||%(duration)s" if ignore_errors else "%(title)s|||%(duration)s"
    cmd = [
        sys.executable, "-m", "yt_dlp",
        "--no-warnings", "--no-progress", "--force-ipv4", "--geo-bypass",
        "--socket-timeout", "6", "--retries", "1", "--fragment-retries", "1",
        "--concurrent-fragments", "4", "--http-chunk-size", "10M",
        "--no-simulate", "--print", print_spec,
        "-f", "bestaudio[ext=m4a]/bestaudio[ext=webm]/bestaudio/18",
        "-o", out_tmpl,
    ]
    if not allow_playlist:
        cmd.append("--no-playlist")
    if ignore_errors:
        cmd.append("--ignore-errors")
    if max_downloads:
        cmd += ["--max-downloads", str(int(max_downloads))]
    if match_filter:
        cmd += ["--match-filter", str(match_filter)]
    if clients:
        cmd += ["--extractor-args", f"youtube:player_client={','.join(clients)};skip=translated_subs"]
    pot_url = _get_healthy_pot_url()
    if pot_url:
        cmd += ["--extractor-args", f"youtubepot-bgutilhttp:base_url={pot_url}"]
    if proxy_url:
        cmd += ["--proxy", proxy_url]
    if use_cookies:
        _ensure_cookies_file()
        if os.path.exists(COOKIES_FILE) and os.path.getsize(COOKIES_FILE) > 0:
            cmd += ["--cookies", COOKIES_FILE]
    cmd.append(target)

    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout_sec)
    except subprocess.TimeoutExpired:
        _cleanup_prefix_files(out_prefix)
        raise TimeoutError(f"مهلت دانلود yt-dlp ({timeout_sec}s) تمام شد.")

    raw_file = None
    try:
        for entry in os.scandir(DOWNLOAD_DIR):
            if (
                entry.is_file()
                and entry.name.startswith(out_prefix + ".")
                and not entry.name.endswith((".part", ".ytdl", ".temp", ".json"))
                and entry.stat().st_size > 1024
            ):
                raw_file = entry.path
                break
    except OSError:
        pass

    # در حالت max-downloads=1 کد خروجی 101 طبیعی است؛ در حالت ignore-errors کد 1 پس از رد کردن موارد DRM طبیعی است
    ok_codes = {0}
    if max_downloads:
        ok_codes.add(101)
    if ignore_errors:
        ok_codes.add(1)

    if not raw_file or proc.returncode not in ok_codes:
        _cleanup_prefix_files(out_prefix)
        stderr_out = (proc.stderr or proc.stdout or "").strip()
        if _is_drm_error(stderr_out):
            raise RuntimeError("این ترک دارای قفل DRM است و قابل دریافت نیست (DRM protected).")
        lines = [ln.strip() for ln in stderr_out.splitlines() if ln.strip()]
        raise RuntimeError(lines[-1][:220] if lines else f"yt-dlp error ({proc.returncode})")

    title, duration = "", 0
    for line in (proc.stdout or "").splitlines():
        if "|||" in line:
            t_part, d_part = line.rsplit("|||", 1)
            title = t_part.strip()
            try:
                duration = int(float(d_part.strip()))
            except Exception:
                duration = 0
    return raw_file, title, duration


def download_via_ytdlp(youtube_url, out_path=None, max_seconds=18):
    """دانلود مستقیم از یوتیوب با پراسس Killشونده yt-dlp و کش دیسک پایدار."""
    global _LAST_WORKING_YTDLP_STRATEGY
    target, vid_id = _canonical_youtube_url(youtube_url)
    if not target:
        raise RuntimeError("لینک یوتیوب خالی است.")
    vid_id = vid_id or f"yt_{_stable_id(target)}"
    dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"{vid_id}.mp3")

    if os.path.exists(dest_mp3) and os.path.getsize(dest_mp3) > 10240:
        dur = get_audio_duration(dest_mp3)
        if dur > 0:
            return {
                "title": _get_youtube_title_oembed(target) or vid_id,
                "file": dest_mp3, "url": target, "duration": dur, "source": "YouTube (Cache)",
            }

    _ensure_cookies_file()
    has_cookies = os.path.exists(COOKIES_FILE) and os.path.getsize(COOKIES_FILE) > 0
    configured_proxy = _get_configured_proxy()

    all_strategies = []
    if has_cookies:
        all_strategies.append(("cookies+mweb/web", True, ["mweb", "web"]))
    all_strategies.extend([("android_vr", False, ["android_vr"]), ("ios", False, ["ios"])])

    now = time.time()
    with _STATE_LOCK:
        strategies = [s for s in all_strategies if _YTDLP_STRATEGY_COOLDOWN.get(s[0], 0) <= now] or list(all_strategies)
        last_strat = _LAST_WORKING_YTDLP_STRATEGY
    if last_strat:
        strategies.sort(key=lambda s: 0 if s[0] == last_strat else 1)

    use_proxy = bool(configured_proxy)
    last_err = None
    started = time.monotonic()

    for label, use_cookies, clients in strategies[:2]:
        elapsed = time.monotonic() - started
        if elapsed >= max_seconds:
            break
        per_timeout = max(7, min(14, int(max_seconds - elapsed)))
        for attempt_proxy in ([True, False] if use_proxy else [False]):
            proxy_url = configured_proxy if attempt_proxy else ""
            out_prefix = f"{vid_id}_cli_{int(time.time() * 1000) % 100000}"
            raw_file = None
            try:
                raw_file, title, duration = _run_ytdlp_cli(
                    target, out_prefix, use_cookies=use_cookies,
                    clients=clients, proxy_url=proxy_url, timeout_sec=per_timeout,
                )
                mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
                cleanup_downloads(keep_paths=[mp3_path])
                if title:
                    _cache_set(_YT_TITLE_CACHE, vid_id, str(title), ttl=3600)
                with _STATE_LOCK:
                    _LAST_WORKING_YTDLP_STRATEGY = label
                    _YTDLP_STRATEGY_COOLDOWN.pop(label, None)
                return {
                    "title": str(title or vid_id), "file": mp3_path, "url": target,
                    "duration": duration or get_audio_duration(mp3_path), "source": "YouTube",
                }
            except Exception as e:
                last_err = e
                if attempt_proxy and _is_proxy_or_ssl_error(e):
                    use_proxy = False
                    continue
                if any(k in str(e).lower() for k in ("sign in", "bot", "403", "forbidden", "timed out")):
                    with _STATE_LOCK:
                        _YTDLP_STRATEGY_COOLDOWN[label] = time.time() + 180
                break
            finally:
                if raw_file:
                    _safe_remove(raw_file, keep_path=dest_mp3)
    raise last_err or RuntimeError("دانلود مستقیم از یوتیوب ناموفق بود.")


def download_via_pytubefix(query_or_url, out_path=None):
    from pytubefix import YouTube
    target, vid_id = _canonical_youtube_url(query_or_url)
    if not target.startswith(("http://", "https://")):
        raise RuntimeError("لینک یوتیوب معتبر نیست.")
    last_err = None
    for client_name in ("ANDROID_VR", "IOS"):
        raw_file = None
        dest_mp3 = None
        try:
            yt = YouTube(target, client=client_name)
            stream = yt.streams.filter(only_audio=True).order_by("abr").desc().first()
            if not stream:
                continue
            vid = getattr(yt, "video_id", None) or vid_id or f"ptf_{_stable_id(target)}"
            raw_file = os.path.join(DOWNLOAD_DIR, f"ptf_{vid}.m4a")
            dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"{vid}.mp3")
            stream_url = getattr(stream, "url", "") or ""
            if stream_url:
                _download_binary(stream_url, raw_file, timeout=8, retries=1, max_total_seconds=20)
            else:
                raw_file = stream.download(output_path=DOWNLOAD_DIR, filename_prefix="ptf_")
            mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
            cleanup_downloads(keep_paths=[mp3_path])
            if getattr(yt, "title", None):
                _cache_set(_YT_TITLE_CACHE, vid, str(yt.title), ttl=3600)
            return {
                "title": yt.title or vid, "file": mp3_path, "url": target,
                "duration": int(yt.length or 0) or get_audio_duration(mp3_path), "source": "YouTube",
            }
        except Exception as e:
            last_err = e
        finally:
            if raw_file:
                _safe_remove(raw_file, keep_path=dest_mp3)
    raise last_err or RuntimeError("دانلود با pytubefix ناموفق بود.")


def download_parssource_item(item, out_path=None, timeout_sec=20):
    """دانلود مستقیم یک نتیجه Parssource با تلاش خودکار روی همه کیفیت‌ها (320 -> 128 -> استخراج از صفحه)."""
    if not isinstance(item, dict):
        raise RuntimeError("آیتم Parssource معتبر نیست.")
    title = (item.get("title") or "Music").strip()
    duration = int(item.get("duration") or 0)
    page_url = (item.get("page_url") or "").strip()
    site_name = (item.get("site") or "").strip()
    src_label = f"Parssource • {site_name}" if site_name else "Parssource smusic"
    ps_proxy = _get_parssource_proxy()
    started = time.monotonic()

    def _rem():
        return max(0.0, float(timeout_sec) - (time.monotonic() - started))

    urls_to_try = []
    for u in ([item.get("url")] + list(item.get("alt_urls") or [])):
        u = str(u or "").strip()
        if u.startswith(("http://", "https://")) and u not in urls_to_try:
            urls_to_try.append(u)

    if not urls_to_try and page_url.startswith(("http://", "https://")):
        try:
            extracted = _extract_mp3_from_webpage(page_url, timeout=7)
            if extracted:
                urls_to_try.append(extracted)
        except Exception:
            pass

    last_err = None
    for dl_url in urls_to_try:
        rem = _rem()
        if rem < 3.0:
            break
        safe_id = _stable_id(dl_url)
        raw_file = os.path.join(DOWNLOAD_DIR, f"ps_{safe_id}.raw")
        dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"ps_{safe_id}_ready.mp3")
        if os.path.exists(dest_mp3) and os.path.getsize(dest_mp3) > 10240:
            dur = get_audio_duration(dest_mp3)
            if dur > 0:
                return {
                    "title": str(title), "file": dest_mp3, "url": dl_url,
                    "duration": duration or dur, "source": f"{src_label} (Cache)",
                    "cover": item.get("cover") or "", "site": site_name,
                }
        headers = {"Referer": page_url} if page_url else None
        try:
            if _download_binary(
                dl_url, raw_file, headers=headers,
                timeout=min(8, max(5, int(rem))),
                retries=1, max_total_seconds=max(8, int(rem)),
                proxy_url=ps_proxy,
            ):
                mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
                cleanup_downloads(keep_paths=[mp3_path])
                return {
                    "title": str(title), "file": mp3_path, "url": dl_url,
                    "duration": duration or get_audio_duration(mp3_path),
                    "source": src_label,
                    "cover": item.get("cover") or "", "site": site_name,
                }
        except Exception as e:
            print(f"[Parssource DL] Failed ({_mask_secret_url(dl_url)}): {e}", flush=True)
            last_err = e
        finally:
            _safe_remove(raw_file, keep_path=dest_mp3)

    # اگر هیچ‌کدام از لینک‌های مستقیم جواب نداد، استخراج از لینک صفحه امتحان می‌شود
    if page_url.startswith(("http://", "https://")) and _rem() >= 5.0:
        try:
            extracted = _extract_mp3_from_webpage(page_url, timeout=7)
            if extracted and extracted not in urls_to_try:
                safe_id = _stable_id(extracted)
                raw_file = os.path.join(DOWNLOAD_DIR, f"ps_{safe_id}.raw")
                dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"ps_{safe_id}_ready.mp3")
                try:
                    if _download_binary(
                        extracted, raw_file, headers={"Referer": page_url},
                        timeout=8, retries=1, max_total_seconds=max(8, int(_rem())),
                        proxy_url=ps_proxy,
                    ):
                        mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
                        cleanup_downloads(keep_paths=[mp3_path])
                        return {
                            "title": str(title), "file": mp3_path, "url": extracted,
                            "duration": duration or get_audio_duration(mp3_path),
                            "source": src_label,
                            "cover": item.get("cover") or "", "site": site_name,
                        }
                finally:
                    _safe_remove(raw_file, keep_path=dest_mp3)
        except Exception as e:
            last_err = e

    raise last_err or RuntimeError("دانلود فایل صوتی از Parssource ناموفق بود.")


def download_via_parssource(query, out_path=None, timeout_sec=26):
    """دانلود مستقیم از Parssource smusic با جست‌وجوی ۸ نتیجه و سوییچ خودکار بین سایت‌های مختلف منبع."""
    clean_q = (query or "").strip()
    if not clean_q or not _parssource_ok():
        raise RuntimeError("سرویس Parssource در دسترس نیست.")
    started = time.monotonic()
    items = search_parssource_music(clean_q, limit=8, page=1)
    if not items:
        raise RuntimeError(f"نتیجه‌ای برای «{clean_q}» در وب‌سرویس Parssource پیدا نشد.")
    last_err = None
    failed_hosts = set()
    for item in items:
        rem = float(timeout_sec) - (time.monotonic() - started)
        if rem < 5.0:
            break
        primary_host = urllib.parse.urlparse(item.get("url") or "").netloc.lower()
        # اگر یک هاست خاص روی آی‌پی سرور خطا داد، ابتدا سراغ سایت‌های منبع دیگر می‌رویم
        if primary_host and primary_host in failed_hosts and len(items) > 1:
            continue
        try:
            return download_parssource_item(item, out_path=out_path, timeout_sec=min(14, max(7, int(rem))))
        except Exception as e:
            last_err = e
            if primary_host:
                failed_hosts.add(primary_host)
    raise last_err or RuntimeError("دانلود از سایت‌های منبع Parssource ناموفق بود.")


def download_via_soundcloud_ytdlp(query_or_url, out_path=None, timeout_sec=22):
    """دانلود سریع از SoundCloud با رد خودکار نتایج DRM و پیش‌نمایش‌های ۳۰ ثانیه‌ای."""
    raw_target = (query_or_url or "").strip()
    if not raw_target:
        raise RuntimeError("نام آهنگ خالی است.")
    is_url = raw_target.lower().startswith(("http://", "https://"))
    clean_q = raw_target if is_url else _clean_music_query(raw_target)
    if not clean_q:
        raise RuntimeError("نام آهنگ خالی است.")

    safe_id = _stable_id(clean_q.lower())
    dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"sc_{safe_id}_ready.mp3")
    if os.path.exists(dest_mp3) and os.path.getsize(dest_mp3) > 10240:
        dur = get_audio_duration(dest_mp3)
        if dur > 0:
            return {
                "title": clean_q if not is_url else "SoundCloud",
                "file": dest_mp3, "url": clean_q if is_url else "",
                "duration": dur, "source": "SoundCloud (Cache)",
            }

    out_prefix = f"sc_{safe_id}_{int(time.time() * 1000) % 100000}"
    raw_file = None
    try:
        if is_url:
            raw_file, title, duration = _run_ytdlp_cli(
                clean_q, out_prefix, timeout_sec=timeout_sec,
            )
        else:
            # جست‌وجوی ۵ نتیجه و ردکردن خودکار ترک‌های دارای DRM و پیش‌نمایش ۳۰ ثانیه‌ای
            raw_file, title, duration = _run_ytdlp_cli(
                f"scsearch5:{clean_q}",
                out_prefix,
                timeout_sec=timeout_sec,
                allow_playlist=True,
                ignore_errors=True,
                max_downloads=1,
                match_filter="!is_live & duration > 35",
            )
        mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
        cleanup_downloads(keep_paths=[mp3_path])
        return {
            "title": str(title or clean_q), "file": mp3_path, "url": clean_q if is_url else "",
            "duration": duration or get_audio_duration(mp3_path), "source": "SoundCloud",
        }
    finally:
        if raw_file:
            _safe_remove(raw_file, keep_path=dest_mp3)


def _download_youtube_url_internal(target_yt, out_path=None, fallback_query=None, remaining_fn=None):
    """دانلود لایه‌ای از لینک یوتیوب (کش -> yt-dlp -> pytubefix) با مدیریت Cooldown."""
    global _LAST_WORKING_YT_LAYER
    clean_yt, vid_id = _canonical_youtube_url(target_yt)
    cached_mp3 = out_path or (os.path.join(DOWNLOAD_DIR, f"{vid_id}.mp3") if vid_id else None)
    if cached_mp3 and os.path.exists(cached_mp3) and os.path.getsize(cached_mp3) > 10240:
        dur = get_audio_duration(cached_mp3)
        if dur > 0:
            return {
                "title": fallback_query or _get_youtube_title_oembed(clean_yt) or vid_id,
                "file": cached_mp3, "url": clean_yt, "duration": dur, "source": "YouTube (Cache)",
            }

    rem_fn = remaining_fn or (lambda: 20.0)
    layers = [
        ("yt-dlp", lambda rem: download_via_ytdlp(clean_yt, out_path=out_path, max_seconds=min(16, max(7, int(rem))))),
        ("pytubefix", lambda rem: _run_with_hard_timeout(lambda: download_via_pytubefix(clean_yt, out_path=out_path), min(14, max(7, int(rem))))),
    ]
    now = time.time()
    with _STATE_LOCK:
        active_layers = [l for l in layers if _YT_LAYER_COOLDOWN.get(l[0], 0) <= now] or list(layers)
        last_layer = _LAST_WORKING_YT_LAYER
    if last_layer:
        active_layers.sort(key=lambda x: 0 if x[0] == last_layer else 1)

    errors = []
    for name, fn in active_layers:
        rem = rem_fn()
        if rem < 6:
            break
        try:
            res = fn(rem)
            with _STATE_LOCK:
                _LAST_WORKING_YT_LAYER = name
                _YT_LAYER_COOLDOWN.pop(name, None)
            return res
        except Exception as e:
            errors.append(f"{name}: {e}")
            with _STATE_LOCK:
                _YT_LAYER_COOLDOWN[name] = time.time() + 240
    raise RuntimeError(" | ".join(errors[:2]) or "دانلود از یوتیوب ناموفق بود.")


def download_audio(query_or_url, out_path=None, fallback_query=None, max_total_seconds=42, skip_parssource=False):
    """دانلود سریع و هوشمند با سقف زمانی واقعی، ردکردن DRM و جایگزینی خودکار منابع."""
    target = (query_or_url or "").strip()
    if not target:
        raise RuntimeError("نام آهنگ یا لینک خالی است.")

    t_start = time.monotonic()

    def _remaining():
        return max(0.0, float(max_total_seconds) - (time.monotonic() - t_start))

    low = target.lower()

    # ۱) لینک اسپاتیفای
    if "open.spotify.com/" in low or "spotify.link/" in low:
        return download_spotify_audio(target, out_path=out_path)

    # ۲) لینک ساندکلود
    if "soundcloud.com/" in low or "on.soundcloud.com/" in low:
        try:
            return download_via_soundcloud_ytdlp(target, out_path=out_path, timeout_sec=min(24, max(10, int(_remaining()))))
        except Exception as sc_err:
            if _is_drm_error(sc_err):
                if fallback_query:
                    return download_audio(fallback_query, out_path=out_path, max_total_seconds=max(15, int(_remaining())))
                raise RuntimeError("این ترک در ساندکلود دارای قفل DRM است و قابل دریافت نیست؛ لطفاً نام آهنگ را با «پخش نام آهنگ» یا «پخش یوتیوب ...» ارسال کنید.") from sc_err
            raise

    # ۳) لینک دانلود مستقیم GFw
    if low.startswith(("http://", "https://")) and "api.gfwdev.ir/music/download/" in low:
        return download_via_gfw_music(target, out_path=out_path)

    # ۴) لینک مستقیم فایل صوتی (MP3 / M4A / OGG / OPUS / WAV / FLAC)
    if low.startswith(("http://", "https://")) and _RE_DIRECT_AUDIO_EXT.search(low):
        return download_from_google_result(target, title=fallback_query or "", query=fallback_query or "", out_path=out_path)

    # ۵) لینک یوتیوب
    if "youtube.com/" in low or "youtu.be/" in low:
        clean_yt, _ = _canonical_youtube_url(target)
        yt_err = ""
        try:
            return _download_youtube_url_internal(clean_yt, out_path=out_path, fallback_query=fallback_query, remaining_fn=_remaining)
        except Exception as e:
            yt_err = str(e)

        raw_title = _get_youtube_title_oembed(clean_yt) or ""
        candidates = []
        for q in (fallback_query, _clean_music_query(raw_title), raw_title):
            q = (q or "").strip()
            if q and q not in candidates:
                candidates.append(q)

        for cand in candidates[:2]:
            if _remaining() < 6:
                break
            if _parssource_ok():
                try:
                    return download_via_parssource(cand, out_path=out_path, timeout_sec=min(12, max(6, int(_remaining()))))
                except Exception:
                    pass
            if _get_gfw_music_search_key() and _remaining() >= 6:
                try:
                    res = _run_with_hard_timeout(lambda c=cand: download_via_gfw_music(c, out_path=out_path), min(14, max(6, int(_remaining()))))
                    res["source"] = "GFw Music"
                    return res
                except Exception:
                    pass
            if _remaining() >= 6:
                try:
                    res = download_via_soundcloud_ytdlp(cand, out_path=out_path, timeout_sec=min(16, max(7, int(_remaining()))))
                    res["source"] = "SoundCloud"
                    return res
                except Exception:
                    pass
        raise RuntimeError("دانلود از یوتیوب در مهلت مجاز انجام نشد: " + yt_err)

    # ۶) جست‌وجوی متنی عمومی: اولویت اول و اصلی Parssource smusic (۲۲۰ هزار+ آهنگ)
    errors = []

    if (not skip_parssource) and _parssource_ok() and _remaining() >= 8:
        try:
            ps_budget = int(_remaining()) if PARSSOURCE_ONLY else min(26, int(_remaining()))
            return download_via_parssource(target, out_path=out_path, timeout_sec=ps_budget)
        except Exception as e:
            print(f"[Parssource] fallback from '{target}': {e}", flush=True)
            errors.append(f"Parssource: {e}")
            if PARSSOURCE_ONLY:
                raise RuntimeError(f"دانلود از وب‌سرویس Parssource ناموفق بود: {e}") from e

    if _get_gfw_music_search_key() and _remaining() >= 8:
        try:
            return _run_with_hard_timeout(lambda: download_via_gfw_music(target, out_path=out_path), min(14, int(_remaining())))
        except Exception as e:
            errors.append(f"GFw: {e}")

    if _remaining() >= 8:
        try:
            return download_via_soundcloud_ytdlp(target, out_path=out_path, timeout_sec=min(16, max(8, int(_remaining() * 0.55))))
        except Exception as e:
            errors.append(f"SoundCloud: {e}")

    if _remaining() >= 7:
        try:
            yt_res = search_youtube_music(target, max_results=2)
            for item in (yt_res or []):
                yt_url = item.get("url")
                if not yt_url or _remaining() < 6:
                    continue
                try:
                    res = _download_youtube_url_internal(
                        yt_url,
                        out_path=out_path,
                        fallback_query=item.get("title") or target,
                        remaining_fn=_remaining,
                    )
                    if not res.get("title") or res["title"] == _extract_yt_id(yt_url):
                        res["title"] = item.get("title") or target
                    return res
                except Exception as ye:
                    errors.append(f"YouTube: {ye}")
        except Exception as e:
            errors.append(f"YouTube Search: {e}")

    raise RuntimeError("آهنگ از هیچ‌یک از منابع قابل دانلود نبود: " + " | ".join(errors[:3]))


# ==================== جست‌وجو و دانلود مستقیم گوگل ====================
_GOOGLE_SKIP_DOMAINS = (
    "google.com", "googleusercontent.com", "gstatic.com", "googleapis.com",
    "accounts.google", "support.google", "policies.google", "maps.google",
    "webcache.googleusercontent", "translate.google", "w3.org", "schema.org",
)


def _is_valid_web_url(url):
    if not url or not str(url).startswith(("http://", "https://")):
        return False
    low = str(url).lower()
    if any(d in low for d in _GOOGLE_SKIP_DOMAINS):
        return False
    return not any(ext in low for ext in (".jpg", ".jpeg", ".png", ".gif", ".webp", ".svg", ".css", ".js", ".ico"))


def _build_google_query(query):
    q = (query or "").strip()
    if not q:
        return ""
    if any(k in q.lower() for k in ("دانلود", "آهنگ", "موزیک", "mp3", "download", "music", "song")):
        return q
    return f"دانلود آهنگ {q}" if re.search(r"[\u0600-\u06FF]", q) else f"{q} mp3 download"


def _strip_tags(text):
    return _RE_MULTI_SPACE.sub(" ", html.unescape(_RE_HTML_TAGS.sub(" ", str(text or "")))).strip()


def _parse_google_html(page_html, orig_query, max_results=5):
    results, seen = [], set()
    patterns = (
        r'href="/url\?(?:[^"&]*&(?:amp;)?)?q=(https?://[^"&]+)(?:&amp;|&|")[^"]*"[^>]*>(.*?)</a>',
        r'<a[^>]+href="(https?://[^"]+)"[^>]*>.*?<h3[^>]*>(.*?)</h3>',
    )
    for idx_pat, pat in enumerate(patterns):
        for m in re.finditer(pat, page_html, re.I | re.S):
            raw_url = urllib.parse.unquote(html.unescape(m.group(1))) if idx_pat == 0 else html.unescape(m.group(1))
            title = _strip_tags(m.group(2))
            if not _is_valid_web_url(raw_url) or raw_url in seen:
                continue
            if len(title) < 3 or title.lower() in ("cached", "similar", "translate this page"):
                title = urllib.parse.urlparse(raw_url).netloc or orig_query
            seen.add(raw_url)
            results.append({
                "id": len(results) + 1, "title": title[:120], "url": raw_url,
                "duration": 0, "source": "Google", "query": orig_query,
            })
            if len(results) >= max_results:
                return results
    return results


def search_google_web_music(query, max_results=5):
    """جست‌وجوی گوگل از طریق Google Programmable Search JSON API با کش ۱۰ دقیقه‌ای."""
    orig = (query or "").strip()
    if not orig:
        return []
    key = (orig.lower(), int(max_results))
    cached = _cache_get(_GOOGLE_SEARCH_CACHE, key)
    if cached is not None:
        return [dict(x) for x in cached]

    api_key = (os.getenv("GOOGLE_API_KEY") or "").strip()
    cse_id = (os.getenv("GOOGLE_CSE_ID") or "").strip()
    if not api_key or not cse_id:
        raise RuntimeError("برای جست‌وجوی گوگل، GOOGLE_API_KEY و GOOGLE_CSE_ID را تنظیم کنید.")
    params = urllib.parse.urlencode({
        "key": api_key, "cx": cse_id, "q": _build_google_query(orig),
        "num": max(1, min(10, int(max_results))),
    })
    data = _http_get_json("https://www.googleapis.com/customsearch/v1?" + params, timeout=10, retries=1)
    results = []
    for item in (data.get("items") or [])[:max_results]:
        link = (item.get("link") or "").strip()
        title = _strip_tags(item.get("title") or orig)
        if _is_valid_web_url(link):
            results.append({
                "id": len(results) + 1, "title": title[:120], "url": link,
                "duration": 0, "source": "Google Programmable Search", "query": orig,
            })
    if results:
        _cache_set(_GOOGLE_SEARCH_CACHE, key, [dict(x) for x in results], ttl=600)
    return results


def _extract_mp3_from_webpage(page_url, timeout=10):
    headers = {"User-Agent": UA_DESKTOP, "Accept-Encoding": "gzip", "Accept-Language": "fa-IR,fa;q=0.9,en;q=0.8"}
    with urllib.request.urlopen(urllib.request.Request(page_url, headers=headers), timeout=timeout) as resp:
        page_html = _read_http_text(resp).replace("\\/", "/")

    raw_matches = re.findall(r"""(?:https?:)?//[^\s"'<>\\]+\.(?:mp3|m4a|ogg)(?:\?[^\s"'<>\\]*)?""", page_html, re.I)
    for rel in re.findall(r"""(?:href|src)\s*=\s*["']([^"'#]+\.(?:mp3|m4a|ogg)(?:\?[^"']*)?)["']""", page_html, re.I):
        raw_matches.append(urllib.parse.urljoin(page_url, html.unescape(rel.strip())))

    candidates, seen = [], set()
    for raw in raw_matches:
        link = html.unescape(raw).strip()
        if link.startswith("//"):
            link = "https:" + link
        if not link.startswith(("http://", "https://")) or link in seen:
            continue
        seen.add(link)
        low = link.lower()
        score = (50 if ".mp3" in low else 35)
        score += 100 if "320" in low else 70 if "256" in low else 50 if "192" in low else 30 if "128" in low else 0
        if any(b in low for b in ("demo", "teaser", "preview", "sample", "ringtone", "intro", "promo")):
            score -= 120
        candidates.append((score, link))
    if not candidates:
        return None
    candidates.sort(key=lambda x: x[0], reverse=True)
    return candidates[0][1]


def download_from_google_result(url, title="", query="", out_path=None):
    """دانلود فایل صوتی مستقیم یا ارجاع هوشمند به یوتیوب/اسپاتیفای/ساندکلود."""
    target_url = (url or "").strip()
    low = target_url.lower()
    if not target_url.startswith(("https://", "http://")):
        raise RuntimeError("لینک نتیجه معتبر نیست.")
    if "youtube.com/" in low or "youtu.be/" in low:
        return download_via_ytdlp(target_url, out_path=out_path)
    if "open.spotify.com/" in low or "spotify.link/" in low:
        return download_spotify_audio(target_url, out_path=out_path)
    if "soundcloud.com/" in low or "on.soundcloud.com/" in low:
        return download_via_soundcloud_ytdlp(target_url, out_path=out_path)
    if not _RE_DIRECT_AUDIO_EXT.search(low):
        raise RuntimeError("این نتیجه صفحه وب است، نه فایل صوتی مستقیم؛ لینک دانلود رسمی را باز کنید.")

    safe_id = _stable_id(target_url)
    raw_file = os.path.join(DOWNLOAD_DIR, f"gweb_{safe_id}.audio")
    dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"gweb_{safe_id}_ready.mp3")
    if os.path.exists(dest_mp3) and os.path.getsize(dest_mp3) > 10240:
        dur = get_audio_duration(dest_mp3)
        if dur > 0:
            return {
                "title": (title or query or "Audio").strip(), "file": dest_mp3,
                "url": target_url, "duration": dur, "source": "Google direct audio (Cache)",
            }

    os.makedirs(os.path.dirname(raw_file) or ".", exist_ok=True)
    try:
        if _download_binary(target_url, raw_file, timeout=15, retries=1, max_total_seconds=35):
            mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
            cleanup_downloads(keep_paths=[mp3_path])
            return {
                "title": (title or query or "Audio").strip(), "file": mp3_path,
                "url": target_url, "duration": get_audio_duration(mp3_path), "source": "Google direct audio",
            }
    finally:
        _safe_remove(raw_file, keep_path=dest_mp3)
    raise RuntimeError("دانلود فایل صوتی از لینک مستقیم ناموفق بود.")


def download_first_from_google_results(results, query="", out_path=None):
    last_err = None
    for item in (results or [])[:5]:
        url = (item.get("url") or "").strip() if isinstance(item, dict) else ""
        if not url:
            continue
        try:
            return download_from_google_result(url, title=item.get("title") or query, query=query, out_path=out_path)
        except Exception as e:
            last_err = e
    raise last_err or RuntimeError("لینک مستقیم MP3 در نتایج گوگل پیدا نشد.")


# ==================== اسپاتیفای مستقیم ====================
def resolve_spotify_metadata(spotify_url):
    """استخراج مستقیم عنوان و خواننده از لینک اسپاتیفای (oEmbed رسمی + متاتگ صفحه)."""
    url = (spotify_url or "").strip()
    if not url:
        return {"title": "", "artist": "", "full_title": "", "url": ""}
    headers = {"User-Agent": UA_DESKTOP, "Accept-Encoding": "gzip", "Accept-Language": "en-US,en;q=0.9"}
    if "spotify.link/" in url.lower():
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=8) as resp:
                url = resp.geturl() or url
        except Exception:
            pass

    m_tid = re.search(r"open\.spotify\.com/(?:intl-[a-z-]+/)?track/([A-Za-z0-9]+)", url, re.I)
    canonical = f"https://open.spotify.com/track/{m_tid.group(1)}" if m_tid else url
    title, artist = "", ""

    try:
        data = _http_get_json("https://open.spotify.com/oembed?url=" + urllib.parse.quote(canonical, safe=""), timeout=8, retries=1)
        title = (data.get("title") or "").strip()
        artist = (data.get("author_name") or "").strip()
    except Exception:
        pass

    if not title or not artist:
        pages = [canonical] + ([f"https://open.spotify.com/embed/track/{m_tid.group(1)}"] if m_tid else [])
        for page in pages:
            try:
                with urllib.request.urlopen(urllib.request.Request(page, headers=headers), timeout=8) as resp:
                    phtml = _read_http_text(resp)
                if not title:
                    m_og = re.search(r'<meta[^>]+property=["\']og:title["\'][^>]+content=["\']([^"\']+)["\']', phtml, re.I)
                    if m_og:
                        title = html.unescape(m_og.group(1)).strip()
                if not artist:
                    m_t = re.search(r"<title>(.*?)</title>", phtml, re.I | re.S)
                    if m_t:
                        m_by = re.search(r"^(.*?)\s*-\s*(?:song(?:\s+and\s+lyrics)?\s+by|Single\s+by)\s+(.*?)\s*\|\s*Spotify", html.unescape(m_t.group(1)).strip(), re.I)
                        if m_by:
                            title = title or m_by.group(1).strip()
                            artist = m_by.group(2).strip()
                if not artist:
                    m_d = re.search(r'<meta[^>]+property=["\']og:description["\'][^>]+content=["\']([^"\']+)["\']', phtml, re.I)
                    if m_d and "·" in m_d.group(1):
                        cand = html.unescape(m_d.group(1)).split("·", 1)[0].strip()
                        if cand and "listen to" not in cand.lower():
                            artist = cand
                if title and artist:
                    break
            except Exception:
                pass

    full_title = f"{artist} - {title}".strip(" -") if (artist and title and artist.lower() not in title.lower()) else (title or artist)
    return {"title": title, "artist": artist, "full_title": full_title, "url": canonical}


def download_spotify_audio(query_or_url, out_path=None):
    """پخش و دانلود مستقیم اسپاتیفای بدون هیچ وب‌سرویس خارجی."""
    target = (query_or_url or "").strip()
    if not target:
        raise RuntimeError("نام آهنگ یا لینک اسپاتیفای خالی است.")

    spotify_url, expected_dur = "", 0
    if "open.spotify.com/" in target.lower() or "spotify.link/" in target.lower():
        meta = resolve_spotify_metadata(target)
        spotify_url = meta.get("url") or target
        display_title = meta.get("full_title") or ""
        if not display_title:
            raise RuntimeError("نام آهنگ از لینک اسپاتیفای قابل خواندن نبود.")
        yt_queries = [f"{display_title} audio", display_title]
    else:
        display_title = target
        for fn in (search_deezer_music, search_itunes_music):
            items = fn(target, max_results=1)
            if items and items[0].get("title"):
                display_title = items[0]["title"].strip()
                expected_dur = int(items[0].get("duration") or 0)
                break
        yt_queries = list(dict.fromkeys([f"{display_title} audio", display_title, target]))

    errors = []
    # ۱) دانلود مستقیم از یوتیوب
    yt_url = None
    for q in yt_queries[:2]:
        yt_res = search_youtube_music(q, max_results=1)
        if yt_res and yt_res[0].get("url"):
            yt_url = yt_res[0]["url"]
            break
    if yt_url:
        for name, fn in (
            ("yt-dlp", lambda: download_via_ytdlp(yt_url, out_path=out_path, max_seconds=16)),
            ("pytubefix", lambda: _run_with_hard_timeout(lambda: download_via_pytubefix(yt_url, out_path=out_path), 12)),
        ):
            try:
                res = fn()
                res.update({
                    "title": display_title or res.get("title") or target,
                    "url": spotify_url or yt_url,
                    "duration": int(res.get("duration") or expected_dur or 0) or get_audio_duration(res.get("file")),
                    "source": "Spotify",
                })
                return res
            except Exception as e:
                errors.append(f"{name}: {e}")

    # ۲) دانلود مستقیم از SoundCloud
    for sc_q in list(dict.fromkeys([display_title, target])):
        try:
            res = download_via_soundcloud_ytdlp(sc_q, out_path=out_path, timeout_sec=18)
            res.update({
                "title": display_title or res.get("title") or target,
                "url": spotify_url or "",
                "duration": int(res.get("duration") or expected_dur or 0) or get_audio_duration(res.get("file")),
                "source": "Spotify",
            })
            return res
        except Exception as e:
            errors.append(f"SoundCloud: {e}")

    # ۳) دانلود مستقیم از گوگل (در صورت تنظیم کلید API)
    if (os.getenv("GOOGLE_API_KEY") or "").strip() and (os.getenv("GOOGLE_CSE_ID") or "").strip():
        try:
            g_res = search_google_web_music(display_title, max_results=4)
            if g_res:
                res = download_first_from_google_results(g_res, query=display_title, out_path=out_path)
                res.update({"title": display_title or res.get("title") or target, "url": spotify_url, "source": "Spotify"})
                return res
        except Exception as e:
            errors.append(f"Google: {e}")

    raise RuntimeError(f"دانلود «{display_title}» از اسپاتیفای ناموفق بود: " + " | ".join(errors[:2]))


# ==================== بخش جست‌وجوی Parssource smusic و 8D ====================
PARSSOURCE_SMUSIC_API = os.getenv("PARSSOURCE_SMUSIC_API", "https://apis.parssource.ir/smusic/").strip().rstrip("/") + "/"
PARSSOURCE_8D_API = os.getenv("PARSSOURCE_8D_API", "https://apis.parssource.ir/audio-8D/").strip()
PARSSOURCE_TIMEOUT = float(os.getenv("PARSSOURCE_TIMEOUT", "15") or 15)
_PARSSOURCE_DOWN_UNTIL = 0.0
_PARSSOURCE_FAIL_COUNT = 0

_PARSSOURCE_PAGE_KEYS = ("page_url", "page", "post_url", "web_url", "source_url", "article_url")
_PARSSOURCE_IGNORE_URL_KEYS = ("cover", "image", "thumbnail", "thumb", "artwork", "photo", "avatar", "icon")
_RE_IMAGE_EXT = re.compile(r"\.(?:jpg|jpeg|png|webp|gif|svg|ico)(?:\?|$)", re.I)


def _parssource_ok():
    with _STATE_LOCK:
        return time.time() >= _PARSSOURCE_DOWN_UNTIL


def _mark_parssource_ok():
    global _PARSSOURCE_DOWN_UNTIL, _PARSSOURCE_FAIL_COUNT
    with _STATE_LOCK:
        _PARSSOURCE_FAIL_COUNT = 0
        _PARSSOURCE_DOWN_UNTIL = 0.0


def _mark_parssource_down(hard=False):
    global _PARSSOURCE_DOWN_UNTIL, _PARSSOURCE_FAIL_COUNT
    with _STATE_LOCK:
        _PARSSOURCE_FAIL_COUNT += 1
        if hard or _PARSSOURCE_FAIL_COUNT >= 2:
            _PARSSOURCE_DOWN_UNTIL = time.time() + 20


def _score_audio_link(url, label=""):
    """امتیازدهی هوشمند به لینک‌های دانلود (اولویت: 320k -> 256k -> 192k -> 128k، حذف تصاویر و پیش‌نمایش)."""
    u = str(url or "").strip()
    if not u.startswith(("http://", "https://")):
        return -999
    low = u.lower()
    lbl = str(label or "").lower()
    if _RE_IMAGE_EXT.search(low):
        return -999
    score = 0
    if _RE_DIRECT_AUDIO_EXT.search(low) or ".mp3" in low or ".m4a" in low:
        score += 120
    elif any(k in low for k in ("/dl/", "/download", "download=", "stream", "audio", "music")):
        score += 45
    combined = f"{lbl} {low}"
    if "320" in combined or "flac" in combined or "lossless" in combined or "hq" in lbl or "high" in lbl:
        score += 100
    elif "256" in combined:
        score += 80
    elif "192" in combined:
        score += 65
    elif "128" in combined or "lq" in lbl or "medium" in lbl:
        score += 50
    elif "64" in combined:
        score += 20
    if any(b in combined for b in ("demo", "teaser", "preview", "sample", "ringtone", "promo")):
        score -= 100
    return score


def _collect_parssource_links(item):
    """استخراج همه لینک‌های دانلود صوتی (مرتب‌شده از بالاترین کیفیت)، لینک صفحه، کاور و برچسب کیفیت."""
    if not isinstance(item, dict):
        return [], [], "", ""

    page_url = ""
    for pk in _PARSSOURCE_PAGE_KEYS:
        pv = item.get(pk)
        if isinstance(pv, str) and pv.startswith(("http://", "https://")):
            page_url = pv.strip()
            break

    cover_url = ""
    for ck in ("cover", "image", "thumbnail", "artwork", "photo"):
        cv = item.get(ck)
        if isinstance(cv, str) and cv.startswith(("http://", "https://")):
            cover_url = cv.strip()
            break

    found = []  # list of (score, quality_label, url)
    seen = set()

    def _add(url, label=""):
        u = str(url or "").strip()
        if not u.startswith(("http://", "https://")) or u in seen:
            return
        if u == cover_url:
            return
        sc = _score_audio_link(u, label=label)
        if sc < 0:
            return
        seen.add(u)
        q_lbl = ""
        comb = f"{label} {u}".lower()
        for q in ("320", "256", "192", "128", "64"):
            if q in comb:
                q_lbl = f"{q}k"
                break
        found.append((sc, q_lbl, u))

    def _walk(obj, hint_label=""):
        if isinstance(obj, str):
            _add(obj, hint_label)
        elif isinstance(obj, dict):
            # اگر خود دیکشنری نماینده یک لینک کیفیت باشد (مثلاً {"quality": "320", "url": "..."})
            direct_u = obj.get("url") or obj.get("link") or obj.get("download") or obj.get("download_url") or obj.get("file") or obj.get("href")
            q_hint = obj.get("quality") or obj.get("bitrate") or obj.get("label") or obj.get("name") or hint_label
            if isinstance(direct_u, str) and direct_u.startswith(("http://", "https://")):
                _add(direct_u, str(q_hint or ""))
            for k, v in obj.items():
                kl = str(k).lower()
                if kl in _PARSSOURCE_IGNORE_URL_KEYS or kl in _PARSSOURCE_PAGE_KEYS:
                    continue
                if isinstance(v, (str, dict, list)):
                    _walk(v, f"{hint_label} {k}".strip())
        elif isinstance(obj, list):
            for el in obj:
                _walk(el, hint_label)

    # ۱) کلیدهای صریح کیفیت بالا و پایین
    explicit_keys = (
        ("dl_320", "320"), ("link_320", "320"), ("link320", "320"), ("download_320", "320"),
        ("dl320", "320"), ("mp3_320", "320"), ("quality_320", "320"), ("audio_320", "320"),
        ("dl_256", "256"), ("mp3_256", "256"), ("link_256", "256"),
        ("dl_192", "192"), ("mp3_192", "192"), ("link_192", "192"),
        ("dl_128", "128"), ("link_128", "128"), ("link128", "128"), ("download_128", "128"),
        ("dl128", "128"), ("mp3_128", "128"), ("quality_128", "128"), ("audio_128", "128"),
    )
    for k, q_lbl in explicit_keys:
        v = item.get(k)
        if isinstance(v, str):
            _add(v, q_lbl)

    # ۲) کلیدهای مجموعه‌ای لینک‌های دانلود (همه کیفیت‌ها)
    container_keys = (
        "download_links", "dl_links", "downloads", "links", "qualities",
        "files", "audio_links", "mp3_links", "download_url", "audio_url",
        "mp3_url", "stream_url", "direct_link", "direct_url", "music_url",
        "track_url", "dl", "download", "mp3", "audio",
    )
    for ck in container_keys:
        v = item.get(ck)
        if v is not None:
            _walk(v, ck)

    # ۳) بررسی url / link فقط اگر واقعاً لینک فایل صوتی باشد (نه لینک صفحه HTML)
    for uk in ("url", "link"):
        v = item.get(uk)
        if isinstance(v, str) and v.startswith(("http://", "https://")):
            if _RE_DIRECT_AUDIO_EXT.search(v.lower()):
                _add(v, uk)
            elif not page_url:
                page_url = v.strip()

    # ۴) اسکن فراگیر سایر فیلدها (اگر نام کلید در آپدیت جدید وب‌سرویس تغییر کرده باشد)
    if not found:
        for k, v in item.items():
            kl = str(k).lower()
            if kl in _PARSSOURCE_IGNORE_URL_KEYS or kl in _PARSSOURCE_PAGE_KEYS:
                continue
            if isinstance(v, (str, dict, list)):
                _walk(v, str(k))

    # اگر صفحه وب به اشتباه وارد لیست شد ولی لینک صوتی واقعی داریم، فقط لینک‌های واقعی را نگه می‌داریم
    direct_found = [x for x in found if x[0] >= 45]
    final_list = direct_found if direct_found else found
    final_list.sort(key=lambda x: x[0], reverse=True)
    audio_urls = [u for _, _, u in final_list]
    qualities = list(dict.fromkeys([q for _, q, _ in final_list if q]))
    return audio_urls, qualities, page_url, cover_url


def _extract_parssource_link(item):
    urls, _, _, _ = _collect_parssource_links(item)
    return urls[0] if urls else ""


def search_parssource_music(query, limit=10, page=1, max_results=None):
    """جست‌وجو در وب‌سرویس آپدیت‌شده Parssource smusic (۲۲۰ هزار+ آهنگ، پشتیبانی از limit، page و همه کیفیت‌ها)."""
    if not _parssource_ok():
        return []
    clean_q = (query or "").strip()
    if not clean_q:
        return []
    eff_limit = max(1, min(20, int(max_results if max_results is not None else limit)))
    eff_page = max(1, int(page or 1))

    cache_key = (clean_q.lower(), eff_limit, eff_page)
    cached = _cache_get(_PARSSOURCE_SEARCH_CACHE, cache_key)
    if cached is not None:
        return [dict(x) for x in cached]

    qs = urllib.parse.urlencode({"q": clean_q, "limit": eff_limit, "page": eff_page})
    try:
        data = _http_get_json(
            f"{PARSSOURCE_SMUSIC_API}?{qs}",
            timeout=PARSSOURCE_TIMEOUT,
            retries=2,
            proxy_url=_get_parssource_proxy(),
        )
        _mark_parssource_ok()
    except Exception as e:
        print(f"[Parssource smusic] search failed: {e}", flush=True)
        _mark_parssource_down(hard=False)
        return []

    def _find_track_list(obj, depth=0):
        if depth > 3:
            return []
        if isinstance(obj, list):
            if any(isinstance(el, dict) for el in obj):
                return obj
            return []
        if isinstance(obj, dict):
            for k in ("results", "data", "items", "songs", "tracks", "musics", "music", "result", "response", "search", "list"):
                if k in obj:
                    found_l = _find_track_list(obj[k], depth + 1)
                    if found_l:
                        return found_l
            for v in obj.values():
                if isinstance(v, (list, dict)):
                    found_l = _find_track_list(v, depth + 1)
                    if found_l:
                        return found_l
        return []

    items = _find_track_list(data)

    results = []
    seen_keys = set()
    for item in items:
        if not isinstance(item, dict):
            continue
        title = str(item.get("title") or item.get("name") or item.get("song") or item.get("track") or item.get("عنوان") or "").strip()
        artist = item.get("artist") or item.get("singer") or item.get("author") or item.get("خواننده") or ""
        if isinstance(artist, dict):
            artist = artist.get("name") or artist.get("title") or ""
        elif isinstance(artist, list):
            artist = " & ".join(str(a.get("name") if isinstance(a, dict) else a).strip() for a in artist if a)
        artist = str(artist).strip()

        if artist and title and artist.lower() not in title.lower():
            full_title = f"{artist} - {title}".strip(" -")
        else:
            full_title = title or artist or clean_q

        audio_urls, qualities, page_url, cover_url = _collect_parssource_links(item)
        primary_url = audio_urls[0] if audio_urls else ""
        if not primary_url and not page_url:
            continue

        dedup_key = primary_url or page_url
        if dedup_key in seen_keys:
            continue
        seen_keys.add(dedup_key)

        site_name = (
            item.get("site") or item.get("source_site") or item.get("website")
            or item.get("domain") or item.get("source") or ""
        )
        if isinstance(site_name, dict):
            site_name = site_name.get("name") or site_name.get("domain") or ""
        site_name = str(site_name).strip()
        if not site_name and (page_url or primary_url):
            site_name = urllib.parse.urlparse(page_url or primary_url).netloc.replace("www.", "")

        dur_raw = item.get("duration") or item.get("time") or 0
        duration = 0
        if isinstance(dur_raw, (int, float)):
            duration = max(0, int(dur_raw))
        elif isinstance(dur_raw, str) and ":" in dur_raw:
            for part in dur_raw.split(":"):
                if part.strip().isdigit():
                    duration = duration * 60 + int(part.strip())
        elif isinstance(dur_raw, str) and dur_raw.strip().isdigit():
            duration = int(dur_raw.strip())

        results.append({
            "id": len(results) + 1,
            "title": full_title,
            "artist": artist,
            "track_title": title,
            "url": primary_url,
            "alt_urls": audio_urls[1:],
            "qualities": qualities,
            "page_url": page_url,
            "cover": cover_url,
            "site": site_name,
            "duration": duration,
            "source": "Parssource smusic",
        })
        if len(results) >= eff_limit:
            break

    if results:
        print(f"[Parssource smusic] OK: {len(results)} results for '{clean_q}' (page={eff_page})", flush=True)
        _cache_set(_PARSSOURCE_SEARCH_CACHE, cache_key, [dict(x) for x in results], ttl=300)
    else:
        print(f"[Parssource smusic] 0 parsed results for '{clean_q}' (raw keys={list(data.keys())[:8] if isinstance(data, dict) else type(data).__name__})", flush=True)
    return results


def test_parssource_api(query="محسن چاوشی"):
    """تست مستقیم و زنده وب‌سرویس apis.parssource.ir/smusic برای عیب‌یابی فوری روی سرور."""
    t0 = time.monotonic()
    clean_q = (query or "محسن چاوشی").strip()
    qs = urllib.parse.urlencode({"q": clean_q, "limit": 5, "page": 1})
    ep = f"{PARSSOURCE_SMUSIC_API}?{qs}"
    try:
        raw = _http_get_json(ep, timeout=PARSSOURCE_TIMEOUT, retries=1, proxy_url=_get_parssource_proxy())
        ms = int((time.monotonic() - t0) * 1000)
        parsed = search_parssource_music(clean_q, limit=5, page=1)
        keys = list(raw.keys())[:8] if isinstance(raw, dict) else [type(raw).__name__]
        first = parsed[0] if parsed else None
        return {
            "ok": True,
            "ms": ms,
            "count": len(parsed),
            "raw_keys": keys,
            "first_title": first.get("title") if first else "",
            "first_site": first.get("site") if first else "",
            "first_qualities": first.get("qualities") if first else [],
            "first_has_mp3": bool(first and first.get("url")),
        }
    except Exception as e:
        return {"ok": False, "ms": int((time.monotonic() - t0) * 1000), "error": str(e)}


def search_8d_music(query, limit=8, page=1):
    """جست‌وجوی آهنگ برای پخش هشت‌بعدی (اولویت اول: Parssource smusic با پشتیبانی از صفحه‌بندی)."""
    target = (query or "").strip()
    if not target:
        return []
    res = search_parssource_music(target, limit=limit, page=page)
    if res:
        for it in res:
            it["is_8d"] = True
        return res
    for fn in (search_gfw_music, search_youtube_music, search_deezer_music, search_itunes_music):
        try:
            items = fn(target, max_results=limit)
            if items:
                for it in items:
                    it["is_8d"] = True
                return items
        except Exception:
            pass
    return []


def download_8d_audio(query_or_url, out_path=None, fallback_query=None, alt_urls=None, page_url=""):
    """آماده‌سازی نسخه 8D استودیویی با اولویت لینک مستقیم Parssource و تبدیل FFmpeg."""
    target = (query_or_url or "").strip()
    if not target and not fallback_query:
        raise RuntimeError("نام آهنگ یا لینک برای پخش 8D خالی است.")

    src_url = ""
    title = (fallback_query or target).strip()
    duration = 0
    candidate_urls = []
    eff_page_url = (page_url or "").strip()

    if target.startswith(("http://", "https://")):
        src_url = target
        candidate_urls.append(target)
        for u in (alt_urls or []):
            u = str(u or "").strip()
            if u.startswith(("http://", "https://")) and u not in candidate_urls:
                candidate_urls.append(u)
    elif _parssource_ok():
        sm = search_parssource_music(target, limit=3, page=1)
        if sm:
            first = sm[0]
            src_url = first.get("url") or ""
            title = first.get("title") or title
            duration = int(first.get("duration") or 0)
            eff_page_url = eff_page_url or (first.get("page_url") or "")
            for u in ([src_url] + list(first.get("alt_urls") or [])):
                u = str(u or "").strip()
                if u.startswith(("http://", "https://")) and u not in candidate_urls:
                    candidate_urls.append(u)

    # اولویت ۱: تبدیل با API 8D (اگر لینک مستقیم MP3 داریم و parssource سالم است)
    if _parssource_ok() and src_url.startswith(("http://", "https://")) and (_RE_DIRECT_AUDIO_EXT.search(src_url.lower()) or "parssource" in src_url.lower()):
        raw_file = None
        out_mp3 = None
        try:
            ep = f"{PARSSOURCE_8D_API}?url={urllib.parse.quote(src_url, safe='')}"
            data = _http_get_json(ep, timeout=14, retries=1)
            dl_url = _extract_media_url(data)
            if dl_url:
                sid = _stable_id(dl_url)
                raw_file = os.path.join(DOWNLOAD_DIR, f"8d_raw_{sid}.mp3")
                out_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"8d_{sid}.mp3")
                if _download_binary(dl_url, raw_file, timeout=12, retries=1, max_total_seconds=25):
                    mp3_8d = convert_video_to_mp3(raw_file, out_mp3)
                    cleanup_downloads(keep_paths=[mp3_8d])
                    return {
                        "title": f"{title} (8D)", "file": mp3_8d, "url": src_url,
                        "duration": duration or get_audio_duration(mp3_8d), "source": "8D Audio",
                    }
        except Exception:
            pass
        finally:
            if raw_file:
                _safe_remove(raw_file, keep_path=out_mp3)

    # اولویت ۲: دانلود مستقیم هرکدام از کیفیت‌های لینک MP3 (یا استخراج از لینک صفحه) و اعمال افکت 8D با FFmpeg
    src_file = ""
    if not candidate_urls and eff_page_url.startswith(("http://", "https://")):
        try:
            extracted = _extract_mp3_from_webpage(eff_page_url, timeout=8)
            if extracted:
                candidate_urls.append(extracted)
        except Exception:
            pass

    for u in candidate_urls:
        if not (_RE_DIRECT_AUDIO_EXT.search(u.lower()) or "api.gfwdev.ir/music/download/" in u.lower() or "parssource" in u.lower()):
            continue
        sid = _stable_id(u)
        raw_file = os.path.join(DOWNLOAD_DIR, f"sm_raw_{sid}.mp3")
        headers = {"Referer": eff_page_url} if eff_page_url else None
        try:
            if _download_binary(u, raw_file, headers=headers, timeout=12, retries=1, max_total_seconds=25):
                src_file = raw_file
                src_url = u
                break
        except Exception:
            _safe_remove(raw_file)

    # اولویت ۳: استفاده از موتور دانلود هوشمند با عنوان آهنگ (نه لینک خراب)
    if not src_file:
        dl_term = fallback_query if (target.startswith(("http://", "https://")) and fallback_query and not ("youtube.com/" in target.lower() or "youtu.be/" in target.lower())) else (target or fallback_query)
        track = download_audio(dl_term, out_path=out_path, fallback_query=fallback_query)
        src_file = track.get("file") or ""
        src_url = track.get("url") or src_url
        title = fallback_query or track.get("title") or title
        duration = int(track.get("duration") or duration)

    if not src_file or not os.path.exists(src_file):
        raise RuntimeError("فایل صوتی برای تبدیل به 8D آماده نشد.")

    base, _ = os.path.splitext(src_file)
    dest_8d = out_path or f"{base}_8d.mp3"
    if os.path.abspath(dest_8d) == os.path.abspath(src_file):
        dest_8d = f"{base}_8d.mp3"
    try:
        mp3_8d = apply_8d_ffmpeg(src_file, output_file=dest_8d)
    finally:
        if os.path.basename(src_file).startswith("sm_raw_"):
            _safe_remove(src_file, keep_path=dest_8d)
    cleanup_downloads(keep_paths=[mp3_8d])
    return {
        "title": f"{title} (8D)", "file": mp3_8d, "url": src_url,
        "duration": duration or get_audio_duration(mp3_8d), "source": "8D Audio",
    }


# ==================== موتور پخش رادیو زنده (Radio-Browser + ایستگاه‌های منتخب + بافر دوگانه ضدقفل) ====================
RADIO_BITRATE = os.getenv("RADIO_BITRATE", "128k").strip() or "128k"
RADIO_PREBUFFER_KB = max(24, min(256, int(os.getenv("RADIO_PREBUFFER_KB", "64") or 64)))
RADIO_START_BUFFER_SECONDS = max(15, min(60, int(os.getenv("RADIO_START_BUFFER_SECONDS", "25") or 25)))
RADIO_BUFFER_SECONDS = max(15, min(120, int(os.getenv("RADIO_BUFFER_SECONDS", "25") or 25)))
_RADIO_CUSTOM_MIRROR = os.getenv("RADIO_BROWSER_API", "").strip().rstrip("/")
RADIO_BROWSER_MIRRORS = tuple(
    dict.fromkeys(
        ([_RADIO_CUSTOM_MIRROR] if _RADIO_CUSTOM_MIRROR else [])
        + [
            "https://de1.api.radio-browser.info",
            "https://de2.api.radio-browser.info",
            "https://nl1.api.radio-browser.info",
            "https://fi1.api.radio-browser.info",
            "https://at1.api.radio-browser.info",
            "https://all.api.radio-browser.info",
        ]
    )
)

DEFAULT_RADIO_STATIONS = (
    {
        "title": "Radio Paradise • Main Mix",
        "url": "https://stream.radioparadise.com/mp3-192",
        "genre": "Pop / Rock / Eclectic",
        "country": "USA",
        "bitrate": 192,
        "keywords": ("paradise", "pop", "rock", "پاپ", "راک", "پارادایس"),
    },
    {
        "title": "Radio Paradise • Mellow Mix",
        "url": "https://stream.radioparadise.com/mellow-192",
        "genre": "Chill / Acoustic",
        "country": "USA",
        "bitrate": 192,
        "keywords": ("mellow", "chill", "relax", "آرامش", "چیل", "ملایم"),
    },
    {
        "title": "SomaFM • Groove Salad",
        "url": "https://ice2.somafm.com/groovesalad-128-mp3",
        "genre": "Ambient / Chillout",
        "country": "USA",
        "bitrate": 128,
        "keywords": ("groove", "ambient", "chill", "چیل", "آرامش", "بیکلام"),
    },
    {
        "title": "SomaFM • Vaporwaves (Lo-Fi)",
        "url": "https://ice2.somafm.com/vaporwaves-128-mp3",
        "genre": "Lo-Fi / Chillwave",
        "country": "USA",
        "bitrate": 128,
        "keywords": ("lofi", "lo-fi", "vaporwave", "لوفای", "لایفای", "مطالعه"),
    },
    {
        "title": "SomaFM • Beat Blender",
        "url": "https://ice2.somafm.com/beatblender-128-mp3",
        "genre": "Deep House / Electronic",
        "country": "USA",
        "bitrate": 128,
        "keywords": ("house", "deep", "electronic", "beat", "هاوس", "الکترونیک", "کلاب"),
    },
    {
        "title": "Nightride FM • Synthwave",
        "url": "https://stream.nightride.fm/nightride.mp3",
        "genre": "Synthwave / Retrowave",
        "country": "International",
        "bitrate": 192,
        "keywords": ("synthwave", "retrowave", "nightride", "سینث", "شبانه"),
    },
    {
        "title": "Radio Swiss Pop",
        "url": "https://stream.srg-ssr.ch/m/rsp/mp3_128",
        "genre": "Pop",
        "country": "Switzerland",
        "bitrate": 128,
        "keywords": ("swiss", "pop", "پاپ", "خارجی"),
    },
    {
        "title": "Radio Swiss Jazz",
        "url": "https://stream.srg-ssr.ch/m/rsj/mp3_128",
        "genre": "Jazz",
        "country": "Switzerland",
        "bitrate": 128,
        "keywords": ("jazz", "جاز"),
    },
    {
        "title": "Radio Swiss Classic",
        "url": "https://stream.srg-ssr.ch/m/rsc_de/mp3_128",
        "genre": "Classical",
        "country": "Switzerland",
        "bitrate": 128,
        "keywords": ("classic", "classical", "کلاسیک", "پیانو"),
    },
    {
        "title": "SomaFM • DEF CON Radio",
        "url": "https://ice2.somafm.com/defcon-128-mp3",
        "genre": "Electronic / Focus",
        "country": "USA",
        "bitrate": 128,
        "keywords": ("defcon", "coding", "focus", "تمرکز", "برنامه نویسی"),
    },
)


# ==================== کاتالوگ کامل ۱۰۴ شبکه رادیو و رادیو نما (صداوسیما / ایران‌صدا) ====================
IRIB_RADIO_CATALOG = (
    # --- شبکه‌های سراسری و تخصصی (۱ تا ۱۷) ---
    {"id": 1, "title": "رادیو جوان", "slug": "javan", "ch": 12, "kind": "radio", "default_url": "https://rjtvhls.wns.live/hls/stream.m3u8", "aliases": ("جوان", "رایو جوان", "radio javan", "rj", "rjtv", "irib javan"), "rb": ("IRIB Radio Javan", "Radio Javan")},
    {"id": 2, "title": "رادیو ایران", "slug": "iran", "ch": 11, "kind": "radio", "aliases": ("ایران", "radio iran", "irib iran"), "rb": ("IRIB Radio Iran", "Radio Iran")},
    {"id": 3, "title": "رادیو ورزش", "slug": "varzesh", "ch": 14, "kind": "radio", "aliases": ("ورزش", "radio varzesh"), "rb": ("IRIB Radio Varzesh", "Radio Varzesh")},
    {"id": 4, "title": "رادیو سلامت", "slug": "salamat", "ch": 19, "kind": "radio", "aliases": ("سلامت", "radio salamat"), "rb": ("IRIB Radio Salamat", "Radio Salamat")},
    {"id": 5, "title": "رادیو فرهنگ", "slug": "farhang", "ch": 15, "kind": "radio", "aliases": ("فرهنگ", "radio farhang"), "rb": ("IRIB Radio Farhang", "Radio Farhang")},
    {"id": 6, "title": "رادیو معارف", "slug": "maaref", "ch": 16, "kind": "radio", "aliases": ("معارف", "radio maaref"), "rb": ("IRIB Radio Maaref", "Radio Maaref")},
    {"id": 7, "title": "رادیو پیام", "slug": "payam", "ch": 13, "kind": "radio", "aliases": ("پیام", "radio payam"), "rb": ("IRIB Radio Payam", "Radio Payam")},
    {"id": 8, "title": "رادیو اقتصاد", "slug": "eghtesad", "ch": 18, "kind": "radio", "aliases": ("اقتصاد", "radio eghtesad"), "rb": ("IRIB Radio Eghtesad", "Radio Eghtesad")},
    {"id": 9, "title": "رادیو آوا", "slug": "ava", "ch": 22, "kind": "radio", "aliases": ("آوا", "اوا", "radio ava"), "rb": ("IRIB Radio Ava", "Radio Ava")},
    {"id": 10, "title": "رادیو صبا", "slug": "saba", "ch": 24, "kind": "radio", "aliases": ("صبا", "radio saba"), "rb": ("IRIB Radio Saba", "Radio Saba")},
    {"id": 11, "title": "رادیو قرآن", "slug": "quran", "ch": 17, "kind": "radio", "aliases": ("قرآن", "قران", "radio quran"), "rb": ("IRIB Radio Quran", "Radio Quran")},
    {"id": 12, "title": "رادیو نمایش", "slug": "namayesh", "ch": 23, "kind": "radio", "aliases": ("نمایش", "radio namayesh"), "rb": ("IRIB Radio Namayesh", "Radio Namayesh")},
    {"id": 13, "title": "رادیو تهران", "slug": "tehran", "ch": 20, "kind": "radio", "aliases": ("تهران", "radio tehran"), "rb": ("IRIB Radio Tehran", "Radio Tehran")},
    {"id": 14, "title": "رادیو گفتگو", "slug": "goftogoo", "ch": 21, "kind": "radio", "aliases": ("گفتگو", "گفت و گو", "گفت‌وگو", "radio goftogoo"), "rb": ("IRIB Radio Goftogoo", "Radio Goftogoo")},
    {"id": 15, "title": "رادیو ترتیل", "slug": "tartil", "ch": 26, "kind": "radio", "aliases": ("ترتیل", "radio tartil"), "rb": ("IRIB Radio Tartil", "Radio Tartil")},
    {"id": 16, "title": "رادیو تلاوت", "slug": "telavat", "ch": 25, "kind": "radio", "aliases": ("تلاوت", "radio telavat"), "rb": ("IRIB Radio Telavat", "Radio Telavat")},
    {"id": 17, "title": "رادیو مقاومت", "slug": "moghavemat", "ch": 27, "kind": "radio", "aliases": ("مقاومت", "radio moghavemat"), "rb": ("IRIB Radio Moghavemat", "Moghavemat")},
    # --- شبکه‌های استانی (۱۸ تا ۵۰) ---
    {"id": 18, "title": "رادیو خوزستان", "slug": "khozestan", "ch": 0, "kind": "radio", "aliases": ("خوزستان", "اهواز", "khozestan", "khuzestan"), "rb": ("Khuzestan", "Khozestan", "Ahvaz")},
    {"id": 19, "title": "رادیو مازندران", "slug": "mazandaran", "ch": 0, "kind": "radio", "aliases": ("مازندران", "ساری", "mazandaran"), "rb": ("Mazandaran", "Sari")},
    {"id": 20, "title": "رادیو گلستان", "slug": "golestan", "ch": 0, "kind": "radio", "aliases": ("گلستان", "گرگان", "golestan"), "rb": ("Golestan", "Gorgan")},
    {"id": 21, "title": "رادیو آذربایجان شرقی", "slug": "azarbayjansharghi", "ch": 0, "kind": "radio", "aliases": ("آذربایجان شرقی", "اذربایجان شرقی", "تبریز", "tabriz"), "rb": ("Tabriz", "East Azerbaijan", "Azarbayjan")},
    {"id": 22, "title": "رادیو آذربایجان غربی", "slug": "azarbayjangharbi", "ch": 0, "kind": "radio", "aliases": ("آذربایجان غربی", "اذربایجان غربی", "ارومیه", "urmia"), "rb": ("Urmia", "West Azerbaijan")},
    {"id": 23, "title": "رادیو کرمان", "slug": "kerman", "ch": 0, "kind": "radio", "aliases": ("کرمان", "kerman"), "rb": ("Kerman",)},
    {"id": 24, "title": "رادیو گیلان", "slug": "gilan", "ch": 0, "kind": "radio", "aliases": ("گیلان", "رشت", "gilan", "guilan"), "rb": ("Gilan", "Guilan", "Rasht")},
    {"id": 25, "title": "رادیو کیش", "slug": "kish", "ch": 0, "kind": "radio", "aliases": ("کیش", "kish"), "rb": ("Kish",)},
    {"id": 26, "title": "رادیو البرز", "slug": "alborz", "ch": 0, "kind": "radio", "aliases": ("البرز", "کرج", "alborz"), "rb": ("Alborz", "Karaj")},
    {"id": 27, "title": "رادیو کردستان", "slug": "kordestan", "ch": 0, "kind": "radio", "aliases": ("کردستان", "سنندج", "kordestan", "kurdistan"), "rb": ("Kordestan", "Kurdistan", "Sanandaj")},
    {"id": 28, "title": "رادیو یزد", "slug": "yazd", "ch": 0, "kind": "radio", "aliases": ("یزد", "yazd"), "rb": ("Yazd",)},
    {"id": 29, "title": "رادیو ایلام", "slug": "ilam", "ch": 0, "kind": "radio", "aliases": ("ایلام", "ilam"), "rb": ("Ilam",)},
    {"id": 30, "title": "رادیو آبادان", "slug": "abadan", "ch": 0, "kind": "radio", "aliases": ("آبادان", "ابادان", "abadan"), "rb": ("Abadan",)},
    {"id": 31, "title": "رادیو اصفهان", "slug": "esfahan", "ch": 0, "kind": "radio", "aliases": ("اصفهان", "esfahan", "isfahan"), "rb": ("Isfahan", "Esfahan")},
    {"id": 32, "title": "رادیو اردبیل", "slug": "ardabil", "ch": 0, "kind": "radio", "aliases": ("اردبیل", "ardabil"), "rb": ("Ardabil",)},
    {"id": 33, "title": "رادیو بوشهر", "slug": "bushehr", "ch": 0, "kind": "radio", "aliases": ("بوشهر", "bushehr"), "rb": ("Bushehr",)},
    {"id": 34, "title": "رادیو دنا", "slug": "dena", "ch": 0, "kind": "radio", "aliases": ("دنا", "یاسوج", "کهگیلویه", "dena", "yasuj"), "rb": ("Dena", "Yasuj")},
    {"id": 35, "title": "رادیو خراسان شمالی", "slug": "khorasanshomali", "ch": 0, "kind": "radio", "aliases": ("خراسان شمالی", "بجنورد", "bojnord"), "rb": ("North Khorasan", "Bojnord")},
    {"id": 36, "title": "رادیو خلیج فارس", "slug": "khalijefars", "ch": 0, "kind": "radio", "aliases": ("خلیج فارس", "هرمزگان", "بندرعباس", "hormozgan"), "rb": ("Khalij Fars", "Hormozgan", "Bandar Abbas")},
    {"id": 37, "title": "رادیو مرکزی", "slug": "markazi", "ch": 0, "kind": "radio", "aliases": ("مرکزی", "اراک", "markazi", "arak"), "rb": ("Markazi", "Arak")},
    {"id": 38, "title": "رادیو زنجان", "slug": "zanjan", "ch": 0, "kind": "radio", "aliases": ("زنجان", "zanjan"), "rb": ("Zanjan",)},
    {"id": 39, "title": "رادیو همدان", "slug": "hamedan", "ch": 0, "kind": "radio", "aliases": ("همدان", "hamedan", "hamadan"), "rb": ("Hamedan", "Hamadan")},
    {"id": 40, "title": "رادیو فارس", "slug": "fars", "ch": 0, "kind": "radio", "aliases": ("فارس", "شیراز", "fars", "shiraz"), "rb": ("Fars", "Shiraz")},
    {"id": 41, "title": "رادیو خراسان رضوی", "slug": "khorasanrazavi", "ch": 0, "kind": "radio", "aliases": ("خراسان رضوی", "مشهد", "mashhad", "razavi"), "rb": ("Khorasan Razavi", "Mashhad")},
    {"id": 42, "title": "رادیو خراسان جنوبی", "slug": "khorasanjonobi", "ch": 0, "kind": "radio", "aliases": ("خراسان جنوبی", "بیرجند", "birjand"), "rb": ("South Khorasan", "Birjand")},
    {"id": 43, "title": "رادیو مهاباد", "slug": "mahabad", "ch": 0, "kind": "radio", "aliases": ("مهاباد", "mahabad"), "rb": ("Mahabad",)},
    {"id": 44, "title": "رادیو کرمانشاه", "slug": "kermanshah", "ch": 0, "kind": "radio", "aliases": ("کرمانشاه", "kermanshah"), "rb": ("Kermanshah",)},
    {"id": 45, "title": "رادیو سیستان و بلوچستان", "slug": "sistan", "ch": 0, "kind": "radio", "aliases": ("سیستان و بلوچستان", "سیستان", "بلوچستان", "زاهدان", "sistan"), "rb": ("Sistan", "Zahedan")},
    {"id": 46, "title": "رادیو قزوین", "slug": "qazvin", "ch": 0, "kind": "radio", "aliases": ("قزوین", "qazvin"), "rb": ("Qazvin",)},
    {"id": 47, "title": "رادیو قم", "slug": "qom", "ch": 0, "kind": "radio", "aliases": ("قم", "qom"), "rb": ("Qom",)},
    {"id": 48, "title": "رادیو سمنان", "slug": "semnan", "ch": 0, "kind": "radio", "aliases": ("سمنان", "semnan"), "rb": ("Semnan",)},
    {"id": 49, "title": "رادیو لرستان", "slug": "lorestan", "ch": 0, "kind": "radio", "aliases": ("لرستان", "خرم آباد", "lorestan"), "rb": ("Lorestan",)},
    {"id": 50, "title": "رادیو چهارمحال بختیاری", "slug": "chaharmahal", "ch": 0, "kind": "radio", "aliases": ("چهارمحال بختیاری", "چهارمحال و بختیاری", "شهرکرد", "chaharmahal"), "rb": ("Chaharmahal", "Shahrekord")},
    # --- شبکه‌های برون‌مرزی (۵۱ تا ۵۹) ---
    {"id": 51, "title": "رادیو دری", "slug": "dari", "ch": 0, "kind": "radio", "aliases": ("دری", "dari", "pars today dari"), "rb": ("Pars Today Dari", "Radio Dari")},
    {"id": 52, "title": "رادیو برونمرزی", "slug": "boronmarzi1", "ch": 0, "kind": "radio", "aliases": ("برونمرزی", "برون مرزی", "برونمرزی 1", "برون‌مرزی"), "rb": ("Pars Today", "IRIB World Service")},
    {"id": 53, "title": "رادیو برونمرزی ۲", "slug": "boronmarzi2", "ch": 0, "kind": "radio", "aliases": ("برونمرزی 2", "برون مرزی 2", "برونمرزی ۲"), "rb": ("Pars Today", "IRIB World Service")},
    {"id": 54, "title": "رادیو برونمرزی ۳", "slug": "boronmarzi3", "ch": 0, "kind": "radio", "aliases": ("برونمرزی 3", "برون مرزی 3", "برونمرزی ۳"), "rb": ("Pars Today", "IRIB World Service")},
    {"id": 55, "title": "رادیو برونمرزی ۴", "slug": "boronmarzi4", "ch": 0, "kind": "radio", "aliases": ("برونمرزی 4", "برون مرزی 4", "برونمرزی ۴"), "rb": ("Pars Today", "IRIB World Service")},
    {"id": 56, "title": "رادیو برونمرزی ۵", "slug": "boronmarzi5", "ch": 0, "kind": "radio", "aliases": ("برونمرزی 5", "برون مرزی 5", "برونمرزی ۵"), "rb": ("Pars Today", "IRIB World Service")},
    {"id": 57, "title": "رادیو برونمرزی ۶", "slug": "boronmarzi6", "ch": 0, "kind": "radio", "aliases": ("برونمرزی 6", "برون مرزی 6", "برونمرزی ۶"), "rb": ("Pars Today", "IRIB World Service")},
    {"id": 58, "title": "رادیو برونمرزی (تبریز)", "slug": "boronmarzi-tabriz", "ch": 0, "kind": "radio", "aliases": ("برونمرزی تبریز", "برونمرزی (تبریز)"), "rb": ("Tabriz", "Pars Today Azeri")},
    {"id": 59, "title": "رادیو برونمرزی (رضوی)", "slug": "boronmarzi-razavi", "ch": 0, "kind": "radio", "aliases": ("برونمرزی رضوی", "برونمرزی (رضوی)"), "rb": ("Mashhad", "Pars Today Dari")},
    # --- شبکه‌های رادیو نما (۶۰ تا ۱۰۴) ---
    {"id": 60, "title": "نمای قرآن", "slug": "quran", "ch": 17, "kind": "nama", "aliases": ("رادیو نمای قرآن", "نمای قران"), "rb": ("IRIB Radio Quran", "Radio Quran")},
    {"id": 61, "title": "نمای ترتیل", "slug": "tartil", "ch": 26, "kind": "nama", "aliases": ("رادیو نمای ترتیل",), "rb": ("IRIB Radio Tartil", "Radio Tartil")},
    {"id": 62, "title": "نمای گفت و گو", "slug": "goftogoo", "ch": 21, "kind": "nama", "aliases": ("نمای گفتگو", "نمای گفت‌وگو", "رادیو نمای گفتگو"), "rb": ("IRIB Radio Goftogoo", "Radio Goftogoo")},
    {"id": 63, "title": "نمای تلاوت", "slug": "telavat", "ch": 25, "kind": "nama", "aliases": ("رادیو نمای تلاوت",), "rb": ("IRIB Radio Telavat", "Radio Telavat")},
    {"id": 64, "title": "نمای صبا", "slug": "saba", "ch": 24, "kind": "nama", "aliases": ("رادیو نمای صبا",), "rb": ("IRIB Radio Saba", "Radio Saba")},
    {"id": 65, "title": "نمای نمایش", "slug": "namayesh", "ch": 23, "kind": "nama", "aliases": ("رادیو نمای نمایش",), "rb": ("IRIB Radio Namayesh", "Radio Namayesh")},
    {"id": 66, "title": "نمای آوا", "slug": "ava", "ch": 22, "kind": "nama", "aliases": ("نمای اوا", "رادیو نمای آوا"), "rb": ("IRIB Radio Ava", "Radio Ava")},
    {"id": 67, "title": "نمای تهران", "slug": "tehran", "ch": 20, "kind": "nama", "aliases": ("رادیو نمای تهران",), "rb": ("IRIB Radio Tehran", "Radio Tehran")},
    {"id": 68, "title": "نمای اقتصاد", "slug": "eghtesad", "ch": 18, "kind": "nama", "aliases": ("رادیو نمای اقتصاد",), "rb": ("IRIB Radio Eghtesad", "Radio Eghtesad")},
    {"id": 69, "title": "نمای ورزش", "slug": "varzesh", "ch": 14, "kind": "nama", "aliases": ("رادیو نمای ورزش",), "rb": ("IRIB Radio Varzesh", "Radio Varzesh")},
    {"id": 70, "title": "نمای سلامت", "slug": "salamat", "ch": 19, "kind": "nama", "aliases": ("رادیو نمای سلامت",), "rb": ("IRIB Radio Salamat", "Radio Salamat")},
    {"id": 71, "title": "نمای فرهنگ", "slug": "farhang", "ch": 15, "kind": "nama", "aliases": ("رادیو نمای فرهنگ",), "rb": ("IRIB Radio Farhang", "Radio Farhang")},
    {"id": 72, "title": "نمای معارف", "slug": "maaref", "ch": 16, "kind": "nama", "aliases": ("رادیو نمای معارف",), "rb": ("IRIB Radio Maaref", "Radio Maaref")},
    {"id": 73, "title": "نمای جوان", "slug": "javan", "ch": 12, "kind": "nama", "aliases": ("رادیو نمای جوان",), "rb": ("IRIB Radio Javan", "Radio Javan")},
    {"id": 74, "title": "نمای پیام", "slug": "payam", "ch": 13, "kind": "nama", "aliases": ("رادیو نمای پیام",), "rb": ("IRIB Radio Payam", "Radio Payam")},
    {"id": 75, "title": "نمای ایران", "slug": "iran", "ch": 11, "kind": "nama", "aliases": ("رادیو نمای ایران",), "rb": ("IRIB Radio Iran", "Radio Iran")},
    {"id": 76, "title": "نمای زیارت", "slug": "ziarat", "ch": 0, "kind": "nama", "aliases": ("زیارت", "رادیو زیارت", "رادیو نمای زیارت"), "rb": ("Ziarat", "IRIB Radio Ziarat")},
    {"id": 77, "title": "نمای خراسان جنوبی", "slug": "khorasanjonobi", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای خراسان جنوبی",), "rb": ("South Khorasan", "Birjand")},
    {"id": 78, "title": "نمای خلیج فارس", "slug": "khalijefars", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای خلیج فارس",), "rb": ("Khalij Fars", "Hormozgan")},
    {"id": 79, "title": "نمای فارس", "slug": "fars", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای فارس",), "rb": ("Fars", "Shiraz")},
    {"id": 80, "title": "نمای خوزستان", "slug": "khozestan", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای خوزستان",), "rb": ("Khuzestan", "Ahvaz")},
    {"id": 81, "title": "نمای اصفهان", "slug": "esfahan", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای اصفهان",), "rb": ("Isfahan", "Esfahan")},
    {"id": 82, "title": "نمای قزوین", "slug": "qazvin", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای قزوین",), "rb": ("Qazvin",)},
    {"id": 83, "title": "نمای ایلام", "slug": "ilam", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای ایلام",), "rb": ("Ilam",)},
    {"id": 84, "title": "نمای گلستان", "slug": "golestan", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای گلستان",), "rb": ("Golestan",)},
    {"id": 85, "title": "نمای دنا (یاسوج)", "slug": "dena", "ch": 0, "kind": "nama", "aliases": ("نمای دنا", "نمای یاسوج", "رادیو نمای دنا"), "rb": ("Dena", "Yasuj")},
    {"id": 86, "title": "نمای خراسان رضوی", "slug": "khorasanrazavi", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای خراسان رضوی",), "rb": ("Khorasan Razavi", "Mashhad")},
    {"id": 87, "title": "نمای البرز", "slug": "alborz", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای البرز",), "rb": ("Alborz", "Karaj")},
    {"id": 88, "title": "نمای آبادان", "slug": "abadan", "ch": 0, "kind": "nama", "aliases": ("نمای ابادان", "رادیو نمای آبادان"), "rb": ("Abadan",)},
    {"id": 89, "title": "نمای مازندران", "slug": "mazandaran", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای مازندران",), "rb": ("Mazandaran",)},
    {"id": 90, "title": "نمای کرمانشاه", "slug": "kermanshah", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای کرمانشاه",), "rb": ("Kermanshah",)},
    {"id": 91, "title": "نمای اردبیل", "slug": "ardabil", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای اردبیل",), "rb": ("Ardabil",)},
    {"id": 92, "title": "نمای چهارمحال بختیاری", "slug": "chaharmahal", "ch": 0, "kind": "nama", "aliases": ("نمای چهارمحال و بختیاری", "رادیو نمای چهارمحال بختیاری"), "rb": ("Chaharmahal",)},
    {"id": 93, "title": "نمای کرمان", "slug": "kerman", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای کرمان",), "rb": ("Kerman",)},
    {"id": 94, "title": "نمای بوشهر", "slug": "bushehr", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای بوشهر",), "rb": ("Bushehr",)},
    {"id": 95, "title": "نمای سمنان", "slug": "semnan", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای سمنان",), "rb": ("Semnan",)},
    {"id": 96, "title": "نمای خراسان شمالی", "slug": "khorasanshomali", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای خراسان شمالی",), "rb": ("North Khorasan",)},
    {"id": 97, "title": "نمای زنجان", "slug": "zanjan", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای زنجان",), "rb": ("Zanjan",)},
    {"id": 98, "title": "نمای سیستان و بلوچستان", "slug": "sistan", "ch": 0, "kind": "nama", "aliases": ("نمای سیستان", "رادیو نمای سیستان و بلوچستان"), "rb": ("Sistan", "Zahedan")},
    {"id": 99, "title": "نمای قم", "slug": "qom", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای قم",), "rb": ("Qom",)},
    {"id": 100, "title": "نمای گیلان", "slug": "gilan", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای گیلان",), "rb": ("Gilan", "Rasht")},
    {"id": 101, "title": "نمای لرستان", "slug": "lorestan", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای لرستان",), "rb": ("Lorestan",)},
    {"id": 102, "title": "نمای یزد", "slug": "yazd", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای یزد",), "rb": ("Yazd",)},
    {"id": 103, "title": "نمای مرکزی", "slug": "markazi", "ch": 0, "kind": "nama", "aliases": ("رادیو نمای مرکزی",), "rb": ("Markazi", "Arak")},
    {"id": 104, "title": "رادیو نمای مقاومت (استودیو)", "slug": "moghavemat", "ch": 27, "kind": "nama", "aliases": ("نمای مقاومت", "مقاومت استودیو", "رادیو نمای مقاومت"), "rb": ("IRIB Radio Moghavemat", "Moghavemat")},
)

_IRANSEDA_DIR_CACHE = {"exp": 0.0, "by_norm": {}, "by_ch": {}}
_IRANSEDA_STREAM_CACHE = {}
_RB_IR_POOL_CACHE = {"exp": 0.0, "items": []}


def _norm_fa_radio(text):
    s = str(text or "").strip().lower()
    s = s.translate(str.maketrans("۰۱۲۳۴۵۶۷۸۹يك‌", "0123456789یک "))
    s = s.replace("آ", "ا").replace("أ", "ا").replace("إ", "ا").replace("ة", "ه").replace("ؤ", "و")
    s = re.sub(r"[()\[\]«»ـ\-_.:،,/]+", " ", s)
    return _RE_MULTI_SPACE.sub(" ", s).strip()


def _get_radio_proxy():
    """پروکسی اختصاصی رادیو ایران (برای عبور از محدودیت IP خارج از کشور روی ایران‌صدا در Railway)."""
    return (os.getenv("RADIO_PROXY") or os.getenv("IRAN_PROXY") or "").strip()


def _is_irib_host(url):
    low = str(url or "").lower()
    return any(h in low for h in ("iranseda.ir", "irib.ir", "telewebion.com", "sepehr.ir", "sedasima"))


def _build_radio_headers(url, extra=None):
    headers = {
        "User-Agent": UA_DESKTOP,
        "Accept": "*/*",
        "Accept-Language": "fa-IR,fa;q=0.9,en;q=0.8",
        "Connection": "close",
    }
    if _is_irib_host(url):
        headers["Referer"] = "https://radio.iranseda.ir/"
        headers["Origin"] = "https://radio.iranseda.ir"
    if extra:
        headers.update(extra)
    return headers


def _urlopen_radio(req_or_url, timeout=6):
    """باز کردن لینک رادیو با پشتیبانی خودکار از SSL سایت‌های ایرانی و پروکسی اختیاری."""
    proxy = _get_radio_proxy()
    try:
        return _open_url_smart(req_or_url, timeout=timeout, ctx=None, proxy_url=proxy)
    except (urllib.error.URLError, ssl.SSLError, OSError) as e:
        err_low = str(e).lower()
        if any(k in err_low for k in ("certificate_verify_failed", "ssl", "cert", "tls")):
            ctx = ssl._create_unverified_context()
            return _open_url_smart(req_or_url, timeout=timeout, ctx=ctx, proxy_url=proxy)
        raise


def _load_env_irib_stream_map():
    """خواندن نقشه اختیاری لینک‌های مستقیم از متغیر محیطی IRIB_STREAM_MAP (JSON)."""
    raw = (os.getenv("IRIB_STREAM_MAP") or "").strip()
    if not raw:
        return {}
    try:
        parsed = json.loads(raw)
        if isinstance(parsed, dict):
            return {_norm_fa_radio(k): str(v).strip() for k, v in parsed.items() if str(v or "").strip().startswith(("http://", "https://"))}
    except Exception:
        pass
    return {}


def get_irib_radio_catalog(custom_stations=None, category="all"):
    """فهرست کامل ۱۰۴ ایستگاه رادیو و رادیو نما (به‌همراه ایستگاه‌های سفارشی اضافه)."""
    custom_override = {}
    extra_custom = []
    for st in (custom_stations or []):
        if not isinstance(st, dict):
            continue
        name = (st.get("name") or st.get("title") or "").strip()
        url = _sanitize_http_url(st.get("url") or "")
        if not name or not url:
            continue
        norm_n = _norm_fa_radio(name)
        custom_override[norm_n] = url
        extra_custom.append((norm_n, name, url))

    env_map = _load_env_irib_stream_map()
    matched_custom_norms = set()
    results = []

    for item in IRIB_RADIO_CATALOG:
        if category == "nama" and item["kind"] != "nama":
            continue
        if category == "provincial" and not (18 <= item["id"] <= 50):
            continue
        if category == "national" and item["id"] > 17:
            continue

        norm_title = _norm_fa_radio(item["title"])
        direct_url = custom_override.get(norm_title) or env_map.get(norm_title) or env_map.get(str(item["id"])) or ""
        if norm_title in custom_override:
            matched_custom_norms.add(norm_title)
        if not direct_url:
            for al in item.get("aliases", ()):
                na = _norm_fa_radio(al)
                if na in custom_override:
                    direct_url = custom_override[na]
                    matched_custom_norms.add(na)
                    break
                if na in env_map:
                    direct_url = env_map[na]
                    break
        if not direct_url:
            direct_url = (item.get("default_url") or "").strip()

        results.append({
            "id": item["id"],
            "irib_id": item["id"],
            "title": item["title"],
            "slug": item["slug"],
            "ch": item["ch"],
            "kind": item["kind"],
            "aliases": item.get("aliases", ()),
            "rb": item.get("rb", ()),
            "url": direct_url,
            "duration": 0,
            "source": "IRIB Radio",
            "is_radio": True,
            "is_irib": True,
            "genre": "رادیو نما 📺" if item["kind"] == "nama" else "صداوسیما 🇮🇷",
            "country": "Iran",
            "bitrate": 128,
        })

    if category == "all":
        next_id = len(IRIB_RADIO_CATALOG) + 1
        for norm_n, name, url in extra_custom:
            if norm_n in matched_custom_norms:
                continue
            results.append({
                "id": next_id,
                "title": name,
                "url": url,
                "duration": 0,
                "source": "Radio",
                "is_radio": True,
                "is_irib": False,
                "genre": "سفارشی ⭐",
                "country": "",
                "bitrate": 0,
            })
            next_id += 1

    return results


def get_irib_station_by_id(station_id, custom_stations=None):
    try:
        sid = int(station_id)
    except (TypeError, ValueError):
        return None
    for st in get_irib_radio_catalog(custom_stations=custom_stations, category="all"):
        if st["id"] == sid:
            return st
    return None


def match_irib_stations(query, custom_stations=None, max_results=10):
    """تطبیق هوشمند نام فارسی/انگلیسی یا شماره با کاتالوگ ۱۰۴ شبکه رادیو و رادیو نما."""
    q_raw = (query or "").strip()
    if not q_raw:
        return []
    q_norm = _norm_fa_radio(q_raw)
    q_no_prefix = re.sub(r"^(?:رادیو\s+نمای|رادیو|نمای)\s+", "", q_norm).strip()
    wants_nama = ("نما" in q_norm)

    scored = []
    for st in get_irib_radio_catalog(custom_stations=custom_stations, category="all"):
        t_norm = _norm_fa_radio(st["title"])
        t_no_prefix = re.sub(r"^(?:رادیو\s+نمای|رادیو|نمای)\s+", "", t_norm).strip()
        is_nama = st.get("kind") == "nama"
        aliases = [_norm_fa_radio(a) for a in st.get("aliases", ())]

        score = 0
        if q_norm == t_norm:
            score = 1000
        elif q_norm in aliases:
            score = 920
        elif q_no_prefix and q_no_prefix == t_no_prefix:
            score = 880 if (wants_nama == is_nama) else 720
        elif t_norm.startswith(q_norm):
            score = 800
        elif q_norm in t_norm:
            score = 700
        elif any(q_norm in a or a == q_no_prefix for a in aliases if a):
            score = 640
        elif q_no_prefix and len(q_no_prefix) >= 2 and q_no_prefix in t_no_prefix:
            score = 580

        if score > 0:
            if wants_nama and is_nama:
                score += 120
            elif (not wants_nama) and (not is_nama):
                score += 90
            scored.append((score, -int(st["id"]), st))

    scored.sort(key=lambda x: (x[0], x[1]), reverse=True)
    return [st for _, _, st in scored[: int(max_results)]]


def _extract_stream_urls_from_html(page_html, base_url=""):
    """استخراج تمام لینک‌های زنده .m3u8 / .mp3 / .aac از HTML یا JS صفحات رسمی ایران‌صدا."""
    text = str(page_html or "").replace("\\/", "/")
    raw_links = re.findall(
        r"""(?:https?:)?//[^\s"'<>\\]+\.(?:m3u8|mp3|aac|ogg)(?:\?[^\s"'<>\\]*)?""",
        text,
        re.I,
    )
    found, seen = [], set()
    for raw in raw_links:
        link = html.unescape(raw).strip()
        if link.startswith("//"):
            link = "https:" + link
        if not link.startswith(("http://", "https://")) or link in seen:
            continue
        low = link.lower()
        if any(bad in low for bad in (".js", ".css", "promo", "teaser", "ad.", "logo")):
            continue
        seen.add(link)
        found.append(link)
    return found


def _fetch_iranseda_directory():
    """دریافت و کش ۳۰ دقیقه‌ای فهرست زنده کانال‌های رسمی از صفحات ایران‌صدا."""
    now = time.time()
    with _STATE_LOCK:
        if _IRANSEDA_DIR_CACHE["exp"] > now:
            return _IRANSEDA_DIR_CACHE["by_norm"], _IRANSEDA_DIR_CACHE["by_ch"]

    by_norm, by_ch = {}, {}
    headers = {"User-Agent": UA_DESKTOP, "Accept-Encoding": "gzip", "Accept-Language": "fa-IR,fa;q=0.9"}
    for page_url in (
        "https://radio.iranseda.ir/",
        "https://radio.iranseda.ir/live/",
        "https://radio.iranseda.ir/RadioNama/",
    ):
        try:
            req = urllib.request.Request(page_url, headers=headers)
            with _urlopen_radio(req, timeout=5) as resp:
                phtml = _read_http_text(resp)
            # استخراج لینک‌های کانال شامل ch=XX و عنوان فارسی آن‌ها
            for m in re.finditer(r'href=["\']([^"\']*?(?:ch|CH)=(\d+)[^"\']*)["\'][^>]*>(.*?)</a>', phtml, re.I | re.S):
                ch_num = int(m.group(2))
                title_txt = _strip_tags(m.group(3))
                norm_t = _norm_fa_radio(title_txt)
                if norm_t:
                    by_norm[norm_t] = ch_num
                by_ch.setdefault(ch_num, set())
            # استخراج هرگونه لینک مستقیم m3u8/mp3 جاسازی‌شده در JSON صفحه
            for stream_u in _extract_stream_urls_from_html(phtml, base_url=page_url):
                by_ch.setdefault(0, set()).add(stream_u)
        except Exception:
            continue

    with _STATE_LOCK:
        _IRANSEDA_DIR_CACHE["exp"] = now + 1800
        _IRANSEDA_DIR_CACHE["by_norm"] = by_norm
        _IRANSEDA_DIR_CACHE["by_ch"] = by_ch
    return by_norm, by_ch


def _fetch_iranseda_player_streams(ch_num):
    """استخراج لینک زنده (HLS/MP3) از صفحه رسمی پخش‌کننده ایران‌صدا برای یک کانال."""
    if not ch_num or int(ch_num) <= 0:
        return []
    key = ("ch", int(ch_num))
    cached = _cache_get(_IRANSEDA_STREAM_CACHE, key)
    if cached is not None:
        return [u for u in cached if not is_radio_url_dead(u)]

    headers = {"User-Agent": UA_DESKTOP, "Accept-Encoding": "gzip", "Accept-Language": "fa-IR,fa;q=0.9"}
    urls, seen = [], set()
    for ep in (
        f"https://player.iranseda.ir/live-player/?VALID=TRUE&ch={int(ch_num)}",
        f"https://radio.iranseda.ir/live/?VALID=TRUE&ch={int(ch_num)}",
    ):
        try:
            req = urllib.request.Request(ep, headers=headers)
            with _urlopen_radio(req, timeout=5) as resp:
                phtml = _read_http_text(resp)
            for u in _extract_stream_urls_from_html(phtml, base_url=ep):
                if u not in seen and not is_radio_url_dead(u):
                    seen.add(u)
                    urls.append(u)
            if urls:
                break
        except Exception:
            continue

    if urls:
        _cache_set(_IRANSEDA_STREAM_CACHE, key, list(urls), ttl=900)
    return urls


_PUBLIC_IR_M3U_CACHE = {"exp": 0.0, "items": []}
_PUBLIC_IR_M3U_SOURCES = (
    "https://iptv-org.github.io/iptv/countries/ir.m3u",
    "https://iptv-org.github.io/iptv/categories/radio.m3u",
)


def _parse_m3u_entries(text):
    """استخراج زوج‌های (عنوان، لینک) از فایل‌های عمومی M3U."""
    entries = []
    cur_title = ""
    for raw_ln in str(text or "").splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        if ln.startswith("#EXTINF:"):
            cur_title = ln.rsplit(",", 1)[-1].strip() if "," in ln else ""
            m_tvg = re.search(r'tvg-name="([^"]+)"', ln, re.I)
            if m_tvg and not cur_title:
                cur_title = m_tvg.group(1).strip()
        elif not ln.startswith("#") and ln.startswith(("http://", "https://")):
            entries.append({"title": cur_title, "url": ln})
            cur_title = ""
    return entries


def _get_public_iran_m3u_pool():
    """کش ۶۰ دقیقه‌ای آینه‌های عمومی بدون تحریم از مخازن M3U روی GitHub Pages (قابل‌دسترس بدون پروکسی)."""
    now = time.time()
    with _STATE_LOCK:
        if _PUBLIC_IR_M3U_CACHE["exp"] > now and _PUBLIC_IR_M3U_CACHE["items"]:
            return list(_PUBLIC_IR_M3U_CACHE["items"])

    pool, seen = [], set()
    headers = {"User-Agent": UA_DESKTOP, "Accept-Encoding": "gzip"}
    for src_u in _PUBLIC_IR_M3U_SOURCES:
        try:
            req = urllib.request.Request(src_u, headers=headers)
            with urllib.request.urlopen(req, timeout=6) as resp:
                txt = _read_http_text(resp)
            for item in _parse_m3u_entries(txt):
                u = item.get("url") or ""
                if not u or u in seen or is_radio_url_dead(u):
                    continue
                # در لیست سراسری radio.m3u فقط ایستگاه‌های مرتبط با ایران/فارسی را نگه می‌داریم
                if "categories/radio.m3u" in src_u:
                    hay = (item.get("title", "") + " " + u).lower()
                    if not any(k in hay for k in ("irib", "iran", "persian", "farsi", "tehran", "javan", "varzesh", "quran", "رادیو", "ایران")):
                        continue
                seen.add(u)
                pool.append(item)
        except Exception:
            continue

    with _STATE_LOCK:
        _PUBLIC_IR_M3U_CACHE["exp"] = now + 3600
        _PUBLIC_IR_M3U_CACHE["items"] = list(pool)
    return pool


def _get_rb_iran_pool():
    """کش ۱۵ دقیقه‌ای لیست کامل ایستگاه‌های زنده ایران و فارسی از Radio-Browser (بدون نیاز به پروکسی)."""
    now = time.time()
    with _STATE_LOCK:
        if _RB_IR_POOL_CACHE["exp"] > now and _RB_IR_POOL_CACHE["items"]:
            return list(_RB_IR_POOL_CACHE["items"])

    pool, seen = [], set()
    for kwargs in ({"countrycode": "IR"}, {"language": "persian"}, {"query": "IRIB"}):
        try:
            for item in search_radio_browser(max_results=80, **kwargs):
                u = item.get("url")
                if u and u not in seen and not is_radio_url_dead(u):
                    seen.add(u)
                    pool.append(item)
        except Exception:
            continue

    with _STATE_LOCK:
        _RB_IR_POOL_CACHE["exp"] = now + 900
        _RB_IR_POOL_CACHE["items"] = list(pool)
    return pool


def resolve_irib_station_urls(station, custom_stations=None):
    """گردآوری و اولویت‌بندی تمام لینک‌های زنده قابل‌اتصال برای یک ایستگاه از لیست ۱۰۴ شبکه صداوسیما."""
    if not isinstance(station, dict):
        return []
    urls, seen = [], set()

    def _push(u):
        u = _sanitize_http_url(u)
        if u.startswith(("http://", "https://")) and u not in seen and not is_radio_url_dead(u):
            seen.add(u)
            urls.append(u)

    # ۱) لینک سفارشی یا IRIB_STREAM_MAP
    _push(station.get("url"))

    # ۲) جست‌وجوی داینامیک در Radio-Browser (آینه‌های جهانی بدون محدودیت IP خارج از کشور)
    rb_queries = list(station.get("rb") or ())
    slug = (station.get("slug") or "").strip().lower()
    title_norm = _norm_fa_radio(station.get("title") or "")
    title_core = re.sub(r"^(?:رادیو\s+نمای|رادیو|نمای)\s+", "", title_norm).strip()
    rb_pool = _get_rb_iran_pool()
    rb_tokens = [t.lower() for t in rb_queries if t] + ([f"radio {slug}", f"radio-{slug}", f"/{slug}"] if slug else [])

    # اولویت اول: آینه‌های غیر iranseda (معمولاً بدون محدودیت IP روی Railway)
    global_mirrors, ir_mirrors = [], []
    for item in rb_pool:
        hay = (item.get("title", "") + " " + item.get("genre", "") + " " + item.get("url", "")).lower()
        hay_fa = _norm_fa_radio(item.get("title", ""))
        matched = (
            any(tok in hay for tok in rb_tokens)
            or (title_norm and title_norm in hay_fa)
            or (title_core and len(title_core) >= 3 and title_core in hay_fa)
        )
        if matched:
            u = item.get("url") or ""
            if _is_irib_host(u):
                ir_mirrors.append(u)
            else:
                global_mirrors.append(u)

    for u in global_mirrors:
        _push(u)

    # ۳) تطبیق با آینه‌های عمومی M3U روی GitHub Pages (بدون نیاز به پروکسی)
    m3u_pool = _get_public_iran_m3u_pool()
    for item in m3u_pool:
        hay = (item.get("title", "") + " " + item.get("url", "")).lower()
        hay_fa = _norm_fa_radio(item.get("title", ""))
        if (
            any(tok in hay for tok in rb_tokens)
            or (title_norm and title_norm in hay_fa)
            or (title_core and len(title_core) >= 3 and title_core in hay_fa)
        ):
            _push(item.get("url"))

    for u in ir_mirrors:
        _push(u)

    # جست‌وجوی مستقیم با نام انگلیسی اختصاصی در Radio-Browser اگر هنوز لینک کافی نداریم
    if len(urls) < 2 and rb_queries:
        for rq in rb_queries[:2]:
            try:
                for item in search_radio_browser(query=rq, max_results=5):
                    _push(item.get("url"))
            except Exception:
                pass

    # ۴) استخراج زنده از صفحه پخش‌کننده رسمی ایران‌صدا (با SSL خودکار و Referer رسمی)
    ch_num = int(station.get("ch") or 0)
    if not ch_num:
        by_norm, _ = _fetch_iranseda_directory()
        ch_num = by_norm.get(title_norm, 0)
        if not ch_num:
            for al in station.get("aliases", ()):
                ch_num = by_norm.get(_norm_fa_radio(al), 0)
                if ch_num:
                    break
    if ch_num:
        for u in _fetch_iranseda_player_streams(ch_num):
            _push(u)

    # ۵) آدرس‌های استاندارد HLS صداوسیما / ایران‌صدا (همراه با CDNهای جایگزین)
    if slug:
        is_nama = station.get("kind") == "nama"
        cdn_cands = []
        if is_nama:
            cdn_cands.extend([
                f"https://s0.cdn1.iranseda.ir/liveedge/radionama-{slug}/playlist.m3u8",
                f"https://s1.cdn1.iranseda.ir/liveedge/radionama-{slug}/playlist.m3u8",
                f"https://s0.cdn2.iranseda.ir/liveedge/radionama-{slug}/playlist.m3u8",
                f"https://s0.cdn1.iranseda.ir/liveedge/nama-{slug}/playlist.m3u8",
            ])
        cdn_cands.extend([
            f"https://s0.cdn1.iranseda.ir/liveedge/radio-{slug}/playlist.m3u8",
            f"https://s1.cdn1.iranseda.ir/liveedge/radio-{slug}/playlist.m3u8",
            f"https://s0.cdn2.iranseda.ir/liveedge/radio-{slug}/playlist.m3u8",
            f"https://live.iranseda.ir/hls/radio-{slug}/index.m3u8",
        ])
        for cu in cdn_cands:
            _push(cu)

    return urls


def test_irib_station_connectivity(station, custom_stations=None):
    """تست مستقیم اتصال بدون پروکسی به تمام لینک‌های کاندیدای یک ایستگاه برای عیب‌یابی فوری."""
    urls = resolve_irib_station_urls(station, custom_stations=custom_stations)
    report = []
    working_url = ""
    for u in urls[:8]:
        t0 = time.monotonic()
        host = urllib.parse.urlparse(u).netloc
        try:
            res = resolve_radio_stream(u, timeout=5)
            ms = int((time.monotonic() - t0) * 1000)
            working_url = res.get("url") or u
            report.append(f"✅ {host} ({ms}ms)")
            break
        except Exception as e:
            ms = int((time.monotonic() - t0) * 1000)
            report.append(f"✕ {host} ({ms}ms): {str(e)[:80]}")
    return {"working_url": working_url, "total_candidates": len(urls), "details": report}


_RADIO_GENRE_ALIASES = {
    "جوان": ("javan", "IR"),
    "رادیو جوان": ("javan", "IR"),
    "ایرانی": ("persian", "IR"),
    "فارسی": ("persian", "IR"),
    "ایران": ("persian", "IR"),
    "پاپ": ("pop", None),
    "رپ": ("rap", None),
    "هیپ هاپ": ("hiphop", None),
    "سنتی": ("persian", "IR"),
    "لوفای": ("lofi", None),
    "لایفای": ("lofi", None),
    "چیل": ("chill", None),
    "آرامش": ("chillout", None),
    "بیکلام": ("instrumental", None),
    "کلاسیک": ("classical", None),
    "جاز": ("jazz", None),
    "راک": ("rock", None),
    "الکترونیک": ("electronic", None),
    "هاوس": ("house", None),
    "ترنس": ("trance", None),
    "تکنو": ("techno", None),
    "قرآن": ("quran", None),
    "قران": ("quran", None),
    "ورزشی": ("sport", None),
    "خبری": ("news", None),
    "خبر": ("news", None),
    "ترکی": ("turkish", "TR"),
    "عربی": ("arabic", None),
}


def mark_radio_url_dead(url, cooldown_sec=900):
    """ثبت موقت ایستگاه‌های دارای خطای DNS یا قطعی برای جلوگیری از تکرار خطا."""
    u = str(url or "").strip()
    if not u:
        return
    with _STATE_LOCK:
        _RADIO_DEAD_URL_COOLDOWN[u] = time.time() + max(60, int(cooldown_sec))


def is_radio_url_dead(url):
    u = str(url or "").strip()
    if not u:
        return False
    now = time.time()
    with _STATE_LOCK:
        exp = _RADIO_DEAD_URL_COOLDOWN.get(u, 0.0)
        if exp > now:
            return True
        if exp:
            _RADIO_DEAD_URL_COOLDOWN.pop(u, None)
    return False


def get_builtin_radio_stations(custom_stations=None):
    """فهرست ایستگاه‌های سفارشی ذخیره‌شده + ایستگاه‌های منتخب داخلی."""
    results = []
    seen = set()
    for st in (custom_stations or []):
        if not isinstance(st, dict):
            continue
        url = _sanitize_http_url(st.get("url") or "")
        name = (st.get("name") or st.get("title") or "").strip()
        if not url or not name or url in seen:
            continue
        seen.add(url)
        results.append({
            "id": len(results) + 1,
            "title": name,
            "url": url,
            "duration": 0,
            "source": "Radio",
            "is_radio": True,
            "genre": st.get("genre") or "سفارشی ⭐",
            "country": st.get("country") or "",
            "bitrate": int(st.get("bitrate") or 0),
        })
    for st in DEFAULT_RADIO_STATIONS:
        url = st["url"]
        if url in seen:
            continue
        seen.add(url)
        results.append({
            "id": len(results) + 1,
            "title": st["title"],
            "url": url,
            "duration": 0,
            "source": "Radio",
            "is_radio": True,
            "genre": st.get("genre") or "Radio",
            "country": st.get("country") or "",
            "bitrate": int(st.get("bitrate") or 0),
        })
    return results


def _format_rb_station(item, next_id):
    if not isinstance(item, dict):
        return None
    url = (item.get("url_resolved") or item.get("url") or "").strip()
    if not url.startswith(("http://", "https://")):
        return None
    name = _RE_MULTI_SPACE.sub(" ", str(item.get("name") or "")).strip()
    if not name:
        return None
    tags = [t.strip() for t in str(item.get("tags") or "").split(",") if t.strip()][:3]
    genre = " / ".join(tags) if tags else "Radio"
    return {
        "id": next_id,
        "title": name[:90],
        "url": url,
        "duration": 0,
        "source": "Radio",
        "is_radio": True,
        "genre": genre[:60],
        "country": (item.get("country") or item.get("countrycode") or "").strip()[:30],
        "bitrate": int(item.get("bitrate") or 0),
    }


def search_radio_browser(query="", max_results=8, language=None, countrycode=None, tag=None):
    """جست‌وجوی زنده و سریع در دیتابیس جهانی Radio-Browser با Failover و حذف ایستگاه‌های قطع‌شده."""
    params = {
        "hidebroken": "true",
        "order": "clickcount",
        "reverse": "true",
        "limit": str(max(1, min(120, int(max_results) * 2))),
    }
    if query:
        params["name"] = str(query).strip()
    if language:
        params["language"] = str(language).strip().lower()
    if countrycode:
        params["countrycode"] = str(countrycode).strip().upper()
    if tag:
        params["tag"] = str(tag).strip().lower()

    cache_key = tuple(sorted(params.items())) + (("max", int(max_results)),)
    cached = _cache_get(_RADIO_SEARCH_CACHE, cache_key)
    if cached is not None:
        alive = [dict(x) for x in cached if not is_radio_url_dead(x.get("url"))]
        for idx_i, it in enumerate(alive, 1):
            it["id"] = idx_i
        if alive:
            return alive

    qs = urllib.parse.urlencode(params)
    headers = {"User-Agent": "YyrzMusicBot/2.7 (+https://github.com)"}
    raw_items = None
    for mirror in RADIO_BROWSER_MIRRORS:
        try:
            data = _http_get_json(f"{mirror}/json/stations/search?{qs}", headers=headers, timeout=4, retries=1)
            if isinstance(data, list):
                raw_items = data
                break
        except Exception as e:
            print(f"[RadioBrowser] {mirror} failed: {e}", flush=True)

    if not raw_items:
        return []

    results, seen = [], set()
    for item in raw_items:
        if not isinstance(item, dict):
            continue
        if item.get("lastcheckok") == 0:
            continue
        formatted = _format_rb_station(item, len(results) + 1)
        if not formatted or formatted["url"] in seen or is_radio_url_dead(formatted["url"]):
            continue
        seen.add(formatted["url"])
        results.append(formatted)
        if len(results) >= int(max_results):
            break

    if results:
        _cache_set(_RADIO_SEARCH_CACHE, cache_key, [dict(x) for x in results], ttl=600)
    return results


def get_persian_radio_stations(max_results=10, custom_stations=None):
    """دریافت ایستگاه‌های زنده فارسی و ایرانی (سفارشی + Radio-Browser)."""
    results, seen = [], set()

    for st in (custom_stations or []):
        if not isinstance(st, dict):
            continue
        url = _sanitize_http_url(st.get("url") or "")
        name = (st.get("name") or "").strip()
        if url and name and url not in seen and not is_radio_url_dead(url):
            seen.add(url)
            results.append({
                "id": len(results) + 1,
                "title": name,
                "url": url,
                "duration": 0,
                "source": "Radio",
                "is_radio": True,
                "genre": "سفارشی ⭐",
                "country": "Iran",
                "bitrate": 0,
            })

    for kwargs in ({"language": "persian"}, {"countrycode": "IR"}, {"tag": "persian"}):
        if len(results) >= int(max_results):
            break
        try:
            fetched = search_radio_browser(max_results=max_results, **kwargs)
            for item in fetched:
                if item["url"] in seen:
                    continue
                seen.add(item["url"])
                item["id"] = len(results) + 1
                results.append(item)
                if len(results) >= int(max_results):
                    break
        except Exception:
            pass

    return results


def search_radio_stations(query="", max_results=8, custom_stations=None):
    """جست‌وجوی یکپارچه رادیو (کاتالوگ ۱۰۴ شبکه ایران‌صدا -> سفارشی -> خارجی منتخب -> Radio-Browser)."""
    q = (query or "").strip()
    if not q:
        return get_irib_radio_catalog(custom_stations=custom_stations, category="all")

    low_q = q.lower()
    results, seen = [], set()

    # ۰) تطبیق مستقیم با کاتالوگ ۱۰۴ شبکه رادیو و رادیو نما (صداوسیما)
    for st in match_irib_stations(q, custom_stations=custom_stations, max_results=max_results):
        dedup = f"irib:{st['id']}"
        if dedup not in seen:
            seen.add(dedup)
            if st.get("url"):
                seen.add(st["url"])
            item = dict(st)
            item["id"] = len(results) + 1
            results.append(item)
            if len(results) >= int(max_results):
                return results

    # ۱) تطبیق با ایستگاه‌های سفارشی کاربر
    for st in (custom_stations or []):
        if not isinstance(st, dict):
            continue
        name = (st.get("name") or "").strip()
        url = _sanitize_http_url(st.get("url") or "")
        if not name or not url or url in seen or is_radio_url_dead(url):
            continue
        if low_q in name.lower():
            seen.add(url)
            results.append({
                "id": len(results) + 1,
                "title": name,
                "url": url,
                "duration": 0,
                "source": "Radio",
                "is_radio": True,
                "genre": "سفارشی ⭐",
                "country": "",
                "bitrate": 0,
            })

    # ۲) تطبیق با ایستگاه‌های منتخب داخلی
    for st in DEFAULT_RADIO_STATIONS:
        haystack = " ".join([st["title"], st.get("genre", ""), " ".join(st.get("keywords", ()))]).lower()
        if low_q in haystack and st["url"] not in seen and not is_radio_url_dead(st["url"]):
            seen.add(st["url"])
            results.append({
                "id": len(results) + 1,
                "title": st["title"],
                "url": st["url"],
                "duration": 0,
                "source": "Radio",
                "is_radio": True,
                "genre": st.get("genre") or "Radio",
                "country": st.get("country") or "",
                "bitrate": int(st.get("bitrate") or 0),
            })

    # ۳) جست‌وجوی زنده در Radio-Browser با ترجمه هوشمند ژانرها و ایستگاه‌های فارسی
    if len(results) < int(max_results):
        alias = _RADIO_GENRE_ALIASES.get(low_q)
        rb_calls = []
        if alias:
            tag_or_lang, cc = alias
            if tag_or_lang in ("persian", "turkish", "arabic"):
                rb_calls.append({"language": tag_or_lang})
                if cc:
                    rb_calls.append({"countrycode": cc})
            elif tag_or_lang == "javan":
                rb_calls.append({"query": "javan"})
                rb_calls.append({"query": "radio javan"})
                rb_calls.append({"language": "persian"})
            else:
                rb_calls.append({"tag": tag_or_lang})
                rb_calls.append({"query": tag_or_lang})
        else:
            rb_calls.append({"query": q})
            rb_calls.append({"tag": low_q})

        for kwargs in rb_calls:
            if len(results) >= int(max_results):
                break
            try:
                for item in search_radio_browser(max_results=max_results, **kwargs):
                    if item["url"] in seen:
                        continue
                    seen.add(item["url"])
                    item["id"] = len(results) + 1
                    results.append(item)
                    if len(results) >= int(max_results):
                        break
            except Exception:
                pass

    return results[: int(max_results)]


def _parse_radio_playlist_text(text, base_url=""):
    """استخراج اولین آدرس استریم واقعی از فایل‌های پلی‌لیست .pls یا .m3u."""
    lines = [ln.strip() for ln in str(text or "").splitlines() if ln.strip()]
    for ln in lines:
        m = re.match(r"^File\d+\s*=\s*(https?://\S+)$", ln, re.I)
        if m:
            return m.group(1).strip()
    for ln in lines:
        if ln.startswith("#"):
            continue
        if ln.startswith(("http://", "https://")):
            return ln
        if base_url and not ln.startswith("[") and "=" not in ln:
            joined = urllib.parse.urljoin(base_url, ln)
            if joined.startswith(("http://", "https://")):
                return joined
    return None


def resolve_radio_stream(url, timeout=6, _depth=0):
    """اعتبارسنجی سریع و استخراج لینک نهایی استریم رادیو با تشخیص دقیق خطای DNS و ثبت ایستگاه قطع‌شده."""
    target = _sanitize_http_url(url)
    if not target.startswith(("http://", "https://")):
        raise RuntimeError("لینک استریم رادیو معتبر نیست (باید با http یا https شروع شود).")
    if _depth > 2:
        return {"url": target, "content_type": "", "icy_name": ""}

    headers = _build_radio_headers(target, extra={"Icy-MetaData": "0"})
    req = urllib.request.Request(_sanitize_http_url(target), headers=headers)
    try:
        with _urlopen_radio(req, timeout=timeout) as resp:
            final_url = resp.geturl() or target
            ctype = (resp.headers.get("Content-Type") or "").lower()
            icy_name = (resp.headers.get("icy-name") or resp.headers.get("Icy-Name") or "").strip()

            is_hls = ".m3u8" in final_url.lower() or ("mpegurl" in ctype)
            is_playlist_hint = (
                final_url.lower().split("?")[0].endswith((".pls", ".m3u", ".xspf"))
                or any(k in ctype for k in ("audio/x-scpls", "audio/x-mpegurl", "application/pls"))
            )
            read_size = 4096 if (is_playlist_hint or is_hls) else 512
            sample = resp.read(read_size)

            is_hls = is_hls and (b"#EXT-X-" in sample or ".m3u8" in final_url.lower())
            is_playlist = not is_hls and (is_playlist_hint or sample.lstrip().startswith(b"[playlist]"))
            if is_playlist:
                extracted = _parse_radio_playlist_text(sample.decode("utf-8", errors="ignore"), base_url=final_url)
                if extracted and extracted != final_url:
                    return resolve_radio_stream(extracted, timeout=timeout, _depth=_depth + 1)
                mark_radio_url_dead(target)
                raise RuntimeError("لینک استریم معتبر داخل فایل پلی‌لیست رادیو یافت نشد.")

            if "text/html" in ctype or _looks_like_html(sample):
                mark_radio_url_dead(target)
                raise RuntimeError("این آدرس صفحه وب (HTML) است و استریم زنده صوتی نیست.")

            return {"url": final_url, "content_type": ctype, "icy_name": icy_name}
    except urllib.error.HTTPError as e:
        if e.code in (404, 410, 403, 502, 503):
            mark_radio_url_dead(target)
        raise RuntimeError(f"ایستگاه رادیو پاسخ نداد (HTTP {e.code}).") from e
    except (urllib.error.URLError, TimeoutError, ConnectionError, OSError) as e:
        mark_radio_url_dead(target)
        err_low = str(e).lower()
        if "name or service not known" in err_low or "nodename nor servname" in err_low or "getaddrinfo failed" in err_low:
            host = urllib.parse.urlparse(target).netloc
            raise RuntimeError(f"دامنه ایستگاه رادیویی ({host}) دیگر فعال نیست یا در DNS یافت نشد.") from e
        raise RuntimeError(f"اتصال به سرور رادیو برقرار نشد: {e}") from e


def _build_radio_ffmpeg_cmd(stream_url, out_target, volume=100, bass=0, treble=0, bitrate=None, duration_sec=None, fmt="mp3", compat=False):
    """ساخت دستور FFmpeg پایدار برای استریم صوتی و HLS رادیو نما (-vn -sn -dn) با بافر و پروکسی اختیاری."""
    af = build_ffmpeg_filter(volume=volume, speed=1.0, bass=bass, treble=treble)
    br = str(bitrate or RADIO_BITRATE)
    is_hls = ".m3u8" in str(stream_url or "").lower()
    radio_proxy = _get_radio_proxy()
    cmd = [
        "ffmpeg", "-y", "-nostdin", "-hide_banner", "-loglevel", "error",
        "-threads", RADIO_FFMPEG_THREADS,
    ]
    if not compat:
        cmd += ["-user_agent", UA_DESKTOP]
        if _is_irib_host(stream_url):
            cmd += ["-headers", "Referer: https://radio.iranseda.ir/\r\nOrigin: https://radio.iranseda.ir\r\n"]
        if str(stream_url or "").lower().startswith("https://"):
            cmd += ["-tls_verify", "0"]
        if radio_proxy and radio_proxy.startswith(("http://", "https://")):
            cmd += ["-http_proxy", radio_proxy]
        cmd += [
            "-reconnect", "1",
            "-reconnect_streamed", "1",
            "-reconnect_delay_max", "4",
            "-fflags", "+discardcorrupt",
            "-probesize", "131072" if is_hls else "65536",
            "-analyzeduration", "2000000" if is_hls else "1500000",
            "-thread_queue_size", "1024",
        ]
        if not is_hls:
            cmd += ["-reconnect_at_eof", "1"]
    cmd += ["-i", str(stream_url)]
    if duration_sec and duration_sec > 0:
        cmd += ["-t", str(int(duration_sec))]
    cmd += [
        "-vn", "-sn", "-dn", "-af", af,
        "-codec:a", "libmp3lame",
        "-b:a", br, "-minrate", br, "-maxrate", br, "-bufsize", "256k",
        "-compression_level", "7",
        "-ar", "48000", "-ac", "2",
        "-write_xing", "0", "-id3v2_version", "0",
    ]
    if fmt:
        cmd += ["-f", fmt]
    cmd.append(str(out_target))
    return cmd


class RadioRelayStream:
    """رله زنده محلی با بافر حافظه‌ای (Jitter Buffer) و اتصال مجدد خودکار بدون قطع شدن ویس‌چت."""

    def __init__(self, stream_url, volume=100, bass=0, treble=0, bitrate=None, prebuffer_bytes=None, max_buffer_bytes=655360):
        if not shutil.which("ffmpeg"):
            raise RuntimeError("برنامه ffmpeg روی سرور نصب نیست.")
        self.stream_url = str(stream_url)
        self.volume = volume
        self.bass = bass
        self.treble = treble
        self.bitrate = str(bitrate or RADIO_BITRATE)
        self.prebuffer_bytes = int(prebuffer_bytes or (RADIO_PREBUFFER_KB * 1024))
        self.max_buffer_bytes = max(self.prebuffer_bytes * 3, int(max_buffer_bytes))

        self._lock = threading.Lock()
        self._cond = threading.Condition(self._lock)
        self._chunks = deque()
        self._buffered_bytes = 0
        self._total_produced = 0
        self._stop_event = threading.Event()
        self._ready_event = threading.Event()
        self._fatal_error = None
        self._proc = None
        self._thread = threading.Thread(target=self._producer_loop, name="radio_relay", daemon=True)

    def start(self, wait_timeout=10.0):
        self._thread.start()
        if not self._ready_event.wait(timeout=float(wait_timeout)):
            err = self._fatal_error or "پاسخ صوتی از سرور رادیو در مهلت مجاز دریافت نشد."
            self.stop()
            raise RuntimeError(err)
        if self._fatal_error and self._total_produced < 4096:
            err = self._fatal_error
            self.stop()
            raise RuntimeError(err)
        return True

    def _terminate_proc(self):
        proc = self._proc
        self._proc = None
        if proc is not None:
            try:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=1.5)
                    except Exception:
                        proc.kill()
            except Exception:
                pass
            for pipe in (getattr(proc, "stdout", None), getattr(proc, "stderr", None)):
                if pipe:
                    try:
                        pipe.close()
                    except Exception:
                        pass

    def _producer_loop(self):
        compat = False
        restarts = 0
        try:
            while not self._stop_event.is_set():
                cmd = _build_radio_ffmpeg_cmd(
                    self.stream_url,
                    "pipe:1",
                    volume=self.volume,
                    bass=self.bass,
                    treble=self.treble,
                    bitrate=self.bitrate,
                    fmt="mp3",
                    compat=compat,
                )
                try:
                    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=16384)
                except Exception as exc:
                    self._fatal_error = f"خطا در اجرای FFmpeg: {exc}"
                    self._ready_event.set()
                    break

                self._proc = proc
                got_bytes_this_run = 0
                try:
                    while not self._stop_event.is_set():
                        data = proc.stdout.read(8192)
                        if not data:
                            break
                        got_bytes_this_run += len(data)
                        with self._cond:
                            while self._buffered_bytes >= self.max_buffer_bytes and not self._stop_event.is_set():
                                # اگر مصرف‌کننده کند باشد یا هنوز وصل نشده باشد، تا آزادشدن جا صبر می‌کنیم
                                self._cond.wait(timeout=0.25)
                            if self._stop_event.is_set():
                                break
                            self._chunks.append(data)
                            self._buffered_bytes += len(data)
                            self._total_produced += len(data)
                            if not self._ready_event.is_set() and self._buffered_bytes >= self.prebuffer_bytes:
                                self._ready_event.set()
                            self._cond.notify_all()
                finally:
                    stderr_txt = ""
                    try:
                        if proc.stderr:
                            stderr_txt = proc.stderr.read().decode("utf-8", errors="ignore")[:300]
                    except Exception:
                        pass
                    self._terminate_proc()

                if self._stop_event.is_set():
                    break

                if got_bytes_this_run == 0 and not compat and ("unrecognized option" in stderr_txt.lower() or "option not found" in stderr_txt.lower()):
                    compat = True
                    continue

                if got_bytes_this_run > 16384:
                    restarts = 0
                else:
                    restarts += 1

                if restarts >= 5:
                    self._fatal_error = stderr_txt.strip() or "اتصال به استریم رادیو مکرراً قطع شد."
                    self._ready_event.set()
                    break

                # اگر قبل از قطع کوتاه حداقل داده داشتیم، آماده شدن را اعلام کن تا مصرف‌کننده گیر نکند
                if self._total_produced >= 8192 and not self._ready_event.is_set():
                    self._ready_event.set()

                self._stop_event.wait(timeout=min(3.0, 0.5 * restarts + 0.3))
        finally:
            self._terminate_proc()
            self._ready_event.set()
            with self._cond:
                self._cond.notify_all()

    def iter_chunks(self):
        """ارسال پیوسته بایت‌های صوتی از بافر حافظه‌ای به سرویس‌دهنده HTTP محلی."""
        while True:
            with self._cond:
                while not self._chunks and not self._stop_event.is_set():
                    if not self._thread.is_alive():
                        return
                    self._cond.wait(timeout=0.5)
                if self._chunks:
                    chunk = self._chunks.popleft()
                    self._buffered_bytes -= len(chunk)
                    self._cond.notify_all()
                else:
                    return
            yield chunk

    def stop(self):
        self._stop_event.set()
        self._terminate_proc()
        self._ready_event.set()
        with self._cond:
            self._chunks.clear()
            self._buffered_bytes = 0
            self._cond.notify_all()


def start_radio_ffmpeg_relay(stream_url, fifo_path, volume=100, bass=0, treble=0, bitrate=None):
    """سازگاری عقب‌رو؛ استفاده داخلی جایگزین‌شده با RadioRelayStream."""
    if not shutil.which("ffmpeg"):
        raise RuntimeError("برنامه ffmpeg روی سرور نصب نیست.")
    cmd = _build_radio_ffmpeg_cmd(stream_url, fifo_path, volume=volume, bass=bass, treble=treble, bitrate=bitrate, fmt="mp3")
    return subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def capture_radio_buffer(stream_url, dest_mp3, seconds=None, volume=100, bass=0, treble=0, bitrate=None):
    """ضبط سریع و اتمیک قطعه زنده از استریم رادیو با سقف زمانی قطعی و بیت‌ریت بهینه."""
    if not shutil.which("ffmpeg"):
        raise RuntimeError("برنامه ffmpeg روی این هاست نصب نیست؛ پخش بافرشده رادیو نیاز به ffmpeg دارد.")
    dur_sec = max(10, min(180, int(seconds or RADIO_START_BUFFER_SECONDS)))
    br = str(bitrate or RADIO_BITRATE)
    hard_timeout = dur_sec + 18

    try:
        return _run_ffmpeg_atomic(
            lambda out_f: _build_radio_ffmpeg_cmd(stream_url, out_f, volume=volume, bass=bass, treble=treble, bitrate=br, duration_sec=dur_sec, fmt=None, compat=False),
            dest_mp3,
            timeout=hard_timeout,
        )
    except RuntimeError as err:
        if "unrecognized option" in str(err).lower() or "option not found" in str(err).lower():
            return _run_ffmpeg_atomic(
                lambda out_f: _build_radio_ffmpeg_cmd(stream_url, out_f, volume=volume, bass=bass, treble=treble, bitrate=br, duration_sec=dur_sec, fmt=None, compat=True),
                dest_mp3,
                timeout=hard_timeout,
            )
        raise
