from concurrent.futures import ThreadPoolExecutor, TimeoutError as FuturesTimeoutError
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

IS_RAILWAY = bool(os.getenv("RAILWAY_ENVIRONMENT") or os.getenv("RAILWAY_PROJECT_ID") or os.getenv("RAILWAY_SERVICE_ID"))
DOWNLOAD_DIR = (
    os.getenv("DOWNLOAD_DIR", "").strip()
    or ("/tmp/yyrz_downloads" if IS_RAILWAY else "downloads")
)
os.makedirs(DOWNLOAD_DIR, exist_ok=True)
print(f"[AudioEngine] Loaded v2.23_studio_gfw_radio (dir={DOWNLOAD_DIR}, railway={IS_RAILWAY})", flush=True)

DEFAULT_AUDIO_BITRATE = os.getenv("AUDIO_BITRATE", "320k").strip() or "320k"
# پیش‌فرض خاموش تا همه آهنگ‌ها با 48kHz / 320k و بدون هدر VBR/ID3v2 یکدست و بدون خش شوند
FAST_MP3_PASSTHROUGH = os.getenv("FAST_MP3_PASSTHROUGH", "0").strip().lower() in ("1", "true", "yes")
PARSSOURCE_ONLY = os.getenv("PARSSOURCE_ONLY", "0").strip().lower() in ("1", "true", "yes")
# بهینه‌سازی اختصاصی Railway: 2 ترد برای تبدیل فایل و 1 ترد برای رادیو تا CPU دچار گلوگاه و قطع‌وصلی نشود
FFMPEG_THREADS = str(max(1, min(8, int(os.getenv("FFMPEG_THREADS", "2" if IS_RAILWAY else "4") or (2 if IS_RAILWAY else 4)))))
RADIO_FFMPEG_THREADS = str(max(1, min(4, int(os.getenv("RADIO_FFMPEG_THREADS", "1") or 1))))
MAX_CACHED_DOWNLOADS = max(2, int(os.getenv("MAX_CACHED_DOWNLOADS", "4" if IS_RAILWAY else "8") or 4))
COOKIES_FILE = ""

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

_RE_HTML_TAGS = re.compile(r"<[^>]+>")
_RE_MULTI_SPACE = re.compile(r"\s+")
_RE_DIRECT_AUDIO_EXT = re.compile(r"\.(?:mp3|m4a|ogg|opus|wav|flac|aac)(?:\?|$)", re.I)
_RE_IMAGE_EXT = re.compile(r"\.(?:jpg|jpeg|png|webp|gif|svg|ico)(?:\?|$)", re.I)

_CACHE_LOCK = threading.Lock()
_STATE_LOCK = threading.Lock()
_HARD_TIMEOUT_POOL = ThreadPoolExecutor(max_workers=max(2, min(6, int(os.getenv("DOWNLOAD_WORKERS", "2" if IS_RAILWAY else "4") or 2))), thread_name_prefix="audio_dl")

_GOOGLE_SEARCH_CACHE = {}
_RADIO_SEARCH_CACHE = {}
_RADIO_DEAD_URL_COOLDOWN = {}
_PARSSOURCE_SEARCH_CACHE = {}
_GFW_SEARCH_CACHE = {}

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
    s = re.sub(r"((?:api_key|apikey|key)=)[^&\s]+", r"\1***", str(url), flags=re.I)
    try:
        k = _get_gfw_music_search_key()
        if k:
            s = s.replace(k, "***").replace(urllib.parse.quote(k, safe=""), "***")
    except Exception:
        pass
    return s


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
            "-af", "aresample=48000:async=1:first_pts=0,highpass=f=22,alimiter=limit=0.95:attack=5:release=50",
            "-codec:a", "libmp3lame", "-b:a", br, "-compression_level", "4",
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


def build_radio_ffmpeg_filter(volume=100, bass=0, treble=0):
    """فیلتر صدای استودیویی رادیو زنده (320k / 48kHz استریو، شفاف، پرحجم و بدون کلیپینگ و خط‌وخش)."""
    vol = (max(1, min(200, float(volume))) / 100.0) * 0.95
    bass_db = (max(0, min(100, float(bass))) / 100.0) * 15.0
    treble_db = (max(0, min(100, float(treble))) / 100.0) * 15.0

    filters = ["aresample=48000:async=1:first_pts=0", "highpass=f=22", f"volume={vol:.3f}"]
    if bass_db > 0:
        filters.append(f"bass=g={bass_db:.1f}:f=95:w=0.6")
    if treble_db > 0:
        filters.append(f"treble=g={treble_db:.1f}:f=3200:w=0.6")
    filters.append("alimiter=limit=0.94:attack=5:release=60")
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
            "-codec:a", "libmp3lame", "-b:a", br, "-compression_level", "4",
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
            "-codec:a", "libmp3lame", "-b:a", br, "-compression_level", "4",
            "-ar", "48000", "-ac", "2", "-write_xing", "0", "-id3v2_version", "0",
            str(out_file),
        ]

    return _run_ffmpeg_atomic(_build, output_file, timeout=45)


# ==================== موتور اصلی جست‌وجو و استریم موزیک (GFwAPI + کاتالوگ سبک) ====================
GFW_API_BASE = os.getenv("GFW_API_BASE", "https://api.gfwdev.ir").strip().rstrip("/")
GFW_MUSIC_SEARCH_BASE = os.getenv("GFW_MUSIC_SEARCH_BASE", f"{GFW_API_BASE}/music/search").strip().rstrip("/")
GFW_MUSIC_STREAM_BASE = os.getenv("GFW_MUSIC_STREAM_BASE", f"{GFW_API_BASE}/music/stream").strip().rstrip("/")
DEFAULT_GFW_API_KEY = "7274123633:kjlAcOjGApOgfYVT@GFwAPIBOT"
GFW_TIMEOUT = float(os.getenv("GFW_TIMEOUT", "25") or 25)


def _get_gfw_music_search_key():
    return (
        os.getenv("GFW_MUSIC_SEARCH_API_KEY")
        or os.getenv("GFW_API_KEY")
        or DEFAULT_GFW_API_KEY
    ).strip()


def _is_gfw_url(url):
    low = str(url or "").lower()
    base_host = urllib.parse.urlparse(GFW_API_BASE).netloc.lower()
    return ("api.gfwdev.ir" in low) or (bool(base_host) and base_host in low)


def _get_gfw_headers(url="", extra=None):
    headers = {}
    if extra:
        headers.update(extra)
    api_key = _get_gfw_music_search_key()
    if api_key and (not url or _is_gfw_url(url)):
        headers["X-API-Key"] = api_key
    return headers


def _append_gfw_api_key(url):
    u = str(url or "").strip()
    api_key = _get_gfw_music_search_key()
    if not u or not api_key or not _is_gfw_url(u) or "api_key=" in u.lower():
        return u
    sep = "&" if "?" in u else "?"
    return f"{u}{sep}api_key={urllib.parse.quote(api_key, safe='')}"


def _resolve_gfw_url(raw_val):
    s = str(raw_val or "").strip()
    if not s:
        return ""
    if s.startswith(("http://", "https://")):
        return s
    if s.startswith("//"):
        return "https:" + s
    if s.startswith("/"):
        return urllib.parse.urljoin(GFW_API_BASE + "/", s.lstrip("/"))
    if s.startswith(("music/", "api/")):
        return urllib.parse.urljoin(GFW_API_BASE + "/", s)
    return ""


def _parse_duration_sec(dur_raw):
    if isinstance(dur_raw, (int, float)):
        return max(0, int(round(dur_raw)))
    s = str(dur_raw or "").strip()
    if not s:
        return 0
    if ":" in s:
        total = 0
        for part in s.split(":"):
            p = part.strip()
            if p.isdigit():
                total = total * 60 + int(p)
        return total
    try:
        return max(0, int(round(float(s))))
    except Exception:
        return 0


def _find_gfw_track_list(obj, depth=0):
    if depth > 4:
        return []
    if isinstance(obj, list):
        if any(isinstance(el, dict) for el in obj):
            return obj
        return []
    if isinstance(obj, dict):
        if any(k in obj for k in ("track_id", "stream_url", "download_url", "audio_url", "mp3_url")) and any(k in obj for k in ("title", "name", "track", "file_name")):
            return [obj]
        if isinstance(obj.get("track"), dict):
            return [obj["track"]]
        for k in ("results", "data", "items", "tracks", "songs", "musics", "music", "result", "response", "search", "list"):
            if k in obj:
                found = _find_gfw_track_list(obj[k], depth + 1)
                if found:
                    return found
        for v in obj.values():
            if isinstance(v, (list, dict)):
                found = _find_gfw_track_list(v, depth + 1)
                if found:
                    return found
    return []


def _parse_gfw_items(data, query=""):
    items = _find_gfw_track_list(data)
    results = []
    seen = set()

    for item in items:
        if not isinstance(item, dict):
            continue

        title = str(
            item.get("title") or item.get("name") or item.get("song")
            or item.get("track") or item.get("file_name") or item.get("filename")
            or item.get("عنوان") or ""
        ).strip()
        artist = item.get("artist") or item.get("performer") or item.get("singer") or item.get("author") or item.get("خواننده") or ""
        if isinstance(artist, dict):
            artist = artist.get("name") or artist.get("title") or ""
        elif isinstance(artist, list):
            artist = " & ".join(str(a.get("name") if isinstance(a, dict) else a).strip() for a in artist if a)
        artist = str(artist).strip()

        if artist and title and artist.lower() not in title.lower():
            full_title = f"{artist} - {title}".strip(" -")
        else:
            full_title = title or artist or (query or "").strip()

        cover_url = ""
        for ck in ("cover", "thumbnail", "thumb", "image", "artwork", "photo"):
            cv = _resolve_gfw_url(item.get(ck))
            if cv:
                cover_url = cv
                break

        raw_track_id = (
            item.get("track_id") or item.get("stream_id") or item.get("file_id")
            or item.get("audio_id") or item.get("music_id") or item.get("id")
        )
        track_id = ""
        if raw_track_id is not None and not isinstance(raw_track_id, (dict, list, bool)):
            track_id = str(raw_track_id).strip()

        urls = []
        for uk in ("stream_url", "download_url", "audio_url", "mp3_url", "direct_url", "direct_link", "stream", "download", "url", "link", "file"):
            u = _resolve_gfw_url(item.get(uk))
            if u and u != cover_url and not _RE_IMAGE_EXT.search(u.lower()) and u not in urls:
                urls.append(u)

        if track_id:
            stream_ep = f"{GFW_MUSIC_STREAM_BASE}/{urllib.parse.quote(track_id, safe='')}"
            if stream_ep not in urls:
                urls.append(stream_ep)

        if not urls:
            continue

        primary_url = urls[0]
        dedup_key = track_id or primary_url
        if dedup_key in seen:
            continue
        seen.add(dedup_key)

        duration = _parse_duration_sec(item.get("duration") or item.get("length") or item.get("time") or 0)
        qualities = []
        q_raw = item.get("quality") or item.get("bitrate")
        if q_raw:
            q_str = str(q_raw).strip()
            qualities.append(q_str if q_str.lower().endswith("k") else f"{q_str}k" if q_str.isdigit() else q_str)

        site_name = str(item.get("channel") or item.get("site") or "GFwAPI").strip() or "GFwAPI"

        results.append({
            "id": len(results) + 1,
            "title": full_title,
            "artist": artist,
            "track_title": title or full_title,
            "track_id": track_id,
            "url": primary_url,
            "alt_urls": urls[1:],
            "qualities": qualities,
            "page_url": "",
            "cover": cover_url,
            "site": site_name,
            "duration": duration,
            "source": "GFw Music",
        })

    return results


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


def _search_gfw_music_all(query):
    clean_q = (query or "").strip()
    if not clean_q:
        return []
    api_key = _get_gfw_music_search_key()
    if not api_key:
        return []

    cache_key = clean_q.lower()
    cached = _cache_get(_GFW_SEARCH_CACHE, cache_key)
    if cached is not None:
        return [dict(x) for x in cached]

    qs = urllib.parse.urlencode({"q": clean_q, "api_key": api_key})
    ep = f"{GFW_MUSIC_SEARCH_BASE}?{qs}"
    data = _http_get_json(
        ep,
        headers={"X-API-Key": api_key},
        timeout=GFW_TIMEOUT,
        retries=1,
    )
    results = _parse_gfw_items(data, query=clean_q)
    if results:
        print(f"[GFwAPI] OK: {len(results)} results for '{clean_q}'", flush=True)
        _cache_set(_GFW_SEARCH_CACHE, cache_key, [dict(x) for x in results], ttl=600)
    else:
        raw_keys = list(data.keys())[:8] if isinstance(data, dict) else [type(data).__name__]
        print(f"[GFwAPI] 0 parsed results for '{clean_q}' (raw_keys={raw_keys})", flush=True)
    return results


def search_gfw_music(query, max_results=10, page=1, limit=None):
    """جست‌وجوی آنلاین موزیک با GFwAPI به همراه کش و صفحه‌بندی."""
    clean_q = (query or "").strip()
    if not clean_q:
        return []
    eff_limit = max(1, min(30, int(limit if limit is not None else max_results)))
    eff_page = max(1, int(page or 1))
    try:
        all_items = _search_gfw_music_all(clean_q)
    except Exception as e:
        print(f"[GFwAPI] search failed: {_mask_secret_url(e)}", flush=True)
        return []

    start = (eff_page - 1) * eff_limit
    page_items = [dict(x) for x in all_items[start : start + eff_limit]]
    for idx, it in enumerate(page_items, 1):
        it["id"] = idx
    return page_items


def download_gfw_item(item, out_path=None, timeout_sec=38):
    """دانلود و آماده‌سازی استریم صوتی یک آیتم GFwAPI (پشتیبانی از X-API-Key و Range)."""
    if not isinstance(item, dict):
        raise RuntimeError("آیتم GFwAPI معتبر نیست.")
    title = (item.get("title") or "Music").strip()
    duration = int(item.get("duration") or 0)
    track_id = str(item.get("track_id") or "").strip()
    site_name = (item.get("site") or "GFwAPI").strip()
    started = time.monotonic()

    def _rem():
        return max(0.0, float(timeout_sec) - (time.monotonic() - started))

    urls_to_try = []
    for raw_u in ([item.get("url")] + list(item.get("alt_urls") or [])):
        u = _resolve_gfw_url(raw_u)
        if u and u not in urls_to_try:
            urls_to_try.append(u)
    if track_id:
        stream_ep = f"{GFW_MUSIC_STREAM_BASE}/{urllib.parse.quote(track_id, safe='')}"
        if stream_ep not in urls_to_try:
            urls_to_try.append(stream_ep)

    if not urls_to_try:
        raise RuntimeError("لینک استریم صوتی در پاسخ GFwAPI یافت نشد.")

    last_err = None
    for dl_url in urls_to_try:
        rem = _rem()
        if rem < 4.0:
            break
        safe_id = _stable_id(track_id or dl_url)
        raw_file = os.path.join(DOWNLOAD_DIR, f"gfw_m_{safe_id}.raw")
        dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"gfw_m_{safe_id}_ready.mp3")
        if os.path.exists(dest_mp3) and os.path.getsize(dest_mp3) > 10240:
            dur = get_audio_duration(dest_mp3)
            if dur > 0:
                return {
                    "title": str(title), "file": dest_mp3, "url": dl_url,
                    "duration": duration or dur, "source": "GFw Music (Cache)",
                    "cover": item.get("cover") or "", "site": site_name,
                }

        attempts_urls = [dl_url]
        with_q_key = _append_gfw_api_key(dl_url)
        if with_q_key and with_q_key != dl_url:
            attempts_urls.append(with_q_key)

        for try_url in attempts_urls:
            rem_now = _rem()
            if rem_now < 4.0:
                break
            headers = _get_gfw_headers(try_url)
            try:
                if _download_binary(
                    try_url,
                    raw_file,
                    headers=headers,
                    timeout=min(20, max(8, int(rem_now))),
                    retries=1,
                    max_total_seconds=max(12, int(rem_now)),
                ):
                    mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
                    cleanup_downloads(keep_paths=[mp3_path])
                    return {
                        "title": str(title), "file": mp3_path, "url": dl_url,
                        "duration": duration or get_audio_duration(mp3_path),
                        "source": "GFw Music",
                        "cover": item.get("cover") or "", "site": site_name,
                    }
            except Exception as e:
                last_err = e
                err_txt = str(e)
                print(f"[GFwAPI DL] Failed ({_mask_secret_url(try_url)}): {_mask_secret_url(err_txt)}", flush=True)
                if not any(code in err_txt for code in ("401", "403", "Unauthorized", "Forbidden")):
                    break
            finally:
                _safe_remove(raw_file, keep_path=dest_mp3)

    raise RuntimeError(_mask_secret_url(last_err or "دانلود فایل صوتی از GFwAPI ناموفق بود."))


def download_via_gfw_music(query_or_url, out_path=None, timeout_sec=38):
    """جست‌وجو و دانلود مستقیم موزیک از GFwAPI (پشتیبانی از لینک استریم و نام آهنگ)."""
    target = (query_or_url or "").strip()
    if not target:
        raise RuntimeError("نام آهنگ یا لینک خالی است.")
    if target.startswith(("http://", "https://")) and _is_gfw_url(target):
        return download_gfw_item({"title": "GFw Music", "url": target}, out_path=out_path, timeout_sec=timeout_sec)

    results = search_gfw_music(target, max_results=5, page=1)
    if not results:
        raise RuntimeError(f"نتیجه‌ای برای «{target}» در وب‌سرویس GFwAPI پیدا نشد.")

    started = time.monotonic()
    last_err = None
    for item in results:
        rem = float(timeout_sec) - (time.monotonic() - started)
        if rem < 6.0:
            break
        try:
            return download_gfw_item(item, out_path=out_path, timeout_sec=min(24, max(10, int(rem))))
        except Exception as e:
            last_err = e
    raise RuntimeError(_mask_secret_url(last_err or "دانلود فایل صوتی از GFwAPI ناموفق بود."))


# ==================== جست‌وجو و دانلود (بدون یوتیوب - مبتنی بر GFwAPI) ====================
def search_youtube_music(query, max_results=5):
    """مسیر یوتیوب حذف شده است؛ برای سازگاری با دستورات قدیمی مستقیم به GFwAPI هدایت می‌شود."""
    return search_gfw_music(query, max_results=max_results, page=1)


def google_search_music(query, max_results=5):
    """جست‌وجوی عمومی بدون یوتیوب (اولویت انحصاری GFwAPI)."""
    return search_gfw_music(query, max_results=max_results, page=1)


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
    proxy_url="",
    timeout_sec=20,
    allow_playlist=False,
    ignore_errors=False,
    max_downloads=None,
    match_filter=None,
):
    """اجرای yt-dlp در پراسس جداگانه فقط برای SoundCloud (مسیر یوتیوب به‌طور کامل مسدود است)."""
    t_low = str(target or "").lower()
    if any(k in t_low for k in ("youtube.com", "youtu.be", "ytsearch")):
        raise RuntimeError("مسیر یوتیوب در این نسخه به‌طور کامل غیرفعال شده است.")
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
    if proxy_url:
        cmd += ["--proxy", proxy_url]
    cmd.append(target)

    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout_sec)
    except subprocess.TimeoutExpired:
        _cleanup_prefix_files(out_prefix)
        raise TimeoutError(f"مهلت دانلود ({timeout_sec}s) تمام شد.")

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
    """مسیر دانلود از یوتیوب به‌طور کامل غیرفعال شده است."""
    raise RuntimeError("مسیر دانلود از یوتیوب غیرفعال شده است؛ لطفاً نام آهنگ را جست‌وجو کنید.")


def download_via_pytubefix(query_or_url, out_path=None):
    """مسیر دانلود از یوتیوب (pytubefix) به‌طور کامل غیرفعال شده است."""
    raise RuntimeError("مسیر دانلود از یوتیوب غیرفعال شده است؛ لطفاً نام آهنگ را جست‌وجو کنید.")


def download_parssource_item(item, out_path=None, timeout_sec=38):
    """دانلود یک نتیجه جست‌وجو (جایگزین‌شده با GFwAPI + پشتیبانی از لینک‌های مستقیم صوتی)."""
    if not isinstance(item, dict):
        raise RuntimeError("آیتم انتخاب‌شده معتبر نیست.")

    url_val = str(item.get("url") or "").strip()
    if (
        item.get("source") == "GFw Music"
        or item.get("site") == "GFwAPI"
        or item.get("track_id")
        or _is_gfw_url(url_val)
    ):
        return download_gfw_item(item, out_path=out_path, timeout_sec=timeout_sec)

    title = (item.get("title") or "Music").strip()
    duration = int(item.get("duration") or 0)
    page_url = (item.get("page_url") or "").strip()
    site_name = (item.get("site") or "Direct").strip()
    started = time.monotonic()

    def _rem():
        return max(0.0, float(timeout_sec) - (time.monotonic() - started))

    urls_to_try = []
    for u in ([url_val] + list(item.get("alt_urls") or [])):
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
        if rem < 4.0:
            break
        safe_id = _stable_id(dl_url)
        raw_file = os.path.join(DOWNLOAD_DIR, f"dl_{safe_id}.raw")
        dest_mp3 = out_path or os.path.join(DOWNLOAD_DIR, f"dl_{safe_id}_ready.mp3")
        if os.path.exists(dest_mp3) and os.path.getsize(dest_mp3) > 10240:
            dur = get_audio_duration(dest_mp3)
            if dur > 0:
                return {
                    "title": str(title), "file": dest_mp3, "url": dl_url,
                    "duration": duration or dur, "source": f"{site_name} (Cache)",
                    "cover": item.get("cover") or "", "site": site_name,
                }
        headers = _get_gfw_headers(dl_url, extra=({"Referer": page_url} if page_url else None))
        try:
            if _download_binary(
                dl_url, raw_file, headers=headers,
                timeout=min(15, max(6, int(rem))),
                retries=1, max_total_seconds=max(10, int(rem)),
            ):
                mp3_path = convert_video_to_mp3(raw_file, dest_mp3)
                cleanup_downloads(keep_paths=[mp3_path])
                return {
                    "title": str(title), "file": mp3_path, "url": dl_url,
                    "duration": duration or get_audio_duration(mp3_path),
                    "source": site_name,
                    "cover": item.get("cover") or "", "site": site_name,
                }
        except Exception as e:
            last_err = e
        finally:
            _safe_remove(raw_file, keep_path=dest_mp3)

    raise RuntimeError(_mask_secret_url(last_err or "دانلود فایل صوتی ناموفق بود."))


def download_via_parssource(query, out_path=None, timeout_sec=38):
    """جایگزین‌شده با موتور GFwAPI برای سازگاری کامل با توابع قبلی."""
    return download_via_gfw_music(query, out_path=out_path, timeout_sec=timeout_sec)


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


def download_audio(query_or_url, out_path=None, fallback_query=None, max_total_seconds=42, skip_parssource=False):
    """دانلود سریع و هوشمند با سقف زمانی واقعی بدون هیچ‌گونه مسیر یا سوییچ به یوتیوب."""
    target = (query_or_url or "").strip()
    if not target:
        raise RuntimeError("نام آهنگ یا لینک خالی است.")

    t_start = time.monotonic()

    def _remaining():
        return max(0.0, float(max_total_seconds) - (time.monotonic() - t_start))

    low = target.lower()

    if "open.spotify.com/" in low or "spotify.link/" in low:
        return download_spotify_audio(target, out_path=out_path)

    if "soundcloud.com/" in low or "on.soundcloud.com/" in low:
        try:
            return download_via_soundcloud_ytdlp(target, out_path=out_path, timeout_sec=min(24, max(10, int(_remaining()))))
        except Exception as sc_err:
            if _is_drm_error(sc_err):
                if fallback_query:
                    return download_audio(fallback_query, out_path=out_path, max_total_seconds=max(15, int(_remaining())))
                raise RuntimeError("این ترک در ساندکلود دارای قفل DRM است و قابل دریافت نیست؛ لطفاً نام آهنگ را با «پخش نام آهنگ» ارسال کنید.") from sc_err
            raise

    if low.startswith(("http://", "https://")) and _is_gfw_url(low):
        return download_via_gfw_music(target, out_path=out_path, timeout_sec=max(15, int(_remaining())))

    if low.startswith(("http://", "https://")) and _RE_DIRECT_AUDIO_EXT.search(low):
        return download_from_google_result(target, title=fallback_query or "", query=fallback_query or "", out_path=out_path)

    if "youtube.com/" in low or "youtu.be/" in low:
        raise RuntimeError("پخش و دانلود از یوتیوب غیرفعال شده است؛ لطفاً نام آهنگ را ارسال کنید.")

    errors = []
    if _get_gfw_music_search_key() and _remaining() >= 8:
        try:
            gfw_budget = int(_remaining()) if PARSSOURCE_ONLY else min(32, int(_remaining()))
            return download_via_gfw_music(target, out_path=out_path, timeout_sec=gfw_budget)
        except Exception as e:
            print(f"[GFwAPI] fallback from '{target}': {_mask_secret_url(e)}", flush=True)
            errors.append(f"GFwAPI: {_mask_secret_url(e)}")
            if PARSSOURCE_ONLY:
                raise RuntimeError(f"دانلود از وب‌سرویس GFwAPI ناموفق بود: {_mask_secret_url(e)}") from e

    if _remaining() >= 8:
        try:
            return download_via_soundcloud_ytdlp(target, out_path=out_path, timeout_sec=min(18, max(8, int(_remaining() * 0.8))))
        except Exception as e:
            errors.append(f"SoundCloud: {e}")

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
    """دانلود فایل صوتی مستقیم یا ارجاع هوشمند به اسپاتیفای/ساندکلود (بدون یوتیوب)."""
    target_url = (url or "").strip()
    low = target_url.lower()
    if not target_url.startswith(("https://", "http://")):
        raise RuntimeError("لینک نتیجه معتبر نیست.")
    if "youtube.com/" in low or "youtu.be/" in low:
        raise RuntimeError("دانلود از یوتیوب غیرفعال شده است.")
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
    """پخش و دانلود اسپاتیفای از طریق GFwAPI / SoundCloud / Google (بدون یوتیوب)."""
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
    else:
        display_title = target
        for fn in (search_deezer_music, search_itunes_music):
            items = fn(target, max_results=1)
            if items and items[0].get("title"):
                display_title = items[0]["title"].strip()
                expected_dur = int(items[0].get("duration") or 0)
                break

    errors = []
    if _get_gfw_music_search_key():
        for gfw_q in list(dict.fromkeys([display_title, target])):
            try:
                res = download_via_gfw_music(gfw_q, out_path=out_path, timeout_sec=24)
                res.update({
                    "title": display_title or res.get("title") or target,
                    "url": spotify_url or res.get("url") or "",
                    "duration": int(res.get("duration") or expected_dur or 0) or get_audio_duration(res.get("file")),
                    "source": "Spotify",
                })
                return res
            except Exception as e:
                errors.append(f"GFwAPI: {_mask_secret_url(e)}")

    if not PARSSOURCE_ONLY:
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

    if (not PARSSOURCE_ONLY) and (os.getenv("GOOGLE_API_KEY") or "").strip() and (os.getenv("GOOGLE_CSE_ID") or "").strip():
        try:
            g_res = search_google_web_music(display_title, max_results=4)
            if g_res:
                res = download_first_from_google_results(g_res, query=display_title, out_path=out_path)
                res.update({"title": display_title or res.get("title") or target, "url": spotify_url, "source": "Spotify"})
                return res
        except Exception as e:
            errors.append(f"Google: {e}")

    raise RuntimeError(f"دانلود «{display_title}» از اسپاتیفای ناموفق بود: " + " | ".join(errors[:2]))


# ==================== لایه سازگاری سرچ، تست و 8D (متصل به GFwAPI) ====================
PARSSOURCE_SMUSIC_API = GFW_MUSIC_SEARCH_BASE
PARSSOURCE_8D_API = ""
PARSSOURCE_TIMEOUT = GFW_TIMEOUT

_PARSSOURCE_PAGE_KEYS = ("page_url", "page", "post_url", "web_url", "source_url", "article_url")
_PARSSOURCE_IGNORE_URL_KEYS = ("cover", "image", "thumbnail", "thumb", "artwork", "photo", "avatar", "icon")


def _parssource_ok():
    return bool(_get_gfw_music_search_key())


def search_parssource_music(query, limit=10, page=1, max_results=None):
    """جایگزین‌شده با GFwAPI (پشتیبانی کامل از limit، page و سازگاری با تمام دستورات main.py)."""
    eff_limit = max(1, min(30, int(max_results if max_results is not None else limit)))
    return search_gfw_music(query, max_results=eff_limit, page=page)


def test_gfw_api(query="محسن چاوشی"):
    """تست زنده اتصال به وب‌سرویس GFwAPI (api.gfwdev.ir/music/search)."""
    t0 = time.monotonic()
    clean_q = (query or "محسن چاوشی").strip()
    api_key = _get_gfw_music_search_key()
    if not api_key:
        return {"ok": False, "ms": 0, "error": "کلید لایسنس GFwAPI تنظیم نشده است."}
    qs = urllib.parse.urlencode({"q": clean_q, "api_key": api_key})
    ep = f"{GFW_MUSIC_SEARCH_BASE}?{qs}"
    try:
        raw = _http_get_json(ep, headers={"X-API-Key": api_key}, timeout=GFW_TIMEOUT, retries=1)
        ms = int((time.monotonic() - t0) * 1000)
        parsed = _parse_gfw_items(raw, query=clean_q)
        keys = list(raw.keys())[:8] if isinstance(raw, dict) else [type(raw).__name__]
        first = parsed[0] if parsed else None
        return {
            "ok": True,
            "ms": ms,
            "count": len(parsed),
            "raw_keys": keys,
            "first_title": first.get("title") if first else "",
            "first_site": (first.get("site") if first else "") or "GFwAPI",
            "first_qualities": first.get("qualities") if first else [],
            "first_has_mp3": bool(first and first.get("url")),
        }
    except Exception as e:
        return {"ok": False, "ms": int((time.monotonic() - t0) * 1000), "error": _mask_secret_url(e)}


def test_parssource_api(query="محسن چاوشی"):
    """تست زنده وب‌سرویس (جایگزین‌شده با GFwAPI برای دستور «تست سرچ»)."""
    return test_gfw_api(query=query)


def search_8d_music(query, limit=8, page=1):
    """جست‌وجوی آهنگ برای پخش هشت‌بعدی با موتور GFwAPI و پشتیبانی از صفحه‌بندی."""
    target = (query or "").strip()
    if not target:
        return []
    res = search_gfw_music(target, max_results=limit, page=page)
    for it in res:
        it["is_8d"] = True
    return res


def download_8d_audio(query_or_url, out_path=None, fallback_query=None, alt_urls=None, page_url=""):
    """آماده‌سازی نسخه 8D استودیویی با دریافت فایل از GFwAPI و اعمال افکت 8D با FFmpeg."""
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
    else:
        sm = search_gfw_music(target, max_results=3, page=1)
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

    src_file = ""
    for u in candidate_urls:
        if not (_RE_DIRECT_AUDIO_EXT.search(u.lower()) or _is_gfw_url(u)):
            continue
        sid = _stable_id(u)
        raw_file = os.path.join(DOWNLOAD_DIR, f"sm_raw_{sid}.mp3")
        extra_hdr = {"Referer": eff_page_url} if eff_page_url else None
        headers = _get_gfw_headers(u, extra=extra_hdr)
        try:
            if _download_binary(u, raw_file, headers=headers, timeout=18, retries=1, max_total_seconds=35):
                src_file = raw_file
                src_url = u
                break
        except Exception:
            _safe_remove(raw_file)
            if _is_gfw_url(u):
                try:
                    u_key = _append_gfw_api_key(u)
                    if u_key != u and _download_binary(u_key, raw_file, headers=headers, timeout=18, retries=1, max_total_seconds=35):
                        src_file = raw_file
                        src_url = u
                        break
                except Exception:
                    _safe_remove(raw_file)

    if not src_file:
        dl_term = fallback_query if (target.startswith(("http://", "https://")) and fallback_query) else (target or fallback_query)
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
RADIO_BITRATE = os.getenv("RADIO_BITRATE", "320k").strip() or "320k"
RADIO_PREBUFFER_KB = max(64, min(768, int(os.getenv("RADIO_PREBUFFER_KB", "256") or 256)))
RADIO_START_BUFFER_SECONDS = max(15, min(60, int(os.getenv("RADIO_START_BUFFER_SECONDS", "22") or 22)))
RADIO_BUFFER_SECONDS = max(15, min(120, int(os.getenv("RADIO_BUFFER_SECONDS", "30") or 30)))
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


# ==================== کاتالوگ شبکه‌های رادیویی سازگار با آی‌پی Railway (۱۷ شبکه سراسری) ====================
IRIB_RADIO_CATALOG = (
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
)

# ==================== کاتالوگ دائمی ۲۰ ایستگاه موزیک فارسی (ثابت در سورس و مقاوم در برابر ری‌دیپلوی) ====================
NEDXCO_RADIO_CATALOG = (
    {"id": 18, "title": "رادیو هایده", "url": "https://radio.nedxco.ir:8443/hayedeh.mp3", "genre": "موزیک فارسی 🎵", "aliases": ("هایده", "hayedeh", "radio hayedeh")},
    {"id": 19, "title": "رادیو سپهر خلسه", "url": "https://radio.nedxco.ir:8443/sepehrkhalse.mp3", "genre": "رپ فارسی 🎤", "aliases": ("سپهر خلسه", "خلسه", "sepehr khalse", "khalse", "sepehrkhalse")},
    {"id": 20, "title": "رادیو سامی لون", "url": "https://radio.nedxco.ir:8443/samilone.mp3", "genre": "رپ فارسی 🎤", "aliases": ("سامی لون", "سمی لون", "سامی لوان", "sami low", "samilone")},
    {"id": 21, "title": "رادیو کچی بیتز", "url": "https://radio.nedxco.ir:8443/catchybeatz.mp3", "genre": "رپ فارسی 🎤", "aliases": ("کچی بیتز", "کچی", "catchybeatz", "catchy beatz")},
    {"id": 22, "title": "رادیو حسام تیم", "url": "https://radio.nedxco.ir:8443/hesamtiem.mp3", "genre": "رپ فارسی 🎤", "aliases": ("حسام تیم", "hesam tiem", "hesamtiem")},
    {"id": 23, "title": "رادیو شایان یو", "url": "https://radio.nedxco.ir:8443/shayanyo.mp3", "genre": "رپ فارسی 🎤", "aliases": ("شایان یو", "shayanyo", "shayan yo")},
    {"id": 24, "title": "رادیو رضا پیشرو", "url": "https://radio.nedxco.ir:8443/rezapishro.mp3", "genre": "رپ فارسی 🎤", "aliases": ("رضا پیشرو", "پیشرو", "reza pishro", "pishro", "rezapishro")},
    {"id": 25, "title": "رادیو بیگ شگی", "url": "https://radio.nedxco.ir:8443/bigshaggy.mp3", "genre": "رپ فارسی 🎤", "aliases": ("بیگ شگی", "شگی", "big shaggy", "bigshaggy")},
    {"id": 26, "title": "رادیو مهیار", "url": "https://radio.nedxco.ir:8443/Mahyar.mp3", "genre": "رپ فارسی 🎤", "aliases": ("مهیار", "mahyar", "radio mahyar")},
    {"id": 27, "title": "رادیو گاد پوری", "url": "https://radio.nedxco.ir:8443/GodPoori.mp3", "genre": "رپ فارسی 🎤", "aliases": ("گاد پوری", "پوری", "godpoori", "god poori", "poori")},
    {"id": 28, "title": "رادیو تی ام بکس", "url": "https://radio.nedxco.ir:8443/TmBax.mp3", "genre": "پاپ / هیپ‌هاپ 🎵", "aliases": ("تی ام بکس", "تی‌ام بکس", "tmbax", "tm bax")},
    {"id": 29, "title": "رادیو هیپاپولوژیست", "url": "https://radio.nedxco.ir:8443/hipapologist.mp3", "genre": "رپ فارسی 🎤", "aliases": ("هیپاپولوژیست", "هیپ هاپولوژیست", "hipapologist", "hiphopologist")},
    {"id": 30, "title": "رادیو آهنگ‌های قدیمی", "url": "https://radio.nedxco.ir:8443/old.mp3", "genre": "قدیمی / نوستالژی 📻", "aliases": ("آهنگ های قدیمی", "آهنگ‌های قدیمی", "قدیمی", "نوستالژی", "old", "radio old")},
    {"id": 31, "title": "رادیو رپ", "url": "https://radio.nedxco.ir:8443/Rap.mp3", "genre": "رپ فارسی 🎤", "aliases": ("رپ", "رپ فارسی", "rap", "radio rap")},
    {"id": 32, "title": "رادیو اصل رپ", "url": "https://radio.nedxco.ir:8443/aslerap.mp3", "genre": "رپ فارسی 🎤", "aliases": ("اصل رپ", "aslerap", "asl rap")},
    {"id": 33, "title": "رادیو پوریا پوتک", "url": "https://radio.nedxco.ir:8443/Pouria-Putak.mp3", "genre": "رپ فارسی 🎤", "aliases": ("پوریا پوتک", "پوتک", "pouria putak", "putak", "pouriaputak")},
    {"id": 34, "title": "رادیو امیر تتلو", "url": "https://radio.nedxco.ir:8443/amirtataloo.mp3", "genre": "موزیک فارسی 🎵", "aliases": ("امیر تتلو", "تتلو", "amir tataloo", "tataloo", "amirtataloo")},
    {"id": 39, "title": "رادیو مافا", "url": "https://radio.nedxco.ir:8443/amirtataloo.mp3", "genre": "موزیک فارسی 🎵", "aliases": ("مافا", "radio mafa", "mafa")},
    {"id": 35, "title": "رادیو فاما ریمیکس", "url": "https://radio.nedxco.ir:8443/Fama-Remix.mp3", "genre": "ریمیکس 🎧", "aliases": ("فاما ریمیکس", "فاما", "fama remix", "fama")},
    {"id": 36, "title": "رادیو رپ ریمیکس", "url": "https://radio.nedxco.ir:8443/Rap-Remix.mp3", "genre": "ریمیکس رپ 🎧", "aliases": ("رپ ریمیکس", "ریمیکس رپ", "rap remix")},
    {"id": 37, "title": "رادیو دپ", "url": "https://radio.nedxco.ir:8443/Dep.mp3", "genre": "دپ / احساسی 🎵", "aliases": ("دپ", "غمگین", "dep", "radio dep")},
    {"id": 38, "title": "رادیو پاپ", "url": "https://radio.nedxco.ir:8443/pop.mp3", "genre": "پاپ 🎵", "aliases": ("پاپ", "pop", "radio pop")},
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

    if category == "intl":
        return [dict(x) for x in get_builtin_radio_stations(custom_stations=None)]

    for item in (IRIB_RADIO_CATALOG if category != "music" else ()):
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

    if category in ("all", "music"):
        matched_urls = {r.get("url") for r in results if r.get("url")}
        next_id = len(IRIB_RADIO_CATALOG) + 1
        for item in NEDXCO_RADIO_CATALOG:
            norm_title = _norm_fa_radio(item["title"])
            direct_url = custom_override.get(norm_title) or ""
            if norm_title in custom_override:
                matched_custom_norms.add(norm_title)
            if not direct_url:
                for al in item.get("aliases", ()):
                    na = _norm_fa_radio(al)
                    if na in custom_override:
                        direct_url = custom_override[na]
                        matched_custom_norms.add(na)
                        break
            final_url = direct_url or item["url"]
            matched_urls.add(final_url)
            matched_urls.add(item["url"])
            results.append({
                "id": next_id,
                "title": item["title"],
                "aliases": item.get("aliases", ()),
                "url": final_url,
                "duration": 0,
                "source": "Radio",
                "is_radio": True,
                "is_irib": False,
                "genre": item.get("genre") or "موزیک فارسی 🎵",
                "country": "Iran",
                "bitrate": 256,
            })
            next_id += 1

        for norm_n, name, url in extra_custom:
            if norm_n in matched_custom_norms or url in matched_urls:
                continue
            matched_urls.add(url)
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

    for st in NEDXCO_RADIO_CATALOG:
        if len(results) >= int(max_results):
            break
        url = _sanitize_http_url(st.get("url") or "")
        if url and url not in seen and not is_radio_url_dead(url):
            seen.add(url)
            results.append({
                "id": len(results) + 1,
                "title": st["title"],
                "url": url,
                "duration": 0,
                "source": "Radio",
                "is_radio": True,
                "genre": st.get("genre") or "موزیک فارسی 🎵",
                "country": "Iran",
                "bitrate": 256,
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
    """ساخت دستور FFmpeg استودیویی و ضد خط‌وخش برای استریم زنده رادیو (هم‌کیفیت با آهنگ و کم‌فشار روی Railway)."""
    af = build_radio_ffmpeg_filter(volume=volume, bass=bass, treble=treble)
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
            "-reconnect_on_network_error", "1",
            "-reconnect_on_http_error", "4xx,5xx",
            "-reconnect_delay_max", "5",
            "-rw_timeout", "15000000",
            "-fflags", "+discardcorrupt",
            "-probesize", "131072" if is_hls else "65536",
            "-analyzeduration", "2000000" if is_hls else "1000000",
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
        "-b:a", br,
        "-compression_level", "5",
        "-ar", "48000", "-ac", "2",
        "-write_xing", "0", "-id3v2_version", "0",
    ]
    if fmt:
        cmd += ["-f", fmt]
    cmd.append(str(out_target))
    return cmd


class RadioRelayStream:
    """رله زنده محلی با بافر حافظه‌ای ضدقطع (Jitter Buffer)، تخلیه ایمن stderr و اتصال مجدد خودکار برای Railway."""

    def __init__(self, stream_url, volume=100, bass=0, treble=0, bitrate=None, prebuffer_bytes=None, max_buffer_bytes=1572864):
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
        self._reconnects = 0
        self._stop_event = threading.Event()
        self._ready_event = threading.Event()
        self._fatal_error = None
        self._proc = None
        self._thread = threading.Thread(target=self._producer_loop, name="radio_relay", daemon=True)

    @property
    def is_alive(self):
        return (not self._stop_event.is_set()) and self._thread.is_alive()

    @property
    def buffered_kb(self):
        with self._lock:
            return int(self._buffered_bytes // 1024)

    @property
    def reconnect_count(self):
        return self._reconnects

    def start(self, wait_timeout=14.0):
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
                    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=32768)
                except Exception as exc:
                    self._fatal_error = f"خطا در اجرای FFmpeg: {exc}"
                    self._ready_event.set()
                    break

                self._proc = proc
                stderr_tail = deque(maxlen=6)

                def _drain_stderr(pipe, tail_buf):
                    try:
                        for raw_ln in iter(pipe.readline, b""):
                            txt = raw_ln.decode("utf-8", errors="ignore").strip()
                            if txt:
                                tail_buf.append(txt[:200])
                    except Exception:
                        pass

                err_t = threading.Thread(target=_drain_stderr, args=(proc.stderr, stderr_tail), daemon=True)
                err_t.start()

                got_bytes_this_run = 0
                try:
                    while not self._stop_event.is_set():
                        data = proc.stdout.read(16384)
                        if not data:
                            break
                        got_bytes_this_run += len(data)
                        with self._cond:
                            while self._buffered_bytes >= self.max_buffer_bytes and not self._stop_event.is_set():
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
                    self._terminate_proc()
                    err_t.join(timeout=0.5)

                if self._stop_event.is_set():
                    break

                stderr_txt = " | ".join(stderr_tail)
                if got_bytes_this_run == 0 and not compat and ("unrecognized option" in stderr_txt.lower() or "option not found" in stderr_txt.lower()):
                    compat = True
                    continue

                if got_bytes_this_run > 16384:
                    restarts = 0
                    self._reconnects += 1
                else:
                    restarts += 1

                if restarts >= 6:
                    self._fatal_error = stderr_txt.strip() or "اتصال به استریم رادیو مکرراً قطع شد."
                    self._ready_event.set()
                    break

                if self._total_produced >= 8192 and not self._ready_event.is_set():
                    self._ready_event.set()

                self._stop_event.wait(timeout=min(4.0, 0.6 * restarts + 0.4))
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
