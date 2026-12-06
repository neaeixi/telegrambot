"""بوت تيليجرام لإنشاء تصاميم Instagram. التشغيل: python bot.py"""
import copy
import functools
import hashlib
import http.server
import io
import json
import logging
import os
import re
import secrets
import threading
import time
import zipfile
from datetime import datetime, timedelta, timezone
from pathlib import Path

import requests

import designer

HERE = Path(__file__).parent
DATA = HERE / "data"
PUBLIC = DATA / "public"
STATE_FILE = DATA / "state_v2.json"
ZIP_LIMIT = 45 * 1024 * 1024
log = logging.getLogger("bot")


def load_env():
    env = HERE / ".env"
    if env.exists():
        for line in env.read_text(encoding="utf-8-sig").splitlines():
            if "=" in line and not line.lstrip().startswith("#"):
                key, value = line.split("=", 1)
                os.environ.setdefault(key.strip(), value.strip())


load_env()
TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "")
OWNER = int(os.environ.get("ALLOWED_USER_ID") or 0)
API = f"https://api.telegram.org/bot{TOKEN}"


# ---------- تيليجرام ----------
def tg(method, files=None, timeout=90, **params):
    for key, value in params.items():
        if isinstance(value, (dict, list)):
            params[key] = json.dumps(value, ensure_ascii=False)
    for _ in range(3):
        reply = requests.post(f"{API}/{method}", data=params, files=files, timeout=timeout).json()
        if reply.get("ok"):
            return reply["result"]
        wait = reply.get("parameters", {}).get("retry_after")
        if not wait:
            break
        time.sleep(wait + 1)
    raise RuntimeError(f"{method}: {reply.get('description')}")


def keyboard(rows):
    return {"inline_keyboard": [[{"text": t, "callback_data": d} for t, d in row] for row in rows]}


def say(chat, text, rows=None):
    extra = {"reply_markup": keyboard(rows)} if rows else {}
    return tg("sendMessage", chat_id=chat, text=text, **extra)


def send_document(chat, name, data):
    tg("sendDocument", files={"document": (name, data)}, chat_id=chat, timeout=300)


# ---------- الحالة ----------
USER_DEFAULTS = {"size": "1350", "font": None, "font_size": designer.DEFAULT_FONT_SIZE,
                 "highlight": None, "editing": None}
SCHEDULE_DEFAULTS = {"friday": [], "enabled": True, "queue": [], "hours": [0, 6, 12],
                     "feed": True, "story": True, "story_theme": "maroon", "story_mode": "repost",
                     "done": [], "prepared": None, "current": None}
MAX_ATTEMPTS, RETRY_GAP = 4, 300  # محاولات النشر التلقائي، والفاصل بينها بالثواني
LOCK = threading.RLock()
MAX_TEXT = 2500            # حروف في البوست الواحد
MAX_POSTS_PER_USER = 100   # الأقدم يُحذف (بوست الجمعة لا يُحذف أبداً)
MAX_BATCH = 30             # بوستات الملف الواحد لغير صاحب البوت
MAX_BATCH_OWNER = 100
MAX_FONT_BYTES = 10 * 1024 * 1024
MAX_TXT_BYTES = 500 * 1024


def load_state():
    data = json.loads(STATE_FILE.read_text(encoding="utf-8")) if STATE_FILE.exists() else {}
    if "users" not in data:
        # ترحيل من النسخة القديمة: كل ما فيها كان لك أنت
        mine = {k: data[k] for k in USER_DEFAULTS if k in data}
        data = {"users": {str(OWNER): mine} if mine else {}, "posts": data.get("posts", {})}
    data.setdefault("posts", {})
    for post in data["posts"].values():
        post.setdefault("owner", OWNER)
    sch = {**copy.deepcopy(SCHEDULE_DEFAULTS), **data.get("schedule", {})}
    if "post" in sch:  # النسخة السابقة: بوست جمعة واحد
        old = sch.pop("post")
        if old and old not in sch["friday"]:
            sch["friday"].append(old)
    if "next" in sch:  # النسخة السابقة: الجدول يحمل مؤشراً، الآن المنشور يُحذف من الجدول
        sch["queue"] = sch["queue"][sch["next"]:]
    for old in ("next", "last_run", "attempt", "hour"):
        sch.pop(old, None)
    data["schedule"] = sch
    return data


def save_state():
    DATA.mkdir(exist_ok=True)
    tmp = STATE_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, ensure_ascii=False), encoding="utf-8")
    tmp.replace(STATE_FILE)


state = load_state()


def is_owner(uid):
    return uid == OWNER


def user(uid):
    """إعدادات هذا المستخدم وحالته. لكل شخص إعداداته الخاصة."""
    u = state["users"].setdefault(str(uid), {})
    for key, value in USER_DEFAULTS.items():
        u.setdefault(key, value)
    return u


def current_settings(uid):
    """إعداداتك الأخيرة، وتُطبّق على كل بوست جديد."""
    u = user(uid)
    return {k: u[k] for k in ("size", "font", "font_size", "highlight")}


TZ = timezone(timedelta(hours=3))  # توقيت السعودية


def saudi_now():
    return datetime.now(TZ)


def options(post):
    color = post["highlight"]
    return {"size_key": post["size"], "max_size": post["font_size"], "font": post["font"],
            "date": post["date"], "highlight": tuple(color) if color else None}


def check(text, post):
    if len(text) > MAX_TEXT:
        raise designer.DesignError(f"النص طويل (الحد {MAX_TEXT} حرف). قسّمه إلى أكثر من بوست")
    designer.layout(designer.parse(text, post["font"]), post["size"], post["font_size"], post["font"])


def new_post(uid, text, batch=None):
    pid = secrets.token_hex(4)
    state["posts"][pid] = {**current_settings(uid), "text": text, "batch": batch, "owner": uid,
                           "date": designer.format_date(saudi_now()), "published": False}
    prune(uid)
    return pid


def prune(uid):
    """نحتفظ بآخر بوستات كل مستخدم فقط، ولا نحذف بوست الجمعة."""
    sch = state["schedule"]
    keep = set(sch["queue"]) | set(sch["friday"])  # بوستات الجدول لا تُحذف
    mine = [k for k, v in state["posts"].items() if v["owner"] == uid and k not in keep]
    for k in mine[:max(0, len(mine) - MAX_POSTS_PER_USER)]:
        del state["posts"][k]


def images(post):
    return designer.render_set(post["text"], **options(post))


def make_zip(files):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_STORED) as z:
        for name, data in files:
            z.writestr(name, data)
    return buf.getvalue()


# ---------- العرض ----------
HELP = """أرسل النص مباشرة وتوصلك 4 تصاميم ✨

[H]تظليل[/H]
[J]تظليل سفلي[/J]
[B]مربع مظلل[/B]
[U]خط في الأسفل[/U]
[N]عنوان[/N]
[BR]خط عريض[/BR]
[L] فاصل
[T] تاريخ اليوم
[DS] سهم لتحت

للسطر الجديد اضغط Enter.
لتنزيل خط: أرسل ملف TTF أو OTF.
لعدة بوستات: ملف TXT وكل بوست بين [POST] و [/POST]."""

EXAMPLE = """[T]
[L]
[B][N]عنوان البوست[/N][/B]
السطر الأول مع [J]كلمة مظللة[/J]
السطر الثاني
[DS]"""

HIGHLIGHTS = [("تلقائي", None), ("بيج", (211, 200, 188)), ("وردي", (232, 196, 196)),
              ("أخضر", (195, 211, 189)), ("أزرق", (191, 210, 227)), ("أصفر", (240, 223, 160))]


def menu(chat, uid):
    u = user(uid)
    rows = [[("📋 مثال جاهز", "example:0")],
            [(f"📐 المقاس: 1080 × {u['size']}", "size:0")]]
    if u["font"]:
        rows.append([("↩️ الرجوع للخط الأساسي", "basefont:0")])
    if is_owner(uid):
        rows.append([("📅 النشر التلقائي", "smenu:0")])
    say(chat, HELP, rows)


def batch_ids(batch):
    return [k for k, v in state["posts"].items() if v["batch"] == batch]


def send_preview(chat, post):
    pngs = images(post)
    media = [{"type": "photo", "media": f"attach://{c}",
              "caption": designer.THEMES[c]["name"]} for c in pngs]
    tg("sendMediaGroup", files={c: (f"{c}.png", d) for c, d in pngs.items()},
       chat_id=chat, media=media)


def show(chat, pid):
    post = state["posts"][pid]
    send_preview(chat, post)
    rows = [
        [("📥 تنزيل", f"dl:{pid}"), ("📦 ملف ZIP", f"zip:{pid}")],
        [("➖ صغّر الخط", f"small:{pid}"), ("➕ كبّر الخط", f"big:{pid}")],
        [("🖍 لون التظليل", f"colors:{pid}"), ("✏️ تعديل النص", f"edit:{pid}")],
    ]
    if is_owner(post["owner"]):
        scheduled = pid in state["schedule"]["friday"]
        rows.append([("📸 نشر في Instagram", f"pub:{pid}")])
        rows.append([("✅ من بوستات الجمعة (إلغاء)" if scheduled else "📌 أضفه لبوستات الجمعة", f"fri:{pid}")])
    title = "اختر:"
    if post["batch"]:
        ids = batch_ids(post["batch"])
        i = ids.index(pid)
        title = f"البوست {i + 1} من {len(ids)}"
        nav = [(label, f"go:{ids[j]}") for label, j in (("◀️ السابق", i - 1), ("التالي ▶️", i + 1))
               if 0 <= j < len(ids)]
        if nav:
            rows.append(nav)
    say(chat, title, rows)


def update_post(chat, pid, **changes):
    post = {**state["posts"][pid], **changes, "published": False}
    check(post["text"], post)
    state["posts"][pid] = post
    save_state()
    show(chat, pid)


def download(file_id):
    path = tg("getFile", file_id=file_id)["file_path"]
    return requests.get(f"https://api.telegram.org/file/bot{TOKEN}/{path}", timeout=120).content


def handle_file(chat, uid, doc, auto=False):
    name = doc.get("file_name", "")
    u = user(uid)
    if name.lower().endswith((".ttf", ".otf")):
        if doc.get("file_size", 0) > MAX_FONT_BYTES:
            return say(chat, "ملف الخط كبير. الحد الأقصى 10 ميجابايت.")
        font = designer.add_font(name, download(doc["file_id"]), owner=uid)
        # ملف العريض يكمّل الخط ولا يحل محله
        if not font.rsplit(".", 1)[0].lower().endswith("-bold"):
            u["font"] = font
            save_state()
        return say(chat, "تم تنزيل الخط ✅ سيُستخدم في بوستاتك الجديدة.")
    if not name.lower().endswith(".txt"):
        return say(chat, "أرسل ملف TXT للبوستات، أو TTF/OTF لتنزيل خط.")
    if doc.get("file_size", 0) > MAX_TXT_BYTES:
        return say(chat, "ملف النص كبير. قسّمه إلى أكثر من ملف.")
    try:
        content = download(doc["file_id"]).decode("utf-8-sig")
    except UnicodeDecodeError:
        return say(chat, "احفظ الملف بترميز UTF-8 ثم أعد إرساله.")
    posts = designer.parse_posts(content)
    limit = MAX_BATCH_OWNER if is_owner(uid) else MAX_BATCH
    if len(posts) > limit:
        return say(chat, f"الملف فيه {len(posts)} بوست، والحد الأقصى {limit}. قسّمه إلى أكثر من ملف.")
    # إما أن ينجح الملف كله أو لا يُنشأ شيء
    errors = []
    for n, text in enumerate(posts, 1):
        try:
            check(text, current_settings(uid))
        except designer.DesignError as e:
            errors.append(f"البوست {n}: {e}")
    if errors:
        return say(chat, "لم أنشئ شيئاً. صحّح التالي:\n" + "\n".join(errors[:15]))

    say(chat, f"وجدت {len(posts)} بوست. جاري إنشاء {len(posts) * len(designer.THEMES)} صورة...")
    batch = secrets.token_hex(4)
    part, files, used, first = 1, [], 0, None
    for n, text in enumerate(posts, 1):
        pid = new_post(uid, text, batch)
        first = first or pid
        pngs = images(state["posts"][pid])
        size = sum(map(len, pngs.values()))
        if files and used + size > ZIP_LIMIT:
            send_document(chat, f"posts_part{part}.zip", make_zip(files))
            part, files, used = part + 1, [], 0
        files += [(f"post_{n:03d}_{c}.png", d) for c, d in pngs.items()]
        used += size
    save_state()
    send_document(chat, f"posts_part{part}.zip", make_zip(files))
    show(chat, first)
    if is_owner(uid):
        ids = batch_ids(batch)
        if auto:
            set_queue(ids, replace=True)
            return say(chat, f"✅ اعتمدت الملف الجديد جدولاً للنشر التلقائي: {len(ids)} بوست. "
                             f"{schedule_summary()}")
        left = len([k for k in state["schedule"]["queue"] if k in state["posts"]])
        if left:
            say(chat, f"عندك جدول نشر شغّال وباقي فيه {left} بوست. تبي أضيف هذي بعده أو أستبدل الجدول؟",
                [[("➕ أضفها بعد الجدول", f"addq:{batch}")],
                 [("🔄 استبدل الجدول بها", f"setq:{batch}")], [("لا", "noop:0")]])
        else:
            say(chat, "تبي أنشر هذي البوستات تلقائياً حسب الأوقات المحددة؟",
                [[("📅 نعم، اجعلها جدول النشر", f"setq:{batch}"), ("لا", "noop:0")]])


# ---------- Instagram ----------
def ig_ready():
    return all(os.environ.get(k) for k in ("IG_USER_ID", "IG_ACCESS_TOKEN", "PUBLIC_BASE_URL"))


def ig_call(method, path, **params):
    params["access_token"] = os.environ["IG_ACCESS_TOKEN"]
    url = f"{os.environ.get('IG_API_BASE', 'https://graph.instagram.com/v27.0')}/{path}"
    key = "params" if method == "GET" else "data"
    reply = requests.request(method, url, timeout=90, **{key: params}).json()
    if "error" in reply:
        raise RuntimeError("Instagram: " + reply["error"].get("message", "خطأ غير معروف"))
    return reply


def wait_ready(container):
    for _ in range(60):
        status = ig_call("GET", container, fields="status_code").get("status_code")
        if status == "FINISHED":
            return
        if status in ("ERROR", "EXPIRED"):
            raise RuntimeError(f"Instagram رفض الصورة: {status}")
        time.sleep(3)
    raise RuntimeError("انتهت مهلة تجهيز الصورة")


class PublishUncertain(Exception):
    """انقطع الاتصال أثناء النشر نفسه، فلا نعرف هل نزل البوست أم لا."""


def prepare(post):
    """يرفع الصور الأربع ويجهّز بوستاً واحداً (صور متعددة) في Instagram بدون نشره. يرجع رقم الحاوية."""
    PUBLIC.mkdir(parents=True, exist_ok=True)
    paths = []
    try:
        user_id = os.environ["IG_USER_ID"]
        base = os.environ["PUBLIC_BASE_URL"].rstrip("/")
        children = []
        for color in designer.THEMES:
            path = PUBLIC / f"{secrets.token_urlsafe(16)}.jpg"  # Instagram يقبل JPEG فقط
            paths.append(path)
            designer.render(post["text"], color, **options(post)).save(
                path, "JPEG", quality=95, subsampling=0)
            children.append(ig_call("POST", f"{user_id}/media", image_url=f"{base}/{path.name}",
                                    is_carousel_item="true")["id"])
        for child in children:
            wait_ready(child)
        container = ig_call("POST", f"{user_id}/media", media_type="CAROUSEL",
                            children=",".join(children))["id"]
        wait_ready(container)
        return container
    finally:
        for path in paths:
            path.unlink(missing_ok=True)


def prepare_story(post):
    """يجهّز استوري (صورة واحدة 9:16) بالتصميم المختار في الجدول. يرجع رقم الحاوية."""
    PUBLIC.mkdir(parents=True, exist_ok=True)
    path = PUBLIC / f"{secrets.token_urlsafe(16)}.jpg"
    try:
        theme = state["schedule"]["story_theme"]
        if theme not in designer.THEMES:
            theme = "maroon"
        if state["schedule"]["story_mode"] == "repost":  # نفس صورة البوست داخل الاستوري
            image = designer.render_story_repost(post["text"], theme, **options(post))
        else:
            image = designer.render(post["text"], theme, **{**options(post), "size_key": "story"})
        image.save(path, "JPEG", quality=95, subsampling=0)
        base = os.environ["PUBLIC_BASE_URL"].rstrip("/")
        container = ig_call("POST", f"{os.environ['IG_USER_ID']}/media",
                            image_url=f"{base}/{path.name}", media_type="STORIES")["id"]
        wait_ready(container)
        return container
    finally:
        path.unlink(missing_ok=True)


def publish_container(container):
    try:
        ig_call("POST", f"{os.environ['IG_USER_ID']}/media_publish", creation_id=container)
    except RuntimeError:
        raise  # Instagram رفض صراحة، فلم ينزل شيء
    except Exception as e:
        raise PublishUncertain(str(e)) from e


def publish(post):
    publish_container(prepare(post))


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def list_directory(self, path):
        self.send_error(404)

    def log_message(self, *args):
        pass


def serve_public():
    PUBLIC.mkdir(parents=True, exist_ok=True)
    handler = functools.partial(QuietHandler, directory=str(PUBLIC))
    server = http.server.ThreadingHTTPServer(
        ("0.0.0.0", int(os.environ.get("PUBLIC_PORT") or 8080)), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()


# ---------- النشر التلقائي ----------
PART_NAMES = {"feed": "بوست", "story": "استوري"}


def clean(e):
    text = str(e)
    for secret in (TOKEN, os.environ.get("IG_ACCESS_TOKEN")):
        if secret:
            text = text.replace(secret, "***")
    return text[:300]


def title_of(post):
    plain = re.sub(r"\[/?(?:BR|H|J|B|U|N|DS|L|T)\]", "", post["text"], flags=re.I)
    return next((x.strip() for x in plain.splitlines() if x.strip()), "")[:40]


def sid(dt):
    return dt.strftime("%Y-%m-%dT%H")


def slots_on(day):
    return [datetime(day.year, day.month, day.day, h, tzinfo=TZ)
            for h in sorted(set(state["schedule"]["hours"]))]


def parts():
    sch = state["schedule"]
    return [p for p in ("feed", "story") if sch[p]]


def hours_text():
    return " · ".join(f"{h:02d}:00" for h in sorted(set(state["schedule"]["hours"])))


def schedule_summary():
    sch = state["schedule"]
    what = " + ".join(PART_NAMES[p] for p in parts()) or "لا شيء (الاثنين مطفيين)"
    return (f"كل يوم الساعة {hours_text()} (توقيت السعودية) ينزل: {what}، بدون موافقة. "
            "الأول ينزل في أول موعد قادم. للتحكم: /schedule")


def valid_queue():
    sch = state["schedule"]
    sch["queue"][:] = [k for k in sch["queue"] if k in state["posts"]]
    return sch["queue"]


def drop_post(pid):
    """حذف بوست من الجدول وتخزين البوت (بوست الجمعة المثبّت يبقى)."""
    sch = state["schedule"]
    if pid in sch["queue"]:
        sch["queue"].remove(pid)
    if pid not in sch["friday"]:
        state["posts"].pop(pid, None)


def set_queue(ids, replace):
    sch = state["schedule"]
    if replace:
        for k in list(sch["queue"]):
            if k not in ids:
                drop_post(k)
        sch["queue"] = list(ids)
        sch.update(enabled=True, prepared=None, current=None)
        skip_today()  # يبدأ من الموعد القادم لا فوراً
    else:
        sch["queue"] += [k for k in ids if k not in sch["queue"]]
    save_state()


def schedule_menu(chat):
    sch = state["schedule"]
    posts = state["posts"]
    queue = valid_queue()
    lines = ["📅 النشر التلقائي (بدون موافقة)",
             f"الأوقات: {hours_text()} (توقيت السعودية). لتغييرها: /times 0 6 12",
             "ينزل: " + (" + ".join(PART_NAMES[p] for p in parts()) or "لا شيء")
             + f" | الاستوري: {'إعادة نشر البوست' if sch['story_mode'] == 'repost' else 'تصميم عمودي'}"
             f" ({designer.THEMES.get(sch['story_theme'], {}).get('name', '')})",
             "الحالة: " + ("يعمل ✅" if sch["enabled"] else "متوقف ⏸"),
             f"الجدول: باقي {len(queue)} بوست" + (f" | التالي: {title_of(posts[queue[0]])}" if queue else
                                                  " (فاضي: أرسل ملف TXT)")]
    rows = [[("⏸ إيقاف" if sch["enabled"] else "▶️ تشغيل", "dtog:0")],
            [(f"{'✅' if sch['feed'] else '⬜'} بوست", "dfeed:0"),
             (f"{'✅' if sch['story'] else '⬜'} استوري", "dstory:0"),
             ("🎨 لون الاستوري", "dtheme:0"),
             ("🔁 نوع الاستوري", "dmode:0")]]
    if queue:
        rows.append([("👁 معاينة التالي", f"go:{queue[0]}"), ("⏭ تخطي التالي", "dskip:0")])
    rows.append([("🗑 احذف الملف القديم وارفع جديد", "dnew:0")])
    fri = [k for k in sch["friday"] if k in posts]
    if fri:
        lines.append("بوستات الجمعة (تنزل كل جمعة بالترتيب على مواعيد اليوم، والباقي من الجدول):")
        for n, k in enumerate(fri, 1):
            lines.append(f"{n}. {title_of(posts[k])}")
            rows.append([(f"👁 {n}", f"go:{k}"), (f"🗑 إزالة {n}", f"fdel:{k}")])
        rows.append([("🗑 إزالة كل بوستات الجمعة", "fclear:0")])
    else:
        lines.append("بوستات الجمعة: لا يوجد. افتح أي بوست واضغط «📌 أضفه لبوستات الجمعة».")
    say(chat, "\n".join(lines), rows)


def skip_today():
    """عند تغيير الجدولة وسط اليوم، تُعتبر مواعيد اليوم التي فاتت منتهية، فيبدأ النشر من الموعد القادم."""
    sch = state["schedule"]
    now = saudi_now()
    for slot in slots_on(now.date()):
        if slot <= now and sid(slot) not in sch["done"]:
            sch["done"].append(sid(slot))


def pick(slot):
    """(معرّف البوست، هل هو من الجدول) لهذا الموعد، أو None."""
    sch = state["schedule"]
    if slot.weekday() == 4:
        fri = [k for k in sch["friday"] if k in state["posts"]]
        n = sorted(sch["hours"]).index(slot.hour)
        if n < len(fri):
            return fri[n], False  # الجمعة: بوست مثبّت لكل موعد بالترتيب، ولا يستهلك الجدول
    queue = valid_queue()
    return (queue[0], True) if queue else None


_last_prepare = [0.0]


def finish(cur):
    sch = state["schedule"]
    pid = cur["pid"]
    title = title_of(state["posts"][pid]) if pid in state["posts"] else ""
    sch["done"].append(cur["slot"])
    sch["current"] = sch["prepared"] = None
    left = None
    if cur["queued"]:
        drop_post(pid)  # المنشور يُحذف من الملف
        left = len(valid_queue())
    save_state()
    icons = {"done": "✅", "unsure": "⚠️ غير مؤكد", "pending": "❌ فشل"}
    lines = [("نُشر تلقائياً: " if cur["queued"] else "نُشر بوست الجمعة تلقائياً: ") + title,
             " · ".join(f"{PART_NAMES[p]} {icons[v]}" for p, v in cur["state"].items())]
    if "unsure" in cur["state"].values():
        lines.append("انقطع الاتصال أثناء النشر، افتح حسابك وتأكد ولا تعيد النشر قبل ما تتأكد.")
    if left is not None:
        lines.append(f"باقي في الجدول: {left}")
        if not left:
            lines.append("كان هذا آخر بوست. أرسل ملفاً جديداً لإكمال الجدول.")
    say(OWNER, "\n".join(lines))


def prepare_slot(slot):
    """قبل الموعد بدقائق: يجهّز البوست والاستوري عند Instagram بدون نشرهما."""
    sch = state["schedule"]
    if time.time() - _last_prepare[0] < 60:
        return
    chosen = pick(slot)
    if not chosen:
        return
    post = state["posts"][chosen[0]]
    post["date"] = designer.format_date(slot)  # [T] تاريخ يوم النشر
    key = post_key(post)
    prep = sch["prepared"]
    if not (prep and prep["slot"] == sid(slot) and prep["key"] == key):
        prep = {"slot": sid(slot), "key": key}
    todo = [p for p in parts() if not prep.get(p)]
    if not todo:
        sch["prepared"] = prep
        return
    _last_prepare[0] = time.time()
    for part in todo:
        try:
            prep[part] = prepare(post) if part == "feed" else prepare_story(post)
        except Exception as e:
            log.error("التجهيز المسبق (%s): %s", part, clean(e))  # نكمله وقت النشر
    sch["prepared"] = prep
    save_state()


def publish_slot(slot):
    sch = state["schedule"]
    cur = sch["current"]
    if not cur or cur["slot"] != sid(slot):
        chosen = pick(slot)
        if not chosen:
            sch["done"].append(sid(slot))  # لا يوجد ما ينشر
            return save_state()
        cur = {"slot": sid(slot), "pid": chosen[0], "queued": chosen[1], "n": 0, "t": 0,
               "state": {p: "pending" for p in parts()}}
        sch["current"] = cur
    if cur["n"] >= MAX_ATTEMPTS or (cur["n"] and time.time() - cur["t"] < RETRY_GAP):
        return
    post = state["posts"].get(cur["pid"])
    if not post:
        sch["done"].append(cur["slot"])
        sch["current"] = None
        return save_state()
    cur["n"] += 1
    cur["t"] = time.time()
    post["date"] = designer.format_date(slot)
    prep = sch["prepared"]
    ready = bool(prep and prep["slot"] == cur["slot"] and prep["key"] == post_key(post))
    save_state()
    errors = []
    for part, status in cur["state"].items():
        if status != "pending":
            continue
        try:
            container = (prep.get(part) if ready else None) or (
                prepare(post) if part == "feed" else prepare_story(post))
            publish_container(container)
            cur["state"][part] = "done"
        except PublishUncertain as e:
            log.error("النشر التلقائي %s (غير مؤكد): %s", part, clean(e))
            cur["state"][part] = "unsure"
        except Exception as e:
            log.error("النشر التلقائي %s: %s", part, clean(e))
            errors.append(f"{PART_NAMES[part]}: {clean(e)}")
            if ready:
                prep[part] = None  # نبني حاوية جديدة في المحاولة القادمة
    save_state()
    if not errors:
        return finish(cur)
    failed = "\n".join(errors)
    if cur["n"] >= MAX_ATTEMPTS:
        if any(v != "pending" for v in cur["state"].values()):
            finish(cur)  # نزل جزء منه، فلا نكرره في الموعد القادم
        say(OWNER, f"❌ فشل النشر التلقائي بعد {cur['n']} محاولات:\n{failed}\n"
                   "انشره يدوياً من زر «📸 نشر».")
    elif cur["n"] == 1:
        say(OWNER, f"⚠️ فشل النشر التلقائي:\n{failed}\nسأعيد المحاولة كل 5 دقائق.")


def run_daily():
    """تُستدعى كل ثواني: يجهّز قبل الموعد بدقائق، وينشر فور حلول الموعد."""
    sch = state["schedule"]
    if not sch["enabled"] or not ig_ready() or not parts():
        return
    now = saudi_now()
    sch["done"] = [d for d in sch["done"] if d >= now.strftime("%Y-%m-%d")]
    upcoming = [s for s in slots_on(now.date()) + slots_on(now.date() + timedelta(days=1)) if s > now]
    if upcoming and upcoming[0] - now <= timedelta(minutes=3) and sid(upcoming[0]) not in sch["done"]:
        return prepare_slot(upcoming[0])
    due = [s for s in slots_on(now.date()) if s <= now and sid(s) not in sch["done"]]
    if not due:
        return
    for missed in due[:-1]:  # كان البوت مطفأ: ننشر آخر موعد فقط ولا نكدّس
        sch["done"].append(sid(missed))
    publish_slot(due[-1])


def scheduler_loop():
    while True:
        time.sleep(5)
        try:
            with LOCK:
                run_daily()
        except Exception as e:
            log.error("الجدولة: %s", clean(e))


# ---------- الأحداث ----------
def on_message(msg):
    chat = msg["chat"]["id"]
    uid = msg["from"]["id"]
    u = user(uid)
    if "document" in msg:
        mode, u["editing"] = u["editing"], None
        return handle_file(chat, uid, msg["document"], auto=is_owner(uid) and mode == "newqueue")
    text = msg.get("text", "")
    editing = u["editing"] or ""
    if editing.startswith("color:") and not text.startswith("/"):
        code = text.strip().lstrip("#")
        if not re.fullmatch(r"[0-9a-fA-F]{6}", code):
            raise designer.DesignError("اكتب كود اللون مثل #E8C4C4")
        u["editing"] = None
        pid = editing.split(":")[1]
        u["highlight"] = [int(code[i:i + 2], 16) for i in (0, 2, 4)]
        return update_post(chat, pid, highlight=u["highlight"])
    command = text.split()[0].split("@")[0] if text.strip() else ""
    if command in ("/schedule", "/daily", "/friday") and is_owner(uid):
        u["editing"] = None
        return schedule_menu(chat)
    if command == "/times" and is_owner(uid):
        u["editing"] = None
        hours = sorted({int(n) for n in re.findall(r"\d+", text)})
        if not hours or len(hours) > 6 or hours[-1] > 23:
            raise designer.DesignError("اكتب الساعات (0 إلى 23) هكذا: /times 0 6 12")
        state["schedule"].update(hours=hours, prepared=None, current=None)
        skip_today()
        save_state()
        return schedule_menu(chat)
    if not text or text.startswith("/"):
        u["editing"] = None
        return menu(chat, uid)
    pid = u["editing"]
    post = state["posts"].get(pid or "")
    if post and post["owner"] == uid:
        update_post(chat, pid, text=text)
    else:
        check(text, current_settings(uid))
        pid = new_post(uid, text)
        save_state()
        show(chat, pid)
    u["editing"] = None
    save_state()


def on_button(query):
    uid = query["from"]["id"]
    chat = query["message"]["chat"]["id"]
    tg("answerCallbackQuery", callback_query_id=query["id"])
    action, pid, *rest = query["data"].split(":")
    u = user(uid)
    if action == "example":
        say(chat, "انسخه، غيّر الكلام، ثم أرسله:")
        return say(chat, EXAMPLE)
    if action == "size":
        u["size"] = "1080" if u["size"] == "1350" else "1350"
        save_state()
        return menu(chat, uid)
    if action == "basefont":
        u["font"] = None
        save_state()
        return say(chat, "رجعت للخط الأساسي ✅")
    if action == "noop":
        return
    owner_only = ("pub", "yes", "fri", "smenu", "fclear", "setq", "addq", "dtog", "dskip", "dnew",
                  "dfeed", "dstory", "dtheme", "dmode", "fdel")
    if action in owner_only and not is_owner(uid):
        return say(chat, "هذا الخيار لصاحب البوت فقط.")
    sch = state["schedule"]
    if action == "smenu":
        return schedule_menu(chat)
    if action == "fclear":
        sch["friday"] = []
        save_state()
        return say(chat, "أُزيلت كل بوستات الجمعة.")
    if action == "fdel":
        if pid in sch["friday"]:
            sch["friday"].remove(pid)
        save_state()
        return schedule_menu(chat)
    if action == "dmode":
        sch["story_mode"] = "design" if sch["story_mode"] == "repost" else "repost"
        save_state()
        return schedule_menu(chat)
    if action in ("setq", "addq"):
        ids = [k for k in batch_ids(pid) if state["posts"][k]["owner"] == uid]
        if action == "addq":
            ids = [k for k in ids if k not in sch["queue"]]
        if not ids:
            return say(chat, "هذي الدفعة لم تعد موجودة أو مضافة من قبل. أرسل الملف من جديد.")
        set_queue(ids, replace=action == "setq")
        say(chat, f"✅ {'صار عندك جدول من' if action == 'setq' else 'أضفت'} {len(ids)} بوست. "
                  f"{schedule_summary()}")
        if not ig_ready():
            say(chat, "⚠️ إعدادات Instagram غير مكتملة في .env، ولن ينزل شيء قبل ما تكملها.")
        return
    if action == "dtog":
        sch["enabled"] = not sch["enabled"]
        if sch["enabled"]:
            skip_today()
        save_state()
        return schedule_menu(chat)
    if action in ("dfeed", "dstory"):
        sch[action[1:]] = not sch[action[1:]]
        save_state()
        return schedule_menu(chat)
    if action == "dtheme":
        names = list(designer.THEMES)
        i = names.index(sch["story_theme"]) if sch["story_theme"] in names else -1
        sch["story_theme"] = names[(i + 1) % len(names)]
        save_state()
        return schedule_menu(chat)
    if action == "dskip":
        queue = valid_queue()
        if queue:
            drop_post(queue[0])
        save_state()
        return schedule_menu(chat)
    if action == "dnew":
        old = len(valid_queue())
        for k in list(sch["queue"]):
            drop_post(k)
        sch.update(queue=[], prepared=None, current=None)
        u["editing"] = "newqueue"
        save_state()
        return say(chat, f"🗑 حذفت الجدول القديم ({old} بوست). أرسل الحين ملف TXT الجديد "
                         "وبعتمده جدولاً تلقائياً مباشرة. (للإلغاء أرسل /schedule)")
    post = state["posts"].get(pid)
    if not post:
        return say(chat, "هذا البوست لم يعد موجوداً.")
    if post["owner"] != uid:
        return say(chat, "هذا البوست ليس لك.")

    if action == "go":
        show(chat, pid)
    elif action == "dl":
        for color, png in images(post).items():
            send_document(chat, f"{color}.png", png)
    elif action == "zip":
        send_document(chat, "designs.zip", make_zip((f"{c}.png", d) for c, d in images(post).items()))
    elif action in ("small", "big"):
        # نبدأ من الحجم الظاهر فعلاً
        shown = designer.layout(designer.parse(post["text"], post["font"]), post["size"],
                                post["font_size"], post["font"])[0]
        new = max(designer.MIN_FONT, min(designer.MAX_FONT, shown + (6 if action == "big" else -6)))
        fitted = designer.layout(designer.parse(post["text"], post["font"]), post["size"],
                                 new, post["font"])[0]
        if fitted == shown:
            return say(chat, "وصلت لحد الحجم.")
        u["font_size"] = new
        update_post(chat, pid, font_size=new)
    elif action == "colors":
        buttons = [(name, f"hl:{pid}:{i}") for i, (name, _) in enumerate(HIGHLIGHTS)]
        say(chat, "اختر لون التظليل ",
            [buttons[:3], buttons[3:], [("✏️ كود خاص", f"code:{pid}")]])
    elif action == "hl":
        color = HIGHLIGHTS[int(rest[0])][1]
        u["highlight"] = color
        update_post(chat, pid, highlight=color)
    elif action == "code":
        u["editing"] = "color:" + pid
        save_state()
        say(chat, "أرسل كود اللون، مثل: #E8C4C4")
    elif action == "edit":
        u["editing"] = pid
        save_state()
        say(chat, "النص الحالي (انسخه وعدّله ثم أرسله):")
        say(chat, post["text"])
    elif action == "fri":
        if pid in sch["friday"]:
            sch["friday"].remove(pid)
            say(chat, "أُزيل من بوستات الجمعة.")
        elif len(sch["friday"]) >= len(sch["hours"]):
            say(chat, f"عندك {len(sch['hours'])} مواعيد فقط في اليوم، فالحد {len(sch['hours'])} بوستات للجمعة. "
                      "أزل واحداً من /schedule أولاً.")
        else:
            sch["friday"].append(pid)
            skip_today()
            say(chat, f"✅ أُضيف لبوستات الجمعة ({len(sch['friday'])}). ينزل كل جمعة بالترتيب على مواعيد اليوم "
                      "تلقائياً وتاريخه يتحدث كل أسبوع. للتحكم: /schedule")
        save_state()
    elif action == "pub":
        if not ig_ready():
            return say(chat, "النشر غير مفعّل بعد. أكمل إعدادات Instagram في ملف .env (راجع README).")
        names = "، ".join(t["name"] for t in designer.THEMES.values())
        say(chat, f"تأكيد: نشر التصاميم الأربعة ({names}) في بوست واحد على Instagram الآن؟",
            [[("📸 نعم، انشر", f"yes:{pid}:{post_key(post)}"), ("إلغاء", f"no:{pid}")]])
    elif action == "no":
        say(chat, "تم، ما نُشر شيء.")
    elif action == "yes":
        if rest[0] != post_key(post):
            return say(chat, "تغيّر التصميم بعد هذا الزر. اضغط زر النشر من جديد.")
        if post["published"]:
            return say(chat, "هذا البوست نُشر من قبل.")
        if not ig_ready():
            return say(chat, "إعدادات Instagram غير مكتملة.")
        say(chat, "جاري النشر...")
        publish(post)
        post["published"] = True
        save_state()
        say(chat, "تم النشر في Instagram ✅")


def post_key(post):
    """بصمة للتصميم، حتى لا ينشر زر قديم نسخة تغيّرت."""
    raw = json.dumps([post["text"], post["date"], options(post)], ensure_ascii=False)
    return hashlib.sha1(raw.encode()).hexdigest()[:8]


def handle(update):
    event = update.get("message") or update.get("callback_query")
    if not event:
        return
    uid = event.get("from", {}).get("id")
    msg = event.get("message") if "callback_query" in update else event
    # البوت للمحادثات الخاصة فقط
    if not uid or not msg or msg["chat"].get("type") != "private":
        return
    chat = msg["chat"]["id"]
    log.info("وصل من %s: %s", uid, "ضغطة زر " + event.get("data", "") if "callback_query" in update else "رسالة")
    try:
        if "callback_query" in update:
            on_button(event)
        else:
            on_message(event)
    except designer.DesignError as e:
        say(chat, f"⚠️ {e}")
    except Exception as e:
        # لا نطبع التوكنات في الرسائل أو السجل
        text = clean(e)
        log.error("%s: %s", type(e).__name__, text)
        say(chat, f"حدث خطأ: {text[:300]}")


def main():
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(message)s")
    if not TOKEN or not OWNER:
        raise SystemExit("ضع TELEGRAM_BOT_TOKEN و ALLOWED_USER_ID (معرّفك أنت، صاحب النشر) في ملف .env")
    if ig_ready():
        serve_public()
    log.info("البوت يعمل")
    threading.Thread(target=scheduler_loop, daemon=True).start()
    offset = 0
    while True:
        try:
            reply = requests.get(f"{API}/getUpdates", params={"offset": offset, "timeout": 50,
                # بدونها قد يحتفظ تيليجرام بإعداد قديم لا يرسل ضغطات الأزرار
                "allowed_updates": json.dumps(["message", "callback_query"])}, timeout=70).json()
            if not reply.get("ok"):
                raise RuntimeError(reply.get("description"))
            updates = reply["result"]
        except Exception as e:
            log.error("انقطاع الاتصال: %s", str(e).replace(TOKEN, "***"))
            time.sleep(5)
            continue
        for update in updates:
            offset = update["update_id"] + 1
            try:
                with LOCK:
                    handle(update)
            except Exception as e:
                log.error("%s", str(e).replace(TOKEN, "***"))


if __name__ == "__main__":
    main()
