"""محرك التصميم: أربع خلفيات (هادئ، وردي، ريشي، عنابي) بنفس التنسيق تماماً."""
import functools
import io
import math
import random
import re
import unicodedata
from pathlib import Path

from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw, ImageFilter, ImageFont, features

HERE = Path(__file__).parent
FONT_DIR = HERE / "fonts"
CUSTOM_DIR = FONT_DIR / "custom"
LATIN = FONT_DIR / "DejaVuSans.ttf"  # للتاريخ واسم الحساب (حروف لاتينية)
DEFAULT_FONT = FONT_DIR / "eKalemTezyinat-Regular-ArabicSymbols.ttf"  # يدعم ﴿ ﴾ ﷺ
BASE = (DEFAULT_FONT, DEFAULT_FONT) if DEFAULT_FONT.exists() else (LATIN, FONT_DIR / "DejaVuSans-Bold.ttf")

WHITE, DARK, BEIGE = (255, 255, 255), (30, 30, 30), (211, 200, 188)
THEMES = {
    "calm": {"name": "هادئ", "bg": (226, 222, 213), "ink": DARK, "mark": BEIGE, "deco": (150, 115, 80)},
    "rose": {"name": "وردي", "bg": (175, 140, 146), "ink": WHITE, "mark": (150, 115, 122), "deco": WHITE},
    "feather": {"name": "ريشي", "bg": (230, 227, 219), "ink": DARK, "mark": (211, 203, 189),
                "deco": (150, 115, 80), "texture": True},
    # خلفية داكنة وكتابة فاتحة. تتجاهل لون التظليل المخصص لأن الفاتح لا يُقرأ عليه الأبيض
    "maroon": {"name": "عنابي", "bg": (58, 2, 10), "ink": (250, 245, 238), "mark": (116, 32, 44),
               "deco": (214, 190, 160), "fixed_mark": True},
}
SIZES = {"1350": (1080, 1350), "1080": (1080, 1080), "story": (1080, 1920)}
SAFE = {"story": (250, 330)}  # (أعلى، أسفل) بعيداً عن شريط الاستوري وزر الرد
USERNAME = "l.__.2m"
DEFAULT_FONT_SIZE, MIN_FONT, MAX_FONT = 50, 26, 90
GAP = 2.0
MARGIN_X, MARGIN_TOP, FOOTER_SPACE = 100, 100, 150
MONTHS = ("JANUARY FEBRUARY MARCH APRIL MAY JUNE JULY AUGUST SEPTEMBER "
          "OCTOBER NOVEMBER DECEMBER").split()

PAIRED = ("H", "J", "B", "U", "N", "BR")
SINGLE = ("L", "T", "DS")
TAG_RE = re.compile(r"(\[/?(?:BR|H|J|B|U|N)\]|\[(?:DS|L|T)\])", re.I)

if not features.check("raqm"):
    raise RuntimeError("Pillow بدون دعم raqm، والعربية لن تظهر صحيحة. راجع README")


class DesignError(ValueError):
    pass


class Line(list):
    kind = "text"  # text / L / T / DS


def format_date(day):
    return f"{day.day} {MONTHS[day.month - 1]} {day.year}"


def font_paths(custom=None):
    """(العادي، العريض). الخط الذي نزّلته إن وجد، وإلا الأساسي."""
    if custom:
        regular = CUSTOM_DIR / custom
        if regular.exists():
            bold = regular.with_name(f"{regular.stem}-Bold{regular.suffix}")
            return regular, bold if bold.exists() else regular
    return BASE


def parse(text, font=None):
    """أسطر من (حرف، تنسيقات). الأسطر تبقى كما كتبتها."""
    text = text.replace("\r\n", "\n").replace("\r", "\n").strip()
    # [L] و [T] و [DS] تأخذ سطراً مستقلاً حتى لو كتبتها بجانب الكلام
    text = re.sub(r"\n?[ \t]*\[(DS|L|T)\][ \t]*\n?", lambda m: f"\n[{m[1]}]\n", text, flags=re.I)
    text = re.sub(r"\]\n\n\[(?=(?:DS|L|T)\])", "]\n[", text, flags=re.I).strip()
    lines, stack = [Line()], []
    for index, part in enumerate(TAG_RE.split(text)):
        if index % 2:
            name = part.strip("[/]").upper()
            if name in SINGLE:
                lines[-1].kind = name
            elif part[1] != "/":
                stack.append(name)
            elif name in stack:
                del stack[len(stack) - 1 - stack[::-1].index(name)]
            else:
                raise DesignError(f"{part} بدون علامة فتح")
        else:
            for ch in part:
                if ch == "\n":
                    lines.append(Line())
                else:
                    lines[-1].append((" " if ch == "\t" else ch, frozenset(stack)))
    if stack:
        hint = "\n[BR] صارت للخط العريض. للسطر الجديد اضغط Enter" if "BR" in stack else ""
        raise DesignError(f"علامة بدون إغلاق: [{stack[-1]}]{hint}")
    if not any(c.strip() for line in lines for c, _ in line):
        raise DesignError("النص فارغ")
    cmaps = [TTFont(p).getBestCmap() for p in font_paths(font)]
    missing = {c for line in lines for c, _ in line
               if unicodedata.category(c) not in ("Cf", "Zs") and any(ord(c) not in m for m in cmaps)}
    if missing:
        raise DesignError("الخط الحالي لا يدعم هذه الرموز: " + " ".join(sorted(missing)))
    return lines


def _strong(c):
    b = unicodedata.bidirectional(c)
    if b in ("R", "AL"):
        return "R"
    if b in ("L", "EN", "AN"):
        return "L"
    return None


def _joins(a, b):
    """هل الحرفان عربيان متصلان؟ (للحفاظ على الاتصال عند تغيّر التنسيق وسط الكلمة)"""
    arabic = lambda c: "\u0620" <= c <= "\u06d3"
    return arabic(a) and arabic(b) and a not in "ءآأؤإاةدذرزوى"


def tokenize(line):
    """كلمات ومسافات وعلامات ترقيم. كل عنصر: [النص، التنسيقات، الاتجاه]."""
    tokens = []
    for ch, styles in line:
        if ch.isspace():
            kind = "space"
        elif _strong(ch) or unicodedata.category(ch)[0] in "LMN" or unicodedata.category(ch) == "Cf":
            kind = _strong(ch) or (tokens[-1][2] if tokens and tokens[-1][2] in ("R", "L") else "R")
        else:
            kind = "punct"
        prev = tokens[-1] if tokens else None
        if prev and kind == "punct" and prev[2] == "L" and ch in "%$+":
            kind = "L"
        if prev and prev[1] == styles and prev[2] == kind and kind != "punct":
            prev[0] += ch
        else:
            tokens.append([ch, styles, kind])
    # ترقيم داخل نص لاتيني (مثل l.__.2m أو 3.5) يبقى جزءاً منه
    i = 0
    while i < len(tokens):
        if tokens[i][2] == "punct":
            j = i
            while j < len(tokens) and tokens[j][2] == "punct":
                j += 1
            if 0 < i and j < len(tokens) and tokens[i - 1][2] == tokens[j][2] == "L":
                for t in tokens[i:j]:
                    t[2] = "L"
            i = j
        else:
            i += 1
    # وصل الحروف العربية عبر حدود التنسيق
    for a, b in zip(tokens, tokens[1:]):
        if a[2] == b[2] == "R" and _joins(a[0][-1], b[0][0]):
            a[0] += "\u200d"
            b[0] = "\u200d" + b[0]
    return tokens


def visual_order(tokens, base):
    """ترتيب العناصر من اليسار إلى اليمين (تطبيق مبسّط لخوارزمية ثنائية الاتجاه)."""
    dirs = [t[2] if t[2] in ("R", "L") else None for t in tokens]
    resolved = []
    for i, d in enumerate(dirs):
        if d is None:
            before = next((x for x in reversed(dirs[:i]) if x), base)
            after = next((x for x in dirs[i + 1:] if x), base)
            d = before if before == after else base
        resolved.append(d)
    groups = []
    for token, d in zip(tokens, resolved):
        if groups and groups[-1][0] == d:
            groups[-1][1].append((token, d))
        else:
            groups.append((d, [(token, d)]))
    if base == "R":
        groups.reverse()
    out = []
    for d, items in groups:
        out.extend(reversed(items) if d == "R" else items)
    return out


class _Fonts:
    def __init__(self, size, paths):
        self.regular, self.bold = (
            ImageFont.truetype(str(p), size, layout_engine=ImageFont.Layout.RAQM) for p in paths)

    def get(self, styles):
        return self.bold if "BR" in styles else self.regular

    def width(self, token):
        d = "ltr" if token[2] == "L" else "rtl"
        return self.get(token[1]).getlength(token[0], direction=d)


def _wrap(tokens, fonts, max_width):
    """التفاف الأسطر عند المسافات فقط. يرجع None إذا كانت كلمة أعرض من المساحة."""
    words, spaces, current, gap = [], [], [], []
    for t in tokens:
        if t[2] == "space":
            if current:
                words.append(current)
                current = []
            gap.append(t)
        else:
            if not current:
                spaces.append(gap)
                gap = []
            current.append(t)
    if current:
        words.append(current)
    rows, row, used = [], [], 0.0
    for word, space in zip(words, spaces):
        w = sum(map(fonts.width, word))
        s = sum(map(fonts.width, space))
        if w > max_width:
            return None
        if row and used + s + w > max_width:
            rows.append(row)
            row, used = [], 0.0
        if row:
            row.extend(space)
            used += s
        row.extend(word)
        used += w
    rows.append(row)
    return rows


def _blocks(lines, size, paths):
    """ارتفاع كل سطر. يرجع None إذا لم يتسع العرض."""
    width = 1080 - 2 * MARGIN_X
    body, title = _Fonts(size, paths), _Fonts(int(size * 1.3), paths)
    blocks = []
    for line in lines:
        if line.kind == "L":
            blocks.append(("L", None, size * 0.9, False))
        elif line.kind == "DS":
            blocks.append(("DS", None, size * 1.5, False))
        elif line.kind == "T":
            blocks.append(("T", ImageFont.truetype(str(LATIN), max(24, int(size * 0.72))),
                           size * 1.3, False))
        else:
            visible = [styles for c, styles in line if not c.isspace()]
            boxed = bool(visible) and all("B" in s for s in visible)
            fonts = title if any("N" in s for s in visible) else body
            rows = _wrap(tokenize(line), fonts, width - (size * 2 if boxed else 0))
            if rows is None:
                return None
            base = next((s for s in (_strong(c) for c, _ in line) if s), "R")
            step = fonts.regular.size * GAP
            blocks.append(("text", (rows, base, fonts, step, boxed), len(rows) * step, boxed))
    return blocks


def _boxes(blocks):
    """الأسطر المتتالية داخل [B] تأخذ مربعاً واحداً. يرجع (البداية، النهاية)."""
    runs, start = [], None
    for i, block in enumerate(blocks + [("", None, 0, False)]):
        if block[3] and start is None:
            start = i
        elif not block[3] and start is not None:
            runs.append((start, i))
            start = None
    return runs


def layout(lines, size_key="1350", max_size=DEFAULT_FONT_SIZE, font=None):
    """أكبر حجم لا يتجاوز اختيارك ويتسع فيه النص كاملاً."""
    paths = font_paths(font)
    top, bottom = SAFE.get(size_key, (MARGIN_TOP, FOOTER_SPACE))
    room = SIZES[size_key][1] - top - bottom
    for size in range(max_size, MIN_FONT - 1, -2):
        blocks = _blocks(lines, size, paths)
        if blocks and sum(b[2] for b in blocks) + len(_boxes(blocks)) * size * 0.6 <= room:
            return size, blocks
    raise DesignError("النص أطول من أن يتسع في تصميم واحد. قسّمه إلى أكثر من بوست")


def _tracked(draw, y, text, font, gap, fill):
    """نص لاتيني بحروف متباعدة في المنتصف."""
    x = 540 - (sum(font.getlength(c) for c in text) + gap * (len(text) - 1)) / 2
    for c in text:
        draw.text((x, y), c, font=font, fill=fill, anchor="lm")
        x += font.getlength(c) + gap


@functools.lru_cache(maxsize=4)
def _feather(canvas, base):
    """خلفية بملمس ريشي: مراوح من خطوط رفيعة فاتحة وغامقة. ثابتة في كل مرة."""
    rng = random.Random(7)
    width, height = (v * 2 for v in canvas)
    image = Image.new("RGB", (width, height), base)
    draw = ImageDraw.Draw(image, "RGBA")
    step = 400
    centers = [(x + rng.randint(-150, 150), y + rng.randint(-150, 150))
               for y in range(0, height + step, step) for x in range(0, width + step, step)]
    rng.shuffle(centers)
    for cx, cy in centers:
        start, spread = rng.uniform(0, math.tau), rng.uniform(2.2, 4.2)
        radius = rng.uniform(380, 640)
        for _ in range(420):
            angle = start + rng.uniform(0, spread)
            length = radius * rng.uniform(0.82, 1.0)
            bend = rng.uniform(0.1, 0.25)
            points = [(cx + math.cos(angle + bend * t) * length * t,
                       cy + math.sin(angle + bend * t) * length * t) for t in (0.08, 0.4, 0.7, 1.0)]
            tone = (250, 248, 243, rng.randint(30, 65)) if rng.random() < 0.6 else \
                   (188, 180, 164, rng.randint(12, 28))
            draw.line(points, fill=tone, width=rng.randint(2, 4), joint="curve")
    return image.filter(ImageFilter.GaussianBlur(2.2)).resize(canvas, Image.LANCZOS)


def render(text, color, size_key="1350", max_size=DEFAULT_FONT_SIZE, font=None,
           date="", highlight=None):
    theme = THEMES[color]
    width, height = canvas = SIZES[size_key]
    ink_color, deco = theme["ink"], theme["deco"] + (255,)
    mark_color = (theme["mark"] if theme.get("fixed_mark") else highlight or theme["mark"]) + (225,)
    size, blocks = layout(parse(text, font), size_key, max_size, font)

    if theme.get("texture"):
        image = _feather(canvas, theme["bg"]).convert("RGBA")
    else:
        image = Image.new("RGBA", canvas, theme["bg"] + (255,))
    marks = Image.new("RGBA", canvas, (0, 0, 0, 0))
    ink = Image.new("RGBA", canvas, ink_color + (0,))
    mark_draw, draw = ImageDraw.Draw(marks), ImageDraw.Draw(ink)

    boxes = _boxes(blocks)
    pad = size * 0.3
    total = sum(b[2] for b in blocks) + len(boxes) * pad * 2
    bottom = SAFE.get(size_key, (MARGIN_TOP, FOOTER_SPACE))[1]
    y = min((height - total) / 2, height - bottom - total)

    for i, (kind, data, block_h, _) in enumerate(blocks):
        for start, end in boxes:
            if i == start:
                widest = max(sum(map(b[1][2].width, row)) for b in blocks[start:end] for row in b[1][0])
                box_bottom = y + sum(b[2] for b in blocks[start:end]) + pad * 2 - size * 0.1
                mark_draw.rounded_rectangle(
                    (540 - widest / 2 - size, y + size * 0.1, 540 + widest / 2 + size, box_bottom),
                    radius=size * 0.45, fill=mark_color)
                y += pad
        mid = y + block_h / 2
        if kind == "L":
            r, k = size * 0.22, size * 0.05
            for a, b in ((410, 512), (568, 670)):
                draw.rectangle((a, mid - 1, b, mid + 1), fill=deco)
            draw.polygon([(540, mid - r), (540 + k, mid - k), (540 + r, mid), (540 + k, mid + k),
                          (540, mid + r), (540 - k, mid + k), (540 - r, mid), (540 - k, mid - k)],
                         fill=deco)
        elif kind == "DS":
            h, w = size * 0.5, size * 0.35
            draw.line((540, mid - h, 540, mid + h), fill=deco, width=3)
            draw.line((540 - w, mid + h - w, 540, mid + h, 540 + w, mid + h - w),
                      fill=deco, width=3, joint="curve")
        elif kind == "T":
            _tracked(draw, mid, date, data, data.size * 0.28, ink_color + (255,))
        else:
            rows, base, fonts, step, _boxed = data
            for n, row in enumerate(rows):
                _draw_row(draw, mark_draw, row, base, fonts, y + step * (n + 0.5), ink_color, mark_color)
        y += block_h
        if any(i == end - 1 for _, end in boxes):
            y += pad

    footer = ImageFont.truetype(str(LATIN), 28)
    _tracked(draw, height - (bottom - 85), USERNAME, footer, 14, ink_color + (150,))
    image.alpha_composite(marks)
    image.alpha_composite(ink)
    return image.convert("RGB")


def _draw_row(draw, mark_draw, row, base, fonts, mid, ink_color, mark_color):
    size = fonts.regular.size
    items = visual_order(row, base)
    widths = [fonts.width((t[0], t[1], d)) for t, d in items]
    x = (1080 - sum(widths)) / 2
    spans, open_spans = [], {}
    for (token, d), w in zip(items, widths):
        for mark in ("H", "J", "B", "U"):
            if mark in token[1]:
                open_spans.setdefault(mark, [x, x])[1] = x + w
            elif mark in open_spans:
                spans.append((mark, *open_spans.pop(mark)))
        if token[2] != "space":
            font = fonts.get(token[1])
            ascent, descent = font.getmetrics()
            draw.text((x, mid - (ascent + descent) / 2 + ascent), token[0], font=font,
                      fill=ink_color + (255,), anchor="ls", direction="ltr" if d == "L" else "rtl")
        x += w
    spans.extend((mark, *span) for mark, span in open_spans.items())

    boxed_line = all("B" in t[1] for t in row if t[2] != "space")
    for mark, left, right in spans:
        wide = (left - size * 0.18, right + size * 0.18)
        if mark == "H":
            mark_draw.rounded_rectangle((wide[0], mid - size * 0.74, wide[1], mid + size * 0.74),
                                        radius=size * 0.32, fill=mark_color)
        elif mark == "J":
            mark_draw.rectangle((wide[0], mid, wide[1], mid + size * 0.66), fill=mark_color)
        elif mark == "B" and not boxed_line:  # [B] على كلمة داخل سطر
            mark_draw.rectangle((wide[0], mid - size * 0.74, wide[1], mid + size * 0.74), fill=mark_color)
        elif mark == "U":
            y = mid + size * 0.62
            draw.rectangle((left, y, right, y + max(2, size // 16)), fill=ink_color + (255,))


def render_story_repost(text, color, **options):
    """استوري 9:16: صورة البوست نفسها كبطاقة وسط خلفية داكنة، مثل إعادة النشر."""
    post = render(text, color, **options).convert("RGB")
    width, height = SIZES["story"]
    card_w = int(width * 0.9)
    card_h = int(post.height * card_w / post.width)
    if card_h > height - 500:
        card_h = height - 500
        card_w = int(post.width * card_h / post.height)
    post = post.resize((card_w, card_h), Image.LANCZOS)
    theme = THEMES[color]
    bg = tuple(int(c * 0.45) for c in theme["bg"]) if sum(theme["bg"]) > 300 else (14, 14, 16)
    canvas = Image.new("RGB", (width, height), bg)
    mask = Image.new("L", post.size, 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, card_w - 1, card_h - 1), radius=44, fill=255)
    canvas.paste(post, ((width - card_w) // 2, (height - card_h) // 2), mask)
    return canvas


def render_set(text, **options):
    """كل التصاميم: {اللون: بايتات PNG}."""
    result = {}
    for color in THEMES:
        buf = io.BytesIO()
        render(text, color, **options).save(buf, "PNG", optimize=True)
        result[color] = buf.getvalue()
    return result


MAX_FONT_FILES = 6  # لكل مستخدم


def add_font(filename, data, owner=""):
    """يحفظ خطاً أرسلته للبوت ويرجع مساره داخل مجلد الخطوط. لكل مستخدم مجلده."""
    stem = re.sub(r"[^\w\-]+", "_", Path(filename).stem).strip("_")[:40] or "font"
    suffix = Path(filename).suffix.lower()
    if suffix not in (".ttf", ".otf"):
        raise DesignError("أرسل ملف خط بصيغة TTF أو OTF")
    try:
        cmap = TTFont(io.BytesIO(data)).getBestCmap()
        ImageFont.truetype(io.BytesIO(data), 40).getbbox("بسم")
    except Exception:
        raise DesignError("الملف ليس خطاً صالحاً")
    if not all(ord(c) in cmap for c in "ابجدهوزحطيكلمنسعفصقرشت"):
        raise DesignError("هذا الخط لا يدعم الحروف العربية")
    folder = CUSTOM_DIR / str(owner) if owner else CUSTOM_DIR
    folder.mkdir(parents=True, exist_ok=True)
    (folder / (stem + suffix)).write_bytes(data)
    if owner:  # نحذف الأقدم حتى لا يمتلئ القرص
        files = sorted(folder.iterdir(), key=lambda p: p.stat().st_mtime, reverse=True)
        for old in files[MAX_FONT_FILES:]:
            old.unlink(missing_ok=True)
    return f"{owner}/{stem}{suffix}" if owner else stem + suffix


def parse_posts(content):
    """يقرأ ملف TXT. يرفض أي نص خارج [POST] حتى لا يضيع شيء بصمت."""
    content = content.lstrip("\ufeff").replace("\r\n", "\n")
    block = re.compile(r"\[POST\](.*?)\[/POST\]", re.S)
    posts = [m.strip() for m in block.findall(content)]
    if not posts:
        raise DesignError("لم أجد أي بوست بين [POST] و [/POST]")
    if block.sub("", content).strip() or any("[POST]" in p for p in posts):
        raise DesignError("يوجد نص خارج العلامات أو علامة [POST] بدون إغلاق")
    return posts
