"""Build Laiu Extended from the existing hand-lettered shapes."""

import argparse
from base64 import b64encode
from io import BytesIO
import json
from pathlib import Path

from fontTools.feaLib.builder import addOpenTypeFeaturesFromString
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from fontTools.pens.ttGlyphPen import TTGlyphPen
from fontTools.ttLib import TTFont


SCRIPT = Path(__file__).resolve().parents[1] / "Письмо"
BASE = dict(zip("aɛioupbtkvsmnrl", "аэиоупбтквсмнрл", strict=True))
EXTENDED = {
    "d": ("т", "voice"),
    "ɡ": ("к", "voice"),
    "z": ("с", "voice"),
    "f": ("в", "voice"),
    "ʃ": ("с", "back"),
    "ʒ": ("с", "back_voice"),
    "ŋ": ("н", "back"),
    "j": ("и", "glide"),
    "w": ("у", "glide"),
    "ɹ": ("р", "glide"),
    "ɲ": ("н", "glide"),
    "ɕ": ("с", "glide"),
    "ʑ": ("с", "glide_voice"),
    "y": ("и", "round"),
    "ø": ("э", "round"),
}
AFFRICATES = {
    "ts": "ts.join", "dz": "dz.join", "tʃ": "tsh.join",
    "dʒ": "dzh.join", "tɕ": "tsoft.join", "dʑ": "dsoft.join",
}
TIES = {"͡": "tie.above", "͜": "tie.below"}
LABELS = {
    "voice": "Точка · звонкость",
    "back": "Штрих · язык дальше назад",
    "back_voice": "Штрих и точка",
    "glide": "Кольцо · плавный или мягкий звук",
    "glide_voice": "Кольцо и точка · мягкая звонкая согласная",
    "round": "Чаша · округление губ",
}
GROUPS = (
    ("Точка · меняется звонкость", ("voice",)),
    ("Штрих · язык дальше назад", ("back", "back_voice")),
    ("Кольцо · плавный или мягкий звук", ("glide", "glide_voice")),
    ("Чаша · округляются губы", ("round",)),
)


def circle(pen, x, y, radius, clockwise=True):
    bend = radius if clockwise else -radius
    pen.moveTo((x + radius, y))
    for dx, dy, end_x, end_y in (
        (radius, -bend, 0, -bend), (-radius, -bend, -radius, 0),
        (-radius, bend, 0, bend), (radius, bend, radius, 0),
    ):
        pen.qCurveTo((x + dx, y + dy), (x + end_x, y + end_y))
    pen.closePath()


def stroke(pen, x, y):
    pen.moveTo((x - 67, y + 18))
    pen.lineTo((x + 67, y + 18))
    pen.qCurveTo((x + 91, y + 18), (x + 91, y))
    pen.qCurveTo((x + 91, y - 18), (x + 67, y - 18))
    pen.lineTo((x - 67, y - 18))
    pen.qCurveTo((x - 91, y - 18), (x - 91, y))
    pen.qCurveTo((x - 91, y + 18), (x - 67, y + 18))
    pen.closePath()


def cup(pen, x, y):
    pen.moveTo((x - 69, y + 19))
    pen.lineTo((x - 43, y + 19))
    pen.qCurveTo((x - 43, y - 8), (x, y - 8))
    pen.qCurveTo((x + 43, y - 8), (x + 43, y + 19))
    pen.lineTo((x + 69, y + 19))
    pen.qCurveTo((x + 69, y - 34), (x, y - 34))
    pen.qCurveTo((x - 69, y - 34), (x - 69, y + 19))
    pen.closePath()


def add_mark(pen, family, x, y):
    if family in {"voice", "back_voice"}:
        circle(pen, x + (111 if family == "back_voice" else 38), y, 35)
    if family in {"back", "back_voice"}:
        stroke(pen, x - (67 if family == "back_voice" else 26), y)
    if family == "glide_voice":
        circle(pen, x + 102, y, 35)
        x -= 92
    if family in {"glide", "glide_voice"}:
        circle(pen, x, y, 58)
        circle(pen, x, y, 30, clockwise=False)
    if family == "round":
        cup(pen, x, y)


def draw_tie(pen, start, end, y, bend):
    middle = (start + end) / 2
    pen.moveTo((start, y + 20))
    pen.qCurveTo((middle, y + bend + 20), (end, y + 20))
    pen.lineTo((end, y - 20))
    pen.qCurveTo((middle, y + bend - 20), (start, y - 20))
    pen.closePath()


def add_affricates(font, cmap):
    glyphs = font["glyf"]
    metrics = font["hmtx"].metrics
    for symbol, name in TIES.items():
        pen = TTGlyphPen(font.getGlyphSet())
        y, bend = (670, 125) if symbol == "͡" else (-130, -110)
        draw_tie(pen, -180, 160, y, bend)
        glyph = pen.glyph()
        glyph.recalcBounds(glyphs)
        glyphs[name] = glyph
        metrics[name] = (0, glyph.xMin)
        cmap[ord(symbol)] = name

    rules = []
    for (first, second), name in AFFRICATES.items():
        left, right = cmap[ord(first)], cmap[ord(second)]
        left_width = metrics[left][0] * .76
        advance = round(left_width + metrics[right][0] * .76)
        pen = TTGlyphPen(font.getGlyphSet())
        glyphs[left].draw(TransformPen(pen, (.76, 0, 0, .88, 0, 0)), glyphs)
        glyphs[right].draw(TransformPen(pen, (.76, 0, 0, .88, left_width, 0)), glyphs)
        draw_tie(pen, left_width * .45, left_width + (advance - left_width) * .55, -154, -104)
        glyph = pen.glyph()
        glyph.recalcBounds(glyphs)
        glyphs[name] = glyph
        metrics[name] = (advance, glyph.xMin)
        rules.extend(f"sub {left} {tie} {right} by {name};" for tie in TIES.values())
    return "\n".join(rules)


def build_font():
    font = TTFont(SCRIPT / "LaiuHand.ttf", recalcTimestamp=False)
    source = font.getBestCmap()
    cmap = {ord(sound): source[ord(letter)] for sound, letter in BASE.items()}
    cmap[ord(" ")] = source[ord(" ")]
    glyphs = font["glyf"]
    for sound, (letter, family) in EXTENDED.items():
        base_name = source[ord(letter)]
        base = glyphs[base_name]
        pen = TTGlyphPen(font.getGlyphSet())
        base.draw(pen, glyphs)
        add_mark(pen, family, (base.xMin + base.xMax) // 2, base.yMin - 105)
        name = f"ipa{ord(sound):04X}"
        glyph = pen.glyph()
        glyph.recalcBounds(glyphs)
        glyphs[name] = glyph
        font["hmtx"].metrics[name] = (font["hmtx"].metrics[base_name][0], glyph.xMin)
        cmap[ord(sound)] = name
    rules = add_affricates(font, cmap)
    font.setGlyphOrder(font.getGlyphOrder())
    for table in font["cmap"].tables:
        table.cmap = cmap.copy()

    # Replace the donor's repeat rules with ligatures triggered by an explicit IPA tie.
    del font["GSUB"]
    addOpenTypeFeaturesFromString(font, f"feature rlig {{ {rules} }} rlig;")
    font["hhea"].descent = min(font["hhea"].descent, -255)
    font["OS/2"].sTypoDescender = min(font["OS/2"].sTypoDescender, -255)
    font["OS/2"].usWinDescent = max(font["OS/2"].usWinDescent, 255)
    font["OS/2"].recalcUnicodeRanges(font)
    names = {1: "Laiu Extended", 3: "LaiuExtended-Regular-1", 4: "Laiu Extended Regular", 6: "LaiuExtended-Regular"}
    for record in font["name"].names:
        if record.nameID in names:
            record.string = names[record.nameID].encode(record.getEncoding())
    return font


def build_preview(font):
    glyphs = font.getGlyphSet()
    cmap = font.getBestCmap()

    def group(title, forms, columns, top):
        pieces = [f'<text x="27" y="{top - 10}" font-size="17" font-weight="650">{title}</text>']
        wide = columns == 3
        step, width, scale = (210, 198, .082) if wide else (157, 145, .092)
        for index, (sound, name, label, detail) in enumerate(forms):
            x = 26 + index % columns * step
            y = top + index // columns * 116
            baseline = y + (50 if wide else 61)
            pen = SVGPathPen(glyphs)
            glyphs[name].draw(pen)
            pieces.append(
                f'<g><title>{detail}</title>'
                f'<rect x="{x}" y="{y}" width="{width}" height="107" rx="12" fill="#fffcf6"/>'
                f'<path transform="translate({x + 29} {baseline}) scale({scale} {-scale})"'
                f' d="{pen.getCommands()}" fill="#52364e"/>'
                f'<text x="{x + 16}" y="{y + 89}" font-size="21">[{sound}]</text>'
                f'<text x="{x + 90 if wide else x + 74}" y="{y + 90}" font-size="16" fill="#625346">{label}</text></g>'
            )
        return pieces, top + (len(forms) - 1) // columns * 116 + 145

    rows = []
    top = 130
    for title, families in GROUPS:
        forms = [(sound, cmap[ord(sound)], f"от {letter}", LABELS[family])
                 for sound, (letter, family) in EXTENDED.items() if family in families]
        pieces, top = group(title, forms, 4, top)
        rows.extend(pieces)
    tied = [(f"{first}͡{second}", name, f"[{first}] и [{second}]", "Один звук с двумя частями")
            for (first, second), name in AFFRICATES.items()]
    pieces, top = group("Слитные согласные · общая дуга снизу", tied, 3, top)
    rows.extend(pieces)
    height = top - 12
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="680" height="{height}" viewBox="0 0 680 {height}"'
        ' role="img" aria-labelledby="title description">\n'
        '<title id="title">Расширенные знаки Laiu</title>\n'
        '<desc id="description">Расширенные знаки и шесть знаков для слитных согласных с обозначениями МФА.</desc>\n'
        f'<rect width="680" height="{height}" fill="#f5eee3"/>\n'
        '<g font-family="Segoe UI, Arial, sans-serif" fill="#302822">\n'
        '<text x="26" y="58" font-family="Georgia, serif" font-size="37" font-weight="650">Расширенные знаки Laiu</text>\n'
        '<text x="27" y="85" font-size="16" fill="#625346">Вставки с иностранным произношением</text>\n'
        + "\n".join(rows)
        + "\n</g>\n</svg>\n"
    ).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the generated files")
    check = parser.parse_args().check
    font = build_font()
    compiled = BytesIO()
    font.save(compiled)
    data = compiled.getvalue()
    browser = {
        "glyphs": "".join(BASE) + "".join(EXTENDED),
        "joined": [tie.join(pair) for pair in AFFRICATES for tie in TIES],
        "font": b64encode(data).decode("ascii"),
    }
    files = {
        "LaiuExtended.ttf": data,
        "Расширение.svg": build_preview(font),
        "Расширение.js": ("window.laiuExtended = " + json.dumps(browser, ensure_ascii=False) + ";\n").encode("utf-8"),
    }
    for name, data in files.items():
        path = SCRIPT / name
        if check:
            if not path.is_file() or path.read_bytes() != data:
                raise SystemExit(f"{name}: regenerate with python checks/make_extended_font.py")
        else:
            path.write_bytes(data)


if __name__ == "__main__":
    main()
