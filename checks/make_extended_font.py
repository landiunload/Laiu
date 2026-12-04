"""Build Laiu Extended from the existing hand-lettered shapes."""

import argparse
from base64 import b64encode
from io import BytesIO
import json
from pathlib import Path

from fontTools.pens.svgPathPen import SVGPathPen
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
    "y": ("и", "round"),
    "ø": ("э", "round"),
}
LABELS = {
    "voice": "Точка · звонкость",
    "back": "Штрих · язык дальше назад",
    "back_voice": "Штрих и точка",
    "glide": "Кольцо · плавный или мягкий звук",
    "round": "Чаша · округление губ",
}
GROUPS = (
    ("Точка · меняется звонкость", ("voice",)),
    ("Штрих · язык дальше назад", ("back", "back_voice")),
    ("Кольцо · плавный или мягкий звук", ("glide",)),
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
    if family == "glide":
        circle(pen, x, y, 46)
        circle(pen, x, y, 22, clockwise=False)
    if family == "round":
        cup(pen, x, y)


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
    font.setGlyphOrder(font.getGlyphOrder())
    for table in font["cmap"].tables:
        table.cmap = cmap.copy()

    # Plain IPA retains one character per glyph and its existing length signs.
    del font["GSUB"]
    font["hhea"].descent = min(font["hhea"].descent, -220)
    font["OS/2"].sTypoDescender = min(font["OS/2"].sTypoDescender, -220)
    font["OS/2"].usWinDescent = max(font["OS/2"].usWinDescent, 220)
    font["OS/2"].recalcUnicodeRanges(font)
    names = {1: "Laiu Extended", 3: "LaiuExtended-Regular-1", 4: "Laiu Extended Regular", 6: "LaiuExtended-Regular"}
    for record in font["name"].names:
        if record.nameID in names:
            record.string = names[record.nameID].encode(record.getEncoding())
    return font


def build_preview(font):
    glyphs = font.getGlyphSet()
    cmap = font.getBestCmap()
    rows = []
    for row, (title, families) in enumerate(GROUPS):
        y = 130 + row * 145
        rows.append(f'<text x="27" y="{y - 10}" font-size="17" font-weight="650">{title}</text>')
        forms = ((sound, letter, family) for sound, (letter, family) in EXTENDED.items() if family in families)
        for column, (sound, letter, family) in enumerate(forms):
            x = 26 + column * 157
            pen = SVGPathPen(glyphs)
            glyphs[cmap[ord(sound)]].draw(pen)
            rows.append(
                f'<g><title>{LABELS[family]}</title>'
                f'<rect x="{x}" y="{y}" width="145" height="107" rx="12" fill="#fffcf6"/>'
                f'<path transform="translate({x + 29} {y + 61}) scale(.092 -.092)"'
                f' d="{pen.getCommands()}" fill="#52364e"/>'
                f'<text x="{x + 16}" y="{y + 85}" font-size="21">[{sound}]</text>'
                f'<text x="{x + 74}" y="{y + 86}" font-size="16" fill="#625346">от {letter}</text></g>'
            )
    return (
        '<svg xmlns="http://www.w3.org/2000/svg" width="680" height="700" viewBox="0 0 680 700"'
        ' role="img" aria-labelledby="title description">\n'
        '<title id="title">Расширенные знаки Laiu</title>\n'
        '<desc id="description">Тринадцать форм для звуков из других языков с обозначениями МФА.</desc>\n'
        '<rect width="680" height="700" fill="#f5eee3"/>\n'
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
    browser = {"glyphs": "".join(BASE) + "".join(EXTENDED), "font": b64encode(data).decode("ascii")}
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
