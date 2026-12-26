"""Render teaching specimens from the actual shaped outlines, including contextual joins."""
from argparse import ArgumentParser
from html import escape
from io import BytesIO
from math import ceil

from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.ttLib import TTFont
import uharfbuzz as hb

from lettering import ROOT, content
from make_extended_font import AFFRICATES, BASE

LETTERS = "аэиоупбтквсмнрл"
PRINT, HAND = "BloomNarrow", "FlowNarrow"


class Plate:
    def __init__(self, title, width, height, *, en=None):
        language = ' id="en"' if en else ''
        if en:
            title = f"{title} / {en}"
        self.items = [f'<svg xmlns="http://www.w3.org/2000/svg"{language} width="{width}" height="{height}" '
                      f'viewBox="0 0 {width} {height}" role="img" aria-labelledby="title">',
                      f'<title id="title">{escape(title)}</title>',
                      f'<rect width="{width}" height="{height}" rx="18" fill="#faf7ed"/>']
        if en:
            # The #en fragment also works in a standalone workbook's data URL.
            self.items.append('<style>.en,#en:target .ru{display:none}#en:target .en{display:inline}</style>')
        self.faces = {}
        for family in (PRINT, HAND):
            data = content(family)
            self.faces[family] = hb.Font(hb.Face(data)), TTFont(BytesIO(data))

    def label(self, x, y, text, size, color="#395f55", *, en=None):
        captions = (("ru", text), ("en", en)) if en else (("", text),)
        for language, caption in captions:
            style = f' class="{language}"' if language else ""
            self.items.append(f'<text{style} x="{x}" y="{y}" text-anchor="middle" fill="{color}" '
                              f'font-family="Arial,sans-serif" font-size="{size}">{escape(caption)}</text>')

    def word(self, x, y, text, size, face, color):
        font, tt = self.faces[face]
        buf = hb.Buffer()
        buf.add_str(text)
        buf.guess_segment_properties()
        hb.shape(font, buf)
        width = sum(p.x_advance for p in buf.glyph_positions)
        scale = size / font.face.upem
        self.items.append(f'<g fill="{color}" transform="translate({x} {y}) scale({scale} {-scale}) '
                          f'translate({-width / 2} 0)"><title>{escape(text)}</title>')
        glyphs = tt.getGlyphSet()
        advance = 0
        for info, pos in zip(buf.glyph_infos, buf.glyph_positions, strict=True):
            if not info.codepoint:
                raise ValueError((face, text))
            pen = SVGPathPen(glyphs)
            glyphs[tt.getGlyphName(info.codepoint)].draw(pen)
            if path := pen.getCommands():
                self.items.append(f'<path transform="translate({advance + pos.x_offset} {pos.y_offset})" d="{path}"/>')
            advance += pos.x_advance
        self.items.append('</g>')

    def render(self):
        return "\n".join([*self.items, "</svg>", ""])


def chart():
    p = Plate("Буквы Laiu · печать, рукопись и долгота", 720, 840, en="Laiu letters · print, handwriting and length")
    p.label(360, 48, "Письмо Laiu", 32, "#153a34", en="Laiu script")
    p.label(242, 89, "Печатный", 25, "#11584b", en="Print")
    p.label(476, 89, "Рукописный сжатый", 25, "#9d462d", en="Narrow handwriting")
    for i, letter in enumerate(LETTERS):
        x, y = 88 + 136 * (i % 5), 113 + 145 * (i // 5)
        p.items.append(f'<rect x="{x-63}" y="{y}" width="126" height="135" rx="12" fill="#ffffff"/>')
        p.label(x, y+34, letter, 29)
        p.word(x-29, y+99, letter, 59, PRINT, "#11584b")
        p.word(x+29, y+99, letter, 59, HAND, "#9d462d")
    p.label(360, 594, "Один звук · одна дуга · две дуги", 26, en="One sound · one arc · two arcs")
    for i, term in enumerate(("и", "ии", "иии", "и ки.", "ии ки.")):
        x = 88 + 136 * i
        p.word(x, 678, term, 54, PRINT, "#11584b")
        p.word(x, 759, term, 54, HAND, "#9d462d")
        p.label(x, 813, term, 28)
    return p.render()


def banner():
    p = Plate("Название Laiu · печать и рукопись", 560, 140)
    p.word(140, 96, "лаиу", 92, PRINT, "#11584b")
    p.word(420, 96, "лаиу", 92, HAND, "#9d462d")
    return p.render()


def names():
    sections = (
        ("Основные звуки Laiu", "Basic Laiu sounds", tuple(BASE), 5),
        ("Другие гласные", "Other vowels", "ɪyɨɯeøœəæɑɔʊ", 4),
        ("Другие согласные", "Other consonants", "dɡzfʃʒɕʑʂʐʈɖθðxɣɸβʔhŋɲjwɹɻɾʁ", 4),
        ("Слитные согласные", "Affricates", tuple("͡".join(pair) for pair in AFFRICATES), 4),
    )
    height = 80 + sum(62 + 150 * ceil(len(sounds) / columns) for _, _, sounds, columns in sections)
    p = Plate("Произношение имён · знаки МФА в Bloom Narrow", 720, height,
              en="Name pronunciation · IPA symbols in Bloom Narrow")
    p.label(360, 48, "Имена · МФА в Bloom Narrow", 32, "#153a34", en="Names · IPA in Bloom Narrow")
    top = 60
    for heading, en, sounds, columns in sections:
        p.label(360, top + 44, heading, 28, en=en)
        top += 62
        step = 680 // columns
        for i, sound in enumerate(sounds):
            x, y = 20 + step // 2 + step * (i % columns), top + 150 * (i // columns)
            p.items.append(f'<rect x="{x-step//2+5}" y="{y}" width="{step-10}" height="140" rx="12" fill="#ffffff"/>')
            p.word(x, y+73, sound, 61, PRINT, "#11584b")
            p.label(x, y+126, f"[{sound}]", 29, "#9d462d")
        top += 150 * ceil(len(sounds) / columns)
    return p.render()


def output():
    return {"Азбука.svg": chart(), "Название.svg": banner(), "Имена.svg": names()}


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, svg in output().items():
        target = ROOT / "Письмо" / name
        if args.check:
            if target.read_text(encoding="utf-8") != svg:
                raise SystemExit(f"Обновите {name}")
        else:
            target.write_text(svg, encoding="utf-8", newline="\n")
        print(name, len(svg))
