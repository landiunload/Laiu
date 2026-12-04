"""Check how HarfBuzz renders the Laiu fonts."""

from itertools import chain, groupby, product
from pathlib import Path

import uharfbuzz as hb
from fontTools.pens.recordingPen import RecordingPen
from fontTools.ttLib import TTFont
from make_extended_font import AFFRICATES, BASE, EXTENDED, TIES


ROOT = Path(__file__).resolve().parents[1]
ALPHABET = "аэиоупбтквсмнрл"
JOINED_PAIRS = ("ки", "ли", "эм", "вэ", "лу")


def shape(font, text):
    buffer = hb.Buffer()
    buffer.add_str(text)
    buffer.guess_segment_properties()
    hb.shape(font, buffer)
    return tuple(item.codepoint for item in buffer.glyph_infos)


def check_font(path, hand=None):
    font = hb.Font(hb.Face(path.read_bytes()))
    signatures = {}
    for letter, count in product(ALPHABET, range(1, 4)):
        text = letter * count
        glyphs = shape(font, text)
        if len(glyphs) != 1 or glyphs[0] == 0:
            raise ValueError(f"{path.name}: «{text}» должно отображаться одним знаком")
        if glyphs in signatures.values():
            raise ValueError(f"{path.name}: «{text}» использует уже занятый знак")
        signatures[text] = glyphs

    joined = {}
    if hand is not None:
        for text, glyphs in signatures.items():
            if shape(hand, text) != glyphs:
                raise ValueError(f"{path.name}: базовый знак «{text}» должен совпадать с Laiu Hand")
        for text in JOINED_PAIRS:
            glyphs = shape(font, text)
            if len(glyphs) != 1 or glyphs in [*signatures.values(), *joined.values(), (0,)]:
                raise ValueError(f"{path.name}: «{text}» должно получить отдельную связку")
            if font.get_glyph_h_advance(glyphs[0]) >= sum(
                hand.get_glyph_h_advance(glyph) for glyph in shape(hand, text)
            ):
                raise ValueError(f"{path.name}: связка «{text}» должна быть уже двух знаков")
            joined[text] = glyphs

    examples = (
        *ALPHABET.upper(), "ии", "иИ", "ИиИ", "киив", "арри", "и ии", "куа а",
        "кки", "ллии", "эМлИ", "кики", "л и", "э,м", "к.и", "кИ эМ",
        "киэвэ", "мэруэвэам", "авэ", "сулавэ", "вэм", "вЭм", "ввэ", "вээ", "в э", "в,э", "вэ эм",
        "лу", "лУ", "лулу", "ролу", "луви", "ллу", "луу", "л у", "л.у", "лу лу",
    )
    triples = ("".join(letters) for letters in product(ALPHABET, repeat=3))
    for text in chain(examples, triples):
        runs = iter("".join(run) for _, run in groupby(text.lower()))
        first = next(runs, None)
        expected = []
        while first is not None:
            second = next(runs, None)
            pair = first + (second or "")
            if pair in joined:
                expected.extend(joined[pair])
                first = next(runs, None)
            else:
                expected.extend(signatures[first] if first in signatures else shape(font, first))
                first = second
        if shape(font, text) != tuple(expected):
            raise ValueError(f"{path.name}: неожиданное начертание «{text}»")
    print(f"{path.name}: {len(signatures)} базовых форм и {len(joined)} связок, регистр и границы проверены.")
    return font


def check_extended(path, hand):
    font = hb.Font(hb.Face(path.read_bytes()))
    base = {sound: shape(hand, letter) for sound, letter in BASE.items()}
    if any(shape(font, sound) != glyph for sound, glyph in base.items()):
        raise ValueError(f"{path.name}: базовые звуки должны сохранять начертания Laiu Hand")
    extra = {sound: shape(font, sound) for sound in EXTENDED}
    glyphs = [*base.values(), *extra.values()]
    if any(len(glyph) != 1 or glyph[0] == 0 for glyph in glyphs) or len(set(glyphs)) != len(glyphs):
        raise ValueError(f"{path.name}: каждому звуку нужен свой знак")
    outlines = set()
    with TTFont(path) as source:
        glyph_set = source.getGlyphSet()
        for (glyph_id,) in glyphs:
            pen = RecordingPen()
            glyph_set[source.getGlyphName(glyph_id)].draw(pen)
            outline = tuple(pen.value)
            if not outline or outline in outlines:
                raise ValueError(f"{path.name}: разные знаки должны различаться по форме")
            outlines.add(outline)
    pairs = product({**base, **extra}.items(), repeat=2)
    if any(shape(font, left + right) != left_glyph + right_glyph
           for (left, left_glyph), (right, right_glyph) in pairs):
        raise ValueError(f"{path.name}: знаки в записи МФА должны сохраняться по отдельности")
    if any(shape(font, letter) != (0,) for letter in ALPHABET):
        raise ValueError(f"{path.name}: расширение не должно подменять основной шрифт")
    joined = set()
    for pair in AFFRICATES:
        upper, lower = (shape(font, tie.join(pair)) for tie in TIES)
        if len(upper) != 1 or upper in (*glyphs, (0,)) or upper != lower or upper in joined:
            raise ValueError(f"{path.name}: паре «{pair}» нужна своя связка для обеих дуг")
        for tie in TIES:
            spaced = tie.join(pair) + " " + tie.join(pair)
            if shape(font, spaced) != upper + shape(font, " ") + upper:
                raise ValueError(f"{path.name}: связка «{pair}» должна сохранять границы слов")
            if shape(font, tie.join(pair) + "ʰ") != upper + shape(font, "ʰ"):
                raise ValueError(f"{path.name}: связка «{pair}» должна сохраняться перед знаком придыхания")
        if font.get_glyph_h_advance(upper[0]) >= sum(font.get_glyph_h_advance(g) for g in shape(font, pair)):
            raise ValueError(f"{path.name}: связка «{pair}» должна быть уже двух знаков")
        joined.add(upper)
    print(f"{path.name}: {len(base)} основных знаков, {len(extra)} расширенных и {len(joined)} связок МФА.")


if __name__ == "__main__":
    directory = ROOT / "Письмо"
    check_font(directory / "Laiu.ttf")
    hand_font = check_font(directory / "LaiuHand.ttf")
    check_font(directory / "LaiuCompact.ttf", hand_font)
    check_extended(directory / "LaiuExtended.ttf", hand_font)
