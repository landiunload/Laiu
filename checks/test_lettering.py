"""Check the exact Studio specimens and the width of complete practice turns."""
import base64
import re
import unittest
from xml.etree import ElementTree

import uharfbuzz as hb

from check_fonts import shape
import grammar_reference
import lettering
from make_extended_font import AFFRICATES, BASE, EXTENDED, TIES
from make_lesson_alphabet import output
import study
import trial_lexicon


class Lettering(unittest.TestCase):
    def test_chart_languages(self):
        ns = "{http://www.w3.org/2000/svg}"
        plates = output()
        for name, headings in (
            ("Азбука.svg", ["Laiu script", "Print", "Narrow handwriting", "One sound · one arc · two arcs"]),
            ("Имена.svg", ["Names · IPA in Bloom Narrow", "Basic Laiu sounds", "Other vowels",
                           "Other consonants", "Affricates"]),
        ):
            svg = ElementTree.fromstring(plates[name])
            self.assertEqual(svg.get("id"), "en")
            ru = svg.findall(ns + 'text[@class="ru"]')
            en = svg.findall(ns + 'text[@class="en"]')
            self.assertEqual([t.text for t in en], headings)
            self.assertEqual([(t.get("x"), t.get("y")) for t in ru],
                             [(t.get("x"), t.get("y")) for t in en])

    def test_ipa_chart(self):
        svg = ElementTree.fromstring(output()["Имена.svg"])
        ns = "{http://www.w3.org/2000/svg}"
        expected = {*BASE, *EXTENDED, *("͡".join(pair) for pair in AFFRICATES)}
        samples = svg.findall(ns + "g")
        self.assertCountEqual([g.findtext(ns + "title") for g in samples], expected)
        captions = [t.text for t in svg.findall(ns + "text") if t.text.startswith("[")]
        self.assertEqual(captions, [f"[{g.findtext(ns + 'title')}]" for g in samples])
        outlines = [g.find(ns + "path").get("d") for g in samples]
        self.assertEqual(len(set(outlines)), 63)

    def test_examples_are_current(self):
        for name, svg in output().items():
            self.assertEqual((lettering.ROOT / "Письмо" / name).read_text(encoding="utf-8"), svg)
        expected = [lettering.content(f) for f in lettering.FACES]
        for page in [study.render(*study.build()), grammar_reference.render(), trial_lexicon.render({})]:
            fonts = re.findall(r'data:font/ttf;base64,([A-Za-z0-9+/=]+)', page)
            self.assertEqual([base64.b64decode(blob, validate=True) for blob in fonts], expected)

    def test_ipa_letters_and_tied_pairs(self):
        for family in ("BloomNarrow", "MonoNarrow"):
            font = hb.Font(hb.Face(lettering.content(family)))
            signs = {shape(font, s) for s in [*BASE, *EXTENDED]}
            self.assertEqual(len(signs), 55)
            for pair in AFFRICATES:
                upper, lower = [shape(font, tie.join(pair)) for tie in TIES]
                self.assertEqual(upper, lower)
                self.assertEqual(len(shape(font, pair)), 2)
                self.assertNotIn(upper, signs)
                signs.add(upper)
            self.assertTrue(all(len(g) == 1 and g[0] != 0 for g in signs))

    def test_turn_width(self):
        scenes = study.build()[1]["scenes"]
        texts = [text for scene in scenes for text, *_ in scene]
        self.assertEqual(len(texts), 200)
        hand = []
        for face, count, total in (("Hand", 2533, 1678.285), ("Compact", 2314, 1574.455),
                                   ("BloomNarrow-Regular", 2533, 1110.044),
                                   ("FlowNarrow-Regular", 2533, 1020.660),
                                   ("MonoNarrow-Regular", 2533, 1686.978)):
            path = lettering.ROOT / "Письмо" / ("Laiu" + face + ".ttf")
            font = hb.Font(hb.Face(path.read_bytes()))
            widths, glyphs = [], 0
            for line in texts:
                buffer = hb.Buffer()
                buffer.add_str(line)
                buffer.guess_segment_properties()
                hb.shape(font, buffer)
                self.assertTrue(all(info.codepoint for info in buffer.glyph_infos), line)
                widths.append(sum(p.x_advance for p in buffer.glyph_positions) / font.face.upem)
                glyphs += len(buffer.glyph_infos)
            self.assertEqual(glyphs, count)
            self.assertAlmostEqual(sum(widths), total, places=3)
            if face == "Hand":
                hand = widths
            if face.startswith(("Bloom", "Flow")):
                self.assertTrue(all(w < old for w, old in zip(widths, hand, strict=True)))
