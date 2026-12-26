"""Audit the offline phrase checker and recover words from actual font glyph IDs."""
from pathlib import Path
import subprocess
import unittest

from fontTools.pens.recordingPen import DecomposingRecordingPen
from fontTools.ttLib import TTFont
import uharfbuzz as hb

from check_fonts import ALPHABET, JOINED_PAIRS, shape
from input_trials import ROOT, TARGET, render
from sense_frequency import inventory


class Input(unittest.TestCase):
    def test_trial_sync(self):
        self.assertEqual(TARGET.read_text(encoding="utf-8"), render())

    def test_checker(self):
        subprocess.run(["node", str(Path(__file__).with_name("input_check.mjs"))],
                       cwd=ROOT, timeout=30, check=True)

    def test_recover_canonical_forms(self):
        words = inventory()
        for font_name in ("Laiu", "LaiuHand", "LaiuCompact", "LaiuBloomNarrow-Regular",
                          "LaiuFlowNarrow-Regular", "LaiuMonoNarrow-Regular"):
            path = ROOT / "Письмо" / (font_name + ".ttf")
            font = hb.Font(hb.Face(path.read_bytes()))
            # Infer only letters, repeat marks and the five documented ties.
            units = [("", c*n, "") for c in ALPHABET for n in range(1, 4)]
            if font_name == "LaiuFlowNarrow-Regular":
                # Surround the unit with unlike letters to probe all four positions.
                for _, unit, _ in units.copy():
                    edge = "а" if unit[0] == "и" else "и"
                    units.extend([(edge, unit, ""), ("", unit, edge), (edge, unit, edge)])
            if font_name == "LaiuCompact":
                units.extend(("", pair, "") for pair in JOINED_PAIRS)
            inverse = {}
            with TTFont(path) as tt:
                drawings = set()
                glyph_set = tt.getGlyphSet()
                for left, unit, right in units:
                    codes = shape(font, left + unit + right)
                    self.assertEqual(len(codes), 1 + len(left) + len(right))
                    glyph = codes[len(left)]
                    self.assertNotEqual(glyph, 0)
                    self.assertNotIn(glyph, inverse)
                    inverse[glyph] = unit
                    pen = DecomposingRecordingPen(glyph_set)
                    glyph_set[tt.getGlyphName(glyph)].draw(pen)
                    self.assertTrue(pen.value)
                    self.assertNotIn(tuple(pen.value), drawings)
                    drawings.add(tuple(pen.value))
            seen = set()
            for word in words:
                glyphs = shape(font, word)
                self.assertEqual(shape(font, word.upper()), glyphs)
                self.assertEqual("".join(inverse[g] for g in glyphs), word)
                self.assertNotIn(glyphs, seen)
                seen.add(glyphs)
            self.assertEqual(len(seen), 830)


if __name__ == "__main__":
    unittest.main()
