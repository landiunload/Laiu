"""Reversible number display, type shaping and paired PUD measurements."""
from itertools import product
import json
import subprocess
from types import SimpleNamespace
import unittest

import length_comparison as lengths
import precision
import pud_laiu as pud


class NumeralDisplay(unittest.TestCase):
    def test_examples(self):
        for original, printed in (
            ("и пи ло ка кити ти.", "и пи ло ка 2 ти."),
            ("«катим ики, катими ики!»", "«17, 107!»"),
            ("катики отик ото", "14005"),
            ("кати па нэ па кити", "1 па 0 па 2"),
            ("катили па отол", "катили па отол"),
            ("катили па нэ", "катили па 0"),
            ("‹Name-123› (кати) ‹A1 B2›.", "‹Name-123› (1) ‹A1 B2›."),
            ("тэ тэр кити эт, китивэ.", "тэ тэр 2 эт, китивэ."),
        ):
            with self.subTest(original=original):
                self.assertEqual(lengths.compact(original), printed)
                self.assertEqual(lengths.expand(printed), original)
                self.assertEqual(lengths.expand(original), original)

    def test_all_places_and_limits(self):
        self.assertEqual(len(lengths.places()), 64)
        for word, value in lengths.places().items():
            self.assertEqual(lengths.expand(str(value)), word)
            self.assertEqual(lengths.compact(word), str(value) if len(str(value)) < len(word) else word)
        self.assertEqual(lengths.expand("9999999"), "атили атил атики атик атими атим ати")

    def test_bad_blocks_are_never_silently_split(self):
        for invalid in ("", "па", "па кати", "кати па", "кати па па кити", "нэ па кити",
                        "нэ кити", "кити нэ", "кити кати", "катим китим", "кати катик",
                        "кати  кити", "‹Name-123›кати", "‹name2›", "‹Name", "кати›"):
            for operation in (lengths.expand, lengths.compact):
                with self.subTest(text=invalid, operation=operation), self.assertRaises(ValueError):
                    operation(invalid)
        for invalid in ("00", "01", "10000000", "1" * 10000, "0 па 1", "1 па 00", "1 2",
                        "1 кити", "катим 2", "2ти", "и2", "1,2", "1.2", "1‹A›", "‹A›1", "²", "٣"):
            with self.subTest(text=invalid), self.assertRaises(ValueError):
                lengths.expand(invalid)
        with self.assertRaises(ValueError):
            lengths.compact("и пи 2 ти.")
        for ambiguous in ("кати,кити", "кати.кити"):
            with self.assertRaises(ValueError):
                lengths.compact(ambiguous)

    def test_entire_current_deck(self):
        cards, _ = precision.prepare()
        self.assertEqual(len(cards), 1000)
        totals = [0, 0]
        for card in cards:
            short = lengths.compact(card.form)
            self.assertEqual(lengths.expand(short), card.form, card.position)
            sizes = [lengths.size(t) for t in (card.form, short)]
            self.assertLessEqual(sizes[1], sizes[0])
            totals = [a + b for a, b in zip(totals, sizes, strict=True)]
        self.assertEqual(totals, [95350, 92065])

    def test_javascript_matches_python(self):
        cards, _ = precision.prepare()
        texts = {card.form for card in cards} | {lengths.compact(card.form) for card in cards}
        texts.update(lengths.places())
        texts.update(map(str, lengths.places().values()))
        # Short near-misses include leading zeroes, missing spaces and empty blocks.
        tokens = ("1", "нэ", "0", "кати", "катим", "па", "ти", "‹A1›", "07", ",", "")
        texts.update(" ".join(parts) for parts in product(tokens, repeat=3))
        texts.update(("1‹A›", "‹A›1", "1,2", "кати.кити", "и2", "‹A1 B2›.", "10000000",
                      "кати" + " па нэ" * 682, "1" + " па 0" * 682))
        texts = sorted(texts)
        program = """
            globalThis.window = {};
            require('./checks/numerals.js');
            const [places, texts] = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
            const {compact, expand} = window.numberCodec(places);
            const rows = texts.map(text => [compact, expand].map(fn => {
                try { return fn(text); }
                catch (err) { if (err instanceof RangeError) return null; throw err; }
            }));
            process.stdout.write(JSON.stringify(rows));
        """
        output = subprocess.run(["node", "-e", program], cwd=pud.ROOT, timeout=30, check=True,
                                input=json.dumps([lengths.places(), texts]), encoding="utf-8",
                                stdout=subprocess.PIPE)
        for text, results in zip(texts, json.loads(output.stdout), strict=True):
            for fn, actual in zip((lengths.compact, lengths.expand), results, strict=True):
                try:
                    expected = fn(text)
                except ValueError:
                    expected = None
                self.assertEqual(expected, actual, (fn.__name__, text))


class WrittenLength(unittest.TestCase):
    def test_paired_minimum_and_ties(self):
        score = lengths.compare([3, 5, 6], [[4, 8, 5], [6, 5, 7]])
        self.assertEqual([score[k] for k in ("shorter", "equal", "longer")], [1, 1, 1])
        self.assertEqual(score["reference"], 14)
        for args in (([], [[]]), ([1], []), ([1], [[0]]), ([1], [[2], [1, 2]])):
            with self.assertRaises(ValueError):
                lengths.compare(*args)

    def test_long_vowels_are_not_double_consonants_or_names(self):
        sample = SimpleNamespace(words=("и", "ии", "иии", "арри"))
        row = lengths.narrow([sample])
        self.assertEqual(row["letters"], 10)
        self.assertEqual(row["vowel_reduction"], 3)
        self.assertEqual(row["other_reduction"], 1)
        self.assertEqual(set(row["glyphs"].values()), {6})
        self.assertEqual(lengths.size("‹Aa A2› э́."), 9)
