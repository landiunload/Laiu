"""Регрессии на конечных множествах. Никаких записей говорящих в тесте нет."""
from collections import defaultdict
from itertools import product
import unittest

from expression_persons import _profile
from number_edges import (ALPHABET, CONTROLS, COUNT, ROOT, TIME, Result, Vocabulary,
                          boundaries, glossary, marked, measure, verify_lean)
from sense_frequency import syllables

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu"


class NumberEdges(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.v = Vocabulary()

    def test_fixed_continuation(self):
        for c in ALPHABET:
            with self.subTest(onset=c):
                pairs = defaultdict(list)
                for (n, _), parts in self.v.edge(c):
                    pairs[_profile("".join(parts))].append(n)
                expected = [[n, 10 * n] for n in range(1, 10)] if c == "м" else []
                self.assertEqual([x for x in pairs.values() if len(x) > 1], expected)
        for word in self.v.nouns + self.v.adjectives:
            self.assertEqual(measure(self.v.edge(word)).profiles,
                             90 if word.startswith("м") else 99, word)
        for n in (-1, 100):
            with self.assertRaises(ValueError):
                self.v.spell(n)

    def test_pud_experiments(self):
        # Состав остальной очереди и число глосс здесь не фиксируются.
        terms = glossary()
        self.assertTrue(set(TIME + COUNT) <= terms.keys())
        self.assertFalse(terms.keys() & set(CONTROLS))
        self.assertEqual((terms["томис"], terms["тилис"]), ("час", "минута"))
        combined = (row for w in TIME + COUNT for row in self.v.edge(w))
        self.assertEqual(measure(combined), Result(1089, 1089, 0, 0, 0, 0))
        self.assertEqual(measure(self.v.edge("милос")), Result(99, 90, 9, 18, 9, 0))
        self.assertEqual(measure(self.v.edge("милос"), "same"), Result(99, 99, 0, 0, 0, 9))

    def test_clocks(self):
        v = self.v
        self.assertEqual(measure(v.clocks()), Result(1440, 1440, 0, 0, 0, 0))
        self.assertEqual(measure(v.clocks("торик")), Result(1440, 1152, 288, 576, 0, 0))
        for mode, pauses in (("after_hour_unit", 1440), ("same", 792)):
            self.assertEqual(measure(v.clocks("торик"), mode),
                             Result(1440, 1440, 0, 0, 0, pauses))
        for unit in ("торик", "томис"):
            words = [p for _, parts in v.clocks(unit) for p in parts]
            self.assertEqual(sum(len(w.replace(" ", "")) for w in words), 32928)
            self.assertEqual(sum(map(syllables, words)), 15036)
        collisions = defaultdict(list)
        for reading, parts in v.clocks("торик"):
            collisions[_profile("".join(parts))].append(reading)
        pairs = [(1, 9), (3, 4)] + [(n, n + 10) for n in range(30, 40)]
        self.assertEqual([x for x in collisions.values() if len(x) > 1],
                         [[(h, a), (h, b)] for h in range(24) for a, b in pairs])

    def test_counted_groups(self):
        for mode, basic, extended in (
            ("joined", (42471, 0, 0, 0, 0), (83655, 0, 0, 0, 0)),
            ("loss", (41154, 1208, 2525, 612, 0), (81337, 2173, 4491, 1260, 0)),
            ("after_number", (41877, 594, 1188, 0, 42471), (82764, 891, 1782, 0, 83655)),
            ("same", (42462, 9, 18, 9, 4341), (83628, 27, 54, 27, 8576)),
            ("end_m", (42471, 0, 0, 0, 7590), (83646, 9, 18, 9, 14921)),
            ("short_m", (42471, 0, 0, 0, 4953), (83655, 0, 0, 0, 9836)),
            ("all", (42471, 0, 0, 0, 81675), (83655, 0, 0, 0, 160875)),
        ):
            with self.subTest(mode=mode):
                self.assertEqual(measure(self.v.groups(), mode), Result(42471, *basic))
                self.assertEqual(measure(self.v.groups(derived=True), mode),
                                 Result(83655, *extended))

    def test_contrasts(self):
        for mode, a, b in (
            ("loss", ("кати", "мон"), ("катим", "мон")),
            ("loss", ("ото", "лап"), ("ото", "ол", "лап")),
            ("after_number", ("кати", "пар", "ари"), ("кати", "пар", "рари")),
            ("same", ("кати", "ма", "лиил"), ("катим", "ал", "ил")),
            ("same", ("кати", "муур"), ("катим", "ур")),
            ("end_m", ("кати", "ма", "тимур"), ("катим ати", "муур")),
        ):
            with self.subTest(a=a, b=b):
                pair = [((i,), parts) for i, parts in enumerate((a, b))]
                self.assertEqual(measure(pair, mode).profiles, 1)
                self.assertEqual(measure(pair, "short_m").profiles, 2)
        self.assertEqual(_profile("кати|ва|ти"), _profile("кати|ваа|ти"))

    def test_additional_breaks(self):
        # Любой набор дополнительных границ, в т.ч. внутри составного числа.
        seen = set()
        for _, parts in self.v.groups(derived=True):
            required = boundaries(parts, "short_m")
            words = parts[0].split() + list(parts[1:])
            if len(words) > len(parts):
                required.insert(0, False)
            for cuts in product(*[(True,) if b else (True, False) for b in required]):
                key = _profile(marked(words, cuts))
                self.assertNotIn(key, seen)
                seen.add(key)
        self.assertEqual(len(seen), 554206)

    @unittest.skipUnless(all((BUILT / f"{m}.olean").is_file()
                             for m in ("NumberWords", "Phonology")), "Сначала lake build")
    def test_lean(self):
        self.assertEqual(verify_lean(self.v), 90510)


if __name__ == "__main__":
    unittest.main()
