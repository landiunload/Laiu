import re
import unittest
from dataclasses import replace
from pathlib import Path

from expression import Scene, costs, parse as prior
from expression_analogy import (Claim, Event, Facts, Mapping, compact, evaluate, matrix,
                                outcomes, parse, read_full, read_short, transfer)


class AnalogyTest(unittest.TestCase):
    full = ("а ру лу куа там нал тэпу эн тэ и роки ло куа тив эт на "
            "а ру лу куа там ов сиу эн тэ и роки ло куа тив эт")
    short = "а ру лу куа там тэ нал тэпу на ов сиу эт эн тэ и роки ло куа тив эт"
    speed = "а ру лу куа там нал сиу эн тэ и роки ло куа тив эт"
    target = Event("а", "ру", "лу", ("куа", "там"))
    source = Event("и", "роки", "ло", ("куа", "тив"))
    scope = Scene("1", "2", "3", "4")

    def test_exact(self):
        c = Claim(self.target, self.source, True, "ов")
        self.assertEqual(read_full(self.full), c)
        self.assertEqual(read_short(self.short), c)
        self.assertEqual((c.full(), c.short()), (self.full, self.short))
        self.assertEqual((costs(c.full()), costs(c.short())), ((39, 74), (25, 48)))
        self.assertEqual(transfer(self.source, Mapping("а", "ру", "лу", "там"), True, "ов"), c)
        self.assertEqual(parse("и вэри нал тэпу эн тэ и вэри ло эт").source.time, "ло")
        with self.assertRaises(ValueError):
            read_short(self.full)
        with self.assertRaises(ValueError):
            read_full(self.short)

    def test_edges(self):
        mixed = parse(self.speed.replace("куа там", "эн там"))
        self.assertIsNone(mixed.mapping())
        with self.assertRaises(ValueError):
            transfer(self.source, Mapping("а", "ру", "лу", None), True, "ов")
        c = parse("о ки лэ эн тив тэ нал тэпу на нал сиу эт эн тэ у ру ло эн там эт")
        self.assertEqual(c.target.path, ("эн", "тив"))
        self.assertEqual(c.source.path, ("эн", "там"))
        self.assertEqual(c.mapping(), Mapping("о", "ки", "лэ", "тив"))

    def test_compaction_scope(self):
        self.assertEqual(compact(self.full, self.scope, self.scope), self.short)
        for key in ("place", "instant", "speaker", "listener"):
            self.assertEqual(compact(self.full, self.scope, replace(self.scope, **{key: "x"})),
                             self.full)
        self.assertEqual(compact(self.full, None, None), self.full)
        clear = self.full.replace("а ру", "амэ ру")
        self.assertEqual(compact(clear, self.scope, self.scope), clear)

    def test_unknown_and_absence(self):
        c = parse(self.short)
        self.assertIsNone(evaluate(c, {}))
        for e in (c.target, c.source):
            self.assertIs(evaluate(c, {e: Facts(False)}), False)
            self.assertIsNone(evaluate(c, {e: Facts(True)}))
        self.assertIsNone(evaluate(parse(self.speed), {e: Facts(True) for e in (c.target, c.source)}))
        partial = {c.target: Facts(True, "на лодке"), c.source: Facts(True, "пешком")}
        self.assertIs(evaluate(c, partial), False)
        with self.assertRaises(ValueError):
            Facts(True, speed=-1)

    def test_dimensions(self):
        manner = parse(self.speed.replace("сиу", "тэпу"))
        speed = parse(self.speed)
        walk = Facts(True, "пешком", 5)
        for target, results in ((Facts(True, "пешком", 3), (True, False, True)),
                                (Facts(True, "на лодке", 5), (False, True, False))):
            facts = {self.target: target, self.source: walk}
            self.assertEqual(tuple(evaluate(c, facts) for c in (manner, speed, parse(self.short))),
                             results)

    def test_limits(self):
        negative = "а ли ки нал сиу эн тэ и ли ки ло эт"
        self.assertEqual(prior(negative).kind, "like")
        for text in (negative, "а но нал сиу эн тэ и но ло эт", "а ки нал тэпу эн тэ и но ло эт",
                     self.short[:-3], self.speed.replace(" сиу", ""), self.speed.replace("эн ", ""),
                     self.short.replace("тэпу", "сиу"), self.full.replace("куа там", "эн там", 1),
                     self.full.replace("ки ло", "ки лэ", 1), self.full.replace("тив", "там", 1),
                     self.full.replace("а ру", "о ру", 1), self.short.replace("на ов", "эу ов"),
                     self.short + " эм", "и " * 257, "а" * 2049):
            with self.subTest(text=text), self.assertRaises(ValueError):
                parse(text)

    def test_matrix(self):
        self.assertEqual(matrix(), (3380, 5070, 2028))

    def test_lean_outcomes(self):
        # Evaluate first. The Lean regression snapshots are used only for comparison.
        actual = outcomes()
        path = Path(__file__).resolve().parents[1] / "Lean/Laiu/ExpressionAnalogy.lean"
        block = path.read_text(encoding="utf-8-sig").split("example : outcomes = some [")[1]
        rows = re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)", block.split("] :=")[0])
        self.assertEqual(len(rows), 7)
        self.assertEqual(actual, [tuple(map(int, row)) for row in rows])
