"""EXPR listening material. No listener data is generated or required."""
from collections import Counter
import unittest
from check_docs import ROOT, read_trial_script
from expression_trial import CARDS
from expression import Scene, costs, define, parse, say
from expression_persons import _profile


class ExprListeningTest(unittest.TestCase):
    def setUp(self):
        self.items = read_trial_script(ROOT / "Звучание" / "expr-cards.js", "laiuExpression")

    def test_complete_pairs(self):
        self.assertEqual(len(self.items), len(CARDS) + 1)
        for i, (left, right) in enumerate(CARDS):
            item = self.items[i]
            self.assertEqual(item["id"], i + 1)
            self.assertEqual([v["text"] for v in item["variants"][:2]], [left, right])
            self.assertEqual([v["key"] for v in item["variants"][:2]], [0, 1])

    def test_variants(self):
        phrases = set()
        for item in self.items:
            variants = item["variants"]
            self.assertEqual(len(item["answers"]), 2)
            self.assertEqual(len(set(item["answers"])), 2)
            self.assertEqual(len({v["form"] for v in variants}), len(variants))
            self.assertEqual(30 % len(variants), 0)
            for variant in variants:
                phrase = variant["text"]
                self.assertNotIn(phrase, phrases)
                self.assertRegex(phrase, r"^[аэиоупбтквсмнрл ·]+$")
                self.assertIn(variant["key"], [0, 1])
                phrases.add(phrase)
        self.assertEqual(len(phrases), 27)

    def test_edge_material(self):
        extra = read_trial_script(ROOT / "Звучание" / "expr-edges.js", "laiuExpressionEdges")
        self.assertEqual([x["id"] for x in extra], list(range(12, 21)))
        phrases = {v["text"] for item in self.items for v in item["variants"]}
        for item in extra:
            variants = item["variants"]
            n = len(variants)
            self.assertEqual(len({v["form"] for v in variants}), n)
            self.assertEqual(len(set(item["answers"])), len(item["answers"]))
            counts = Counter((s-1 + item["id"]-1) % n for s in range(1, 31))
            self.assertEqual([counts[i] * n for i in range(n)], [30] * n)
            for v in variants:
                self.assertIn(v["key"], [*range(len(item["answers"])), "unsaid"])
                self.assertNotIn(v["text"], phrases)
                self.assertRegex(v["text"], r"^[аэиоупбтквсмнрл]+(?: (?:· )?[аэиоупбтквсмнрл]+)*$")
                phrases.add(v["text"])
        self.assertEqual(len(phrases), 27 + 36)

    def test_boundaries_and_shared_content(self):
        from expression_mixture import parse as read_pair
        edge = read_trial_script(ROOT / "Звучание" / "expr-edges.js", "laiuExpressionEdges")
        forms = {x["id"]: [v["text"] for v in x["variants"]] for x in edge}
        pairs = [read_pair(t) for t in forms[12]]
        self.assertNotEqual(pairs[0], pairs[1])
        self.assertEqual(pairs, pairs[:2] * 3)
        for i in (15, 16, 17, 18):
            xs = forms[i]
            self.assertEqual(_profile(xs[0]), _profile(xs[1]))
            self.assertNotEqual(_profile(xs[0]), _profile(xs[3 if i == 15 else 2]))
        self.assertEqual(len(set(map(_profile, forms[15][:3]))), 1)
        self.assertEqual(len(set(map(_profile, forms[15][3:]))), 3)
        self.assertEqual(forms[20][0].replace("эн лэ", "эн лу"), forms[20][1])

    def test_controls(self):
        shared = self.items[0]["variants"]
        self.assertEqual([costs(v["text"])[0] for v in shared], [12, 21, 18, 22, 13])
        self.assertEqual([v["together"] for v in shared], [True, False, False, True, True])
        self.assertNotIn("и мэу на нэм тэ а роки лу эт", [v["text"] for v in shared])
        self.assertEqual(say(parse(shared[0]["text"])), shared[3]["text"])
        self.assertEqual(parse(shared[0]["text"]), parse(shared[4]["text"]))
        changes = self.items[8]["variants"]
        self.assertEqual(say(parse(changes[0]["text"]), True), changes[2]["text"])
        local = self.items[10]["variants"]
        self.assertEqual([v["key"] for v in local], [0, 1, 0])
        self.assertEqual([v["text"].count(" · ") for v in local], [1, 1, 0])
        scene = Scene("сад", "утро", "Анна", "Май")
        for variant, actor in zip(local[:2], ("а", "и")):
            definition, speech = variant["text"].split(" · ")
            names = define(definition, scene=scene)
            self.assertEqual(parse(speech, names, scene=scene), parse(f"о ро тэ {actor} но ло эт"))
        self.assertEqual(parse(local[2]["text"]), parse("о ро тэ а но ло эт"))
