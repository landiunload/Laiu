"""EXPR listening material. No listener data is generated or required."""
import unittest
from check_docs import ROOT, read_trial_script
from expression_trial import CARDS
from expression import Scene, costs, define, parse, say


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
