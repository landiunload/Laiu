"""VOICE-16 · смысл первой реплики до ответа собеседника."""
from collections import Counter
import unittest

import dialogue_practice as practice
import dialogue_release
import expr_report as report
from expression_persons import _profile
import pud_laiu as pud
from test_expr_report import fixture


# Номер в слуховой пробе, сцена практики, ключ именно для исходной А.
SCENES = {45: (7, 0), 46: (18, 1), 47: (47, 0), 48: (89, 1), 49: (98, 0)}


def detail(number, text):
    """Различаем только названную деталь. Вопрос не утверждает её истинности."""
    match number, text.split():
        case 45, [*start, "тоу", "эм"]:
            return {("мэс", "а", "ри"): 0, ("а", "ри", "лу"): 1, ("а", "ри"): "unsaid"}[tuple(start)]
        case 46, ["а", *predicate, "эм"]:
            return {("нэм",): 0, ("ри", "вэн"): 1, ("ми", "но"): "unsaid"}[tuple(predicate)]
        case 47, [*opening, "мо", "ролу", "мит", "то"]:
            return {("малэ",): 0, ("вимун",): 1, (): "unsaid"}[tuple(opening)]
        case 48, ["а", action, "лу", *rest, "эм"]:
            return {("тун", "и"): 0, ("пум", "и"): 1, ("ко",): "unsaid"}[(action, *rest)]
        case 49, ["а", "мо", "ри", "лан", "и", *term]:
            return {("рэв", "пур"): 0, ("лурос", "пур"): 1, (): "unsaid"}[tuple(term)]
        case _:
            raise ValueError(f"За рамками VOICE-16 — {number} {text}")


class ExprFirst(unittest.TestCase):
    def test_assignment(self):
        cards = report.BLOCKS["first"]
        self.assertEqual([c["id"] for c in cards], list(SCENES))
        self.assertEqual(len({tuple(v["key"] for v in c["variants"]) for c in cards}), 5)
        for pace in ("natural", "fast"):
            runs = [fixture("first", series=n, pace=pace) for n in range(1, 31)]
            self.assertTrue(all(report.validate(r) == 0 for r in runs))
            self.assertEqual(len(report.blind_sheet(runs)), 150)
            self.assertEqual([row[0][1] for row in report.group_data(runs, {})], [10]*15)
            for run in runs:
                counts = Counter()
                for row in run["answers"]:
                    _, original = SCENES[row["card"]]
                    counts["unsaid" if row["choice"] == "unsaid" else
                           "source" if row["choice"] == str(original) else "contrast"] += 1
                self.assertEqual(sorted(counts.values()), [1, 2, 2])
                self.assertEqual(sorted(Counter(r["choice"] for r in run["answers"]).values()), [1, 2, 2])
            row = next(item for item in runs[0]["answers"] if item["choice"] == "unsaid")
            row["choice"] = "0"
            self.assertEqual(report.validate(runs[0]), 1)
            runs[0]["block"] = "roles"
            with self.assertRaises(ValueError):
                report.validate(runs[0])

    def test_first_turns_and_missing_detail(self):
        deck = practice.build(dialogue_release.build(), practice.edits())
        stock = dialogue_release.inventory()
        self.assertEqual(pud.glossary()["лурос"], "вплоть до")
        self.assertEqual(practice.TRIALS["рэв"], "до начала периода или события")
        profiles, forms, used = set(), set(), set()
        for card in report.BLOCKS["first"]:
            number = card["id"]
            pos, target = SCENES[number]
            pair = deck[pos-1]
            self.assertIn("А", pair.pending)
            original = " ".join(w for w in dialogue_release.TOKEN.findall(pair.a) if w.isalpha())
            self.assertEqual(len(set(card["answers"])), 2)
            self.assertCountEqual([v["key"] for v in card["variants"]], [0, 1, "unsaid"])
            for v in card["variants"]:
                text = v["text"]
                self.assertEqual(text, " ".join(text.split()))
                self.assertEqual(v["key"], detail(number, text))
                self.assertEqual(text == original, v["key"] == target)
                profiles.add(_profile(text))
                forms.add(v["form"])
                used.update(set(text.split()) - stock.keys())
        self.assertEqual((len(profiles), len(forms)), (15, 15))
        self.assertEqual(used, {"мэс", "вэн", "малэ", "тун", "пум", "лан", "рэв", "лурос", "пур"})
        self.assertEqual(used - practice.TRIALS.keys(), {"лурос"})
