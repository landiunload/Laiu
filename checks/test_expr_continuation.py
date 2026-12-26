"""VOICE-15 · различимость продолжения требования, способности и действия."""
from collections import Counter
import unittest

import expr_report as report
from expression_persons import _profile
import repetition_transfer as transfer
from test_expr_report import fixture


# Кто, модальный глагол, время, действие, вопрос, позиция варианта о модальности.
SCENES = {
    41: ("и", "тил", "ло", "ки", False, 0),
    42: ("а", "лип", "лу", "мит", True, 1),
    43: ("о", "тил", "лу", "мит", False, 0),
    44: ("у", "лип", "ло", "ки", True, 0),
}


class ExprContinuation(unittest.TestCase):
    def test_assignment(self):
        cards = report.BLOCKS["continuation"]
        self.assertEqual([c["id"] for c in cards], list(SCENES))
        self.assertEqual(len({tuple(v["key"] for v in c["variants"]) for c in cards}), 4)
        for pace in ("natural", "fast"):
            runs = [fixture("continuation", series=n, pace=pace) for n in range(1, 31)]
            self.assertTrue(all(report.validate(r) == 0 for r in runs))
            self.assertEqual(len(report.blind_sheet(runs)), 120)
            self.assertEqual([row[0][1] for row in report.group_data(runs, {})], [10]*12)
            for run in runs:
                scopes = []
                for item, card in zip(run["answers"], cards, strict=True):
                    variant, = (v for v in card["variants"] if v["form"] == item["form"])
                    scopes.append(transfer.parse(variant["text"].removesuffix(" эм")).scope)
                self.assertEqual(sorted(Counter(scopes).values()), [1, 1, 2])
            row = next(item for item in runs[0]["answers"] if item["choice"] == "unsaid")
            row["choice"] = "0"
            self.assertEqual(report.validate(runs[0]), 1)
            runs[0]["block"] = "roles"
            with self.assertRaises(ValueError):
                report.validate(runs[0])

    def test_keys_and_lost_copy(self):
        profiles = set()
        for card in report.BLOCKS["continuation"]:
            who, op, time, act, ask, modal = SCENES[card["id"]]
            self.assertEqual(len(set(card["answers"])), 2)
            self.assertEqual(len(card["variants"]), 3)
            keys = {"plain": "unsaid", "modal": modal, "action": 1-modal}
            texts = {}
            for v in card["variants"]:
                text = v["text"]
                self.assertEqual(text.endswith(" эм"), ask)
                core = text.removesuffix(" эм")
                parsed = transfer.parse(core)
                self.assertIsNotNone(parsed, text)
                self.assertEqual((parsed.who, parsed.modal, parsed.time, parsed.action),
                                 (who, op, time, act))
                self.assertEqual(parsed.render(), core)
                self.assertEqual(v["key"], keys[parsed.scope], text)
                texts[parsed.scope] = text
                profiles.add(_profile(text))
            self.assertEqual(texts.keys(), keys.keys())
            for scope, word in (("modal", op), ("action", act)):
                self.assertEqual(texts[scope].split().count(word), 2)
                head, _, tail = texts[scope].rpartition(" " + word)
                self.assertEqual(head + tail, texts["plain"])
                # У двух соседних копий результат одинаков. Если пропала
                # первая копия модального глагола, время осталось без опоры.
                first_lost = texts[scope].replace(" " + word, "", 1)
                if scope == "modal":
                    self.assertIsNone(transfer.parse(first_lost.removesuffix(" эм")))
                else:
                    self.assertEqual(first_lost, texts["plain"])
        self.assertEqual(len(profiles), 12)
