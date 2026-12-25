"""VOICE-08 preparation checks; synthetic records are not human ratings."""
from collections import Counter
import itertools
import unittest

from check_docs import ROOT, read_trial_script
import expr_report as report
from preference_grammar import inspect
from preference_meaning import ORIGINAL, MARKED, projection
from test_expr_report import fixture


class ExprCuts(unittest.TestCase):
    def setUp(self):
        self.cards = read_trial_script(ROOT / "Звучание" / "expr-cuts.js", "laiuExpressionCuts")

    def test_exact_supported_forms_and_boundaries(self):
        self.assertEqual(self.cards, report.BLOCKS["cuts"])
        self.assertEqual([c["id"] for c in self.cards], [21, 22])
        self.assertEqual([len(c["variants"]) for c in self.cards], [6, 5])
        expected = [("и бис а", 0), ("и би са", 1), ("и бис · а", 0),
                    ("и би · са", 1), ("и бис ас а", 0), ("и би ас са", 1),
                    ("и нэм ил", 0), ("инэ мил", 1), ("и · нэм ил", 0),
                    ("инэ · мил", 1), ("и нэм ас ил", 0)]
        variants = [v for c in self.cards for v in c["variants"]]
        self.assertEqual([(v["text"], v["key"]) for v in variants], expected)
        self.assertEqual(len({v["text"] for v in variants}), 11)
        # Pauses are presentation instructions, not new grammar tokens.
        forms = [v["text"].replace(" · ", " ") for v in variants]
        self.assertEqual(set(forms), set(ORIGINAL + MARKED))
        actual = list(map(projection, inspect(forms)))
        self.assertEqual(actual[:6], [actual[0], actual[1]] * 3)
        self.assertEqual(actual[6:], [actual[6], actual[7], actual[6], actual[7], actual[6]])
        self.assertEqual(len({actual[i] for i in [0, 1, 6, 7]}), 4)

    def test_every_joint_assignment_once(self):
        # Both card choices jointly cover their product, not just marginal balance.
        seen = Counter()
        for series in range(1, 31):
            assignment = report.assignment(dict(block="cuts", series=series))
            seen[tuple(assignment[c["id"]][1]["form"] for c in self.cards)] += 1
        expected = set(itertools.product(*[[v["form"] for v in c["variants"]] for c in self.cards]))
        self.assertEqual(set(seen), expected)
        self.assertEqual(set(seen.values()), {1})

    def test_report_and_blind_sheet_hold_out_keys(self):
        runs = [fixture("cuts", series=s, pace="natural") for s in range(1, 31)]
        self.assertTrue(all(report.validate(r) == 0 for r in runs))
        marks = report.blind_sheet(runs)
        self.assertEqual(len(marks), 60)
        self.assertTrue(all(set(m) == {"code", "question", "options", "detail", "retelling"}
                            and m["detail"] is None for m in marks))
        self.assertEqual(len({m["code"] for m in marks}), 60)
        rows = list(report.group_data(runs, {}))
        self.assertEqual(len(rows), 11)
        self.assertEqual(sorted(r[0][1] for r in rows), [5]*6 + [6]*5)
        self.assertTrue(all(r[1][2] == r[0][1] for r in rows))  # All retellings await scoring.
        self.assertTrue(all(r[1][3] == "n=0" for r in rows))

    def test_wrong_block_and_variant_not_accepted(self):
        mixed = fixture("cuts", series=1)
        mixed["answers"][0] = fixture("edges")["answers"][0]
        with self.assertRaises(ValueError):
            report.validate(mixed)
        wrong = fixture("cuts", series=1)
        wrong["answers"][0]["form"] = self.cards[0]["variants"][0]["form"]
        with self.assertRaises(ValueError):
            report.validate(wrong)

    def test_first_and_repaired_meaning_stay_separate(self):
        runs = [fixture("cuts", series=1) for _ in range(3)]
        first_card = [r["answers"][0] for r in runs]
        marks = {report.blind_code(r, r["answers"][0]): {"detail":"missing"} for r in runs}
        feel, recall, chosen, _ = next(report.group_data(runs, marks))
        self.assertEqual(feel[1], 3)
        self.assertEqual(recall[3], "0/3")
        self.assertEqual(chosen[1], "3/3")
        self.assertTrue(all(r["choiceMatches"] for r in first_card))
