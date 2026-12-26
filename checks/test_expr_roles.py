"""VOICE-14 · различимость ролей, степени, границ и обрыва."""
from collections import defaultdict
import unittest

import expr_report as report
from expression_persons import _profile, normalize_word
import pud_laiu as pud
import table_contrast
from test_expr_report import fixture
import value_roles


class ExprRoles(unittest.TestCase):
    def test_assignment(self):
        cards = report.BLOCKS["roles"]
        self.assertEqual([c["id"] for c in cards], list(range(36, 41)))
        self.assertEqual([len(c["variants"]) for c in cards], [5, 6, 6, 2, 6])
        for pace in ("natural", "fast"):
            runs = [fixture("roles", series=n, pace=pace) for n in range(1, 31)]
            self.assertTrue(all(report.validate(r) == 0 for r in runs))
            self.assertEqual(len(report.blind_sheet(runs)), 150)
            self.assertEqual(sorted(r[0][1] for r in report.group_data(runs, {})), [5]*18 + [6]*5 + [15]*2)
            self.assertEqual(runs[4]["answers"][0]["choice"], "unsaid")
            runs[4]["answers"][0]["choice"] = "0"
            self.assertEqual(report.validate(runs[4]), 1)
            runs[4]["block"] = "speech"
            with self.assertRaises(ValueError):
                report.validate(runs[4])

    def test_derive_keys(self):
        who, whose, table, rank, recipient = report.BLOCKS["roles"]
        for v in who["variants"]:
            item = value_roles.parse(v["text"])
            self.assertEqual((item.role, item.owner), ("пумэвэ", "и"))
            self.assertEqual(v["key"], {None: "unsaid", "и": 0, "а": 1}[item.valuer])
        for v in whose["variants"]:
            item = value_roles.parse(v["text"])
            self.assertEqual(item.role, "киэвэ")
            self.assertNotEqual(item.owner, item.valuer)
            self.assertEqual(v["key"], ["у", "о"].index(item.owner))
        glossary = pud.glossary()
        self.assertIn("письмо", glossary["тулэ"])
        for v in table["variants"]:
            match v["text"].split():
                case ["то", "ри", name, "эм"] | ["ла", "·", "то", "ри", name]:
                    self.assertIn(name, (*table_contrast.NAMES, "тулэ"))
                    self.assertEqual(v["key"], int(name == "тулэ"))
                case _:
                    self.fail(v)
        stock = pud.inventory()
        for v in rank["variants"]:
            *prefix, adjective = v["text"].split()
            self.assertEqual(prefix, ["там", "сули", "ри"])
            self.assertIn(adjective, {"мэли", "мээли"})
            self.assertEqual(v["key"], int(stock[adjective]["d"].startswith("самый ")))
        for v in recipient["variants"]:
            first, sep, word = v["text"].rpartition("куа")
            self.assertEqual(first + sep, "о му ил куа")
            self.assertEqual(v["key"], {"а": 0, "аа": 1, "ааа": 2, "": "unsaid"}[normalize_word(word.strip())])

    def test_collision_controls(self):
        rows = [v for c in report.BLOCKS["roles"] for v in c["variants"]]
        self.assertEqual(len({v["text"] for v in rows}), 25)
        grouped = defaultdict(set)
        for v in rows:
            grouped[_profile(v["text"])].add(v["form"])
        self.assertCountEqual([row for row in grouped.values() if len(row) > 1], [
            {"tableAsk", "letterAsk"}, {"dear", "dearest"}, {"one", "group", "polite", "cut"}])
