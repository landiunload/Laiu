"""Cross-message reuse must never make unspoken context free."""
from types import SimpleNamespace
import unittest

import reading_cost as cost


class ReadingCost(unittest.TestCase):
    def test_scoped_glosses(self):
        scope = {"a": "standard", "b": "context", "c": "local"}
        hints = {"b": "B", "c": "C"}
        first = SimpleNamespace(position=1, form="a b c c", words=("a","b","c","c"))
        second = SimpleNamespace(position=2, form="b", words=("b",))
        result = cost.measure([first, second], scope, hints)
        self.assertEqual(result["body"], 5)
        self.assertEqual(result["body_plus_shared_sheet"], 11)
        self.assertEqual(result["body_plus_each_sheet"], 14)
        self.assertEqual(result["different_hints_for_known_forms"], 1)
        self.assertEqual(result["distinct_forms_outside_course"], 1)
        for cards in ([], [first, first]):
            with self.assertRaises(ValueError):
                cost.measure(cards, scope, hints)
        with self.assertRaises(ValueError):
            cost.measure([first], scope, {"c": "C"})

    def test_comparison_basis(self):
        report = cost.assess()
        self.assertEqual([report[k]["messages"] for k in ("pilot","all","risk")], [20,1000,413])
        self.assertEqual(report["all"]["distinct_forms_outside_course"], 1453)
        self.assertEqual(report["all"]["different_hints_for_known_forms"], 10)
        self.assertEqual(report["all"]["without_extra_hints"], 3)
        self.assertEqual(report["all"]["body"], 94429)
        self.assertEqual(report["pilot"]["body"], 1808)
        self.assertEqual(report["risk"]["without_extra_hints"], 0)
        for language, shared, separate in (("ru", 132037, 250381), ("en", 127273, 233448)):
            self.assertEqual(report["all"][language]["body_plus_shared_sheet"], shared)
            self.assertEqual(report["all"][language]["body_plus_each_sheet"], separate)
