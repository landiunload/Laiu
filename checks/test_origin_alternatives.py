"""Exact independent reference for explicit compatible model families."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import unittest

from origin_refinement import evaluate as base_evaluate, conjunction, disjunction, negate

VALUES = (None, False, True)
DOMAINS = (None, (), (False,), (True,), (False, True))


def evaluate(state):
    p0, p1 = state[3:5]
    return base_evaluate(state) + (
        disjunction(p0, p1), conjunction(p0, p1),
        disjunction(conjunction(p0, p1), conjunction(negate(p0), negate(p1))))


def agreement(values):
    if not values:
        return "E"
    if None in values or len(set(values)) != 1:
        return "U"
    return "1" if values[0] else "0"


def families():
    for state in product(VALUES, DOMAINS, (None, (), (False, True)),
                         VALUES, VALUES, VALUES):
        free, low, high, p0, p1, q = state
        candidates = [evaluate((free, low, high, a, b, q))
                      for a, b in product((False, True), repeat=2)
                      if (p0 is None or a == p0) and (p1 is None or b == p1)]
        for mask in range(1 << len(candidates)):
            chosen = [v for i, v in enumerate(candidates) if mask & (1 << i)]
            yield evaluate(state), chosen, ''.join(
                agreement([v[i] for v in chosen]) for i in range(15))


class OriginAlternatives(unittest.TestCase):
    def test_exact_families_and_known_preservation(self):
        count = Counter()
        for old, chosen, row in families():
            count["families"] += 1
            count.update(row)
            if chosen:
                for prior, result in zip(old, row, strict=True):
                    if prior is not None:
                        self.assertEqual(result, "1" if prior else "0")
        self.assertEqual(count["families"], 5400)
        self.assertEqual(count["E"], 1215 * 15)
        self.assertGreater(count["U"], 0)

    def test_no_implicit_completeness_or_truth_from_empty(self):
        self.assertEqual(agreement([]), "E")
        self.assertEqual(agreement([True, None]), "U")
        self.assertEqual(agreement([True, True]), "1")
        self.assertEqual(agreement([True, False]), "U")
        self.assertEqual(agreement([False]), "0")

    def test_correlated_alternatives_are_not_independent_slots(self):
        def state(p0, p1):
            return False, None, None, p0, p1, None
        self.assertIsNone(evaluate(state(None, None))[-1])
        equal = [evaluate(state(False, False))[-1], evaluate(state(True, True))[-1]]
        crossed = [evaluate(state(False, True))[-1], evaluate(state(True, False))[-1]]
        self.assertEqual(agreement(equal), "1")
        self.assertEqual(agreement(crossed), "0")
        self.assertEqual(agreement(equal + crossed), "U")

    def test_lean_every_family_and_partial_alternative(self):
        root = Path(__file__).resolve().parents[1]
        if not (root / "Lean/.lake/build/lib/lean/Laiu/OriginAlternatives.olean").is_file():
            self.skipTest("Build Lean OriginAlternatives first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_alternatives.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        expected = ''.join(agreement([v]) for v in evaluate(
            (False, None, None, None, None, None)))
        self.assertEqual(output[0], expected)
        for i, (actual, (_, _, row)) in enumerate(zip(output[1:], families(), strict=True)):
            self.assertEqual(actual, row, f"family {i}")
