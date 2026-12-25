from pathlib import Path
import subprocess
import unittest

from origin_knowledge_join import BOOL, DOMAIN, UNKNOWN, boundary, cases, counts, join, states


class OriginKnowledgeJoin(unittest.TestCase):
    def test_exact_refinement_or_first_conflict(self):
        actual = counts()
        self.assertEqual(len(list(states())), 432)
        self.assertEqual(actual, {"accepted":34300, "F":41472, "L":54432,
                                  "H":34020, "P":12600, "Q":9800})
        self.assertEqual(sum(actual.values()), 186624)

    def test_unknown_empty_order_and_priority(self):
        self.assertEqual(join(UNKNOWN, UNKNOWN), UNKNOWN)
        empty = (None, (), None, None, None)
        self.assertEqual(join(UNKNOWN, empty), empty)
        self.assertEqual(join(empty, (None, (False,), None, None, None)), "L")
        self.assertEqual(boundary()[-3:], ["L", "F", "P"])

    def test_commutative_and_least_on_finite_values(self):
        for choices in (BOOL, DOMAIN):
            for a in choices:
                for b in choices:
                    left = (a, None, None, None, None)
                    right = (b, None, None, None, None)
                    result = join(left, right)
                    self.assertEqual(result, join(right, left))
                    uppers = [x for x in choices if (a is None or x == a)
                              and (b is None or x == b)]
                    if result == "F":
                        self.assertEqual(uppers, [])
                    else:
                        self.assertIn(result[0], uppers)
                        self.assertTrue(all(result[0] is None or result[0] == x for x in uppers))

    def test_actual_lean_every_merge_conflict_and_decision(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/OriginKnowledgeJoin.olean"
        if not built.is_file():
            self.skipTest("Build Lean OriginKnowledgeJoin first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_knowledge_join.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        self.assertEqual(output[0].split("|"), boundary())
        self.assertEqual(output[1], "[true, true, true, true]")
        self.assertEqual(len(output), 186626)
        for i, (actual, expected) in enumerate(zip(output[2:], cases(), strict=True)):
            self.assertEqual(actual, expected, f"pair {i}")
