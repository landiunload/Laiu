import subprocess
from pathlib import Path
import unittest

from origin_refinement import BOOL, DOMAIN, counts, compare_lines, evaluate


class OriginRefinement(unittest.TestCase):
    def test_exact_finite_updates_and_transitions(self):
        self.assertEqual(len(BOOL), 5)
        self.assertEqual(len(DOMAIN), 9)
        actual = counts()
        self.assertEqual(sum(actual.values()), 607500)
        self.assertEqual(set(actual), {(None, None), (None, False), (None, True),
                                      (False, False), (True, True)})
        self.assertGreater(actual[None, False], 0)
        self.assertGreater(actual[None, True], 0)

    def test_missing_domain_and_known_empty_are_distinct(self):
        state = (False, None, None, True, True, None)
        self.assertEqual(evaluate(state)[2:4], (None, None))
        empty = (False, (), None, True, True, None)
        self.assertEqual(evaluate(empty)[2:4], (False, True))
        changed = (False, (False,), None, True, True, None)
        self.assertEqual(evaluate(changed)[2:4], (True, True))
        self.assertNotIn(((), (False,)), DOMAIN)

    def test_unknown_not_complete_even_under_repeated_atom(self):
        values = [(False, None, None, p, None, None) for p in (None, True, False)]
        self.assertEqual([evaluate(s)[8] for s in values], [None, True, True])

    def test_actual_lean_every_old_new_and_cached_result(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/OriginRefinement.olean"
        if not built.is_file():
            self.skipTest("Build Lean OriginRefinement first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_refinement.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        self.assertEqual(output[0], "012022")
        self.assertEqual(len(output), 50626)
        for i, (actual, expected) in enumerate(zip(output[1:], compare_lines(), strict=True)):
            self.assertEqual(actual, expected, f"update {i}")
