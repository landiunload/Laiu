from collections import Counter
from pathlib import Path
import subprocess
import unittest

from origin_finite_knowledge import (
    counts, finite_merges, generic_merges, generic_raw, ingest, initial_states,
    raw_states, state_ingest,
)


class OriginFiniteKnowledge(unittest.TestCase):
    def test_generic_raw_conflicts_and_duplicate_idempotence(self):
        self.assertEqual(ingest((), ((0, False), (1, True), (0, False))),
                         ((1, True), (0, False)))
        self.assertEqual(ingest((), ((0, False), (1, True), (0, True))), 0)
        self.assertEqual(ingest(((0, False),), ((0, False),)), ((0, False),))
        self.assertEqual(sum(counts()[0].values()), 9331)
        self.assertEqual(sum(counts()[1].values()), 1369)

    def test_domain_values_not_merged_as_members(self):
        base = ((), ((0, ()),), ())
        self.assertEqual(state_ingest(base, ((), ((0, ()),), ())), base)
        self.assertEqual(state_ingest(base, ((), ((0, (False,)),), ())), "D0")
        ordered = ((), ((0, (True, False)),), ())
        self.assertEqual(state_ingest(ordered, ((), ((0, (False, True)),), ())), "D0")
        self.assertEqual(state_ingest(base, ((), ((1, (False,)),), ())),
                         ((), ((1, (False,)), (0, ())), ()))

    def test_finite_states_and_typed_conflicts(self):
        self.assertEqual(len(list(initial_states())), 80)
        for state in initial_states():
            self.assertEqual(state_ingest(state, state), state)
        raw_counts = Counter(row[0] for row in raw_states())
        self.assertEqual(set(raw_counts), set("SFDA"))
        self.assertEqual(sum(raw_counts.values()), 16317)
        merged_counts = Counter(row[0] for row in finite_merges())
        self.assertEqual(sum(merged_counts.values()), 6400)
        self.assertTrue(all(merged_counts[k] > 0 for k in "SFD"))

    def test_actual_lean_every_import_and_merge(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/OriginFiniteKnowledge.olean"
        if not built.is_file():
            self.skipTest("Build Lean OriginFiniteKnowledge first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_finite_knowledge.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        expected = list(generic_raw()) + ["MERGE 37"] + list(generic_merges())
        expected += ["RAW 16317"] + list(raw_states())
        expected += ["FINITE 80 true true true"] + list(finite_merges())
        self.assertEqual(len(output), len(expected))
        for i, (actual, wanted) in enumerate(zip(output, expected, strict=True)):
            self.assertEqual(actual, wanted, f"row {i}")
