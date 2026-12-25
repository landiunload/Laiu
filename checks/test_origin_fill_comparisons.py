import ast
from pathlib import Path
import subprocess
import unittest

from origin_fill_comparisons import (all_small_counts, boundaries, large,
                                     reordered, small)


class OriginFillComparisons(unittest.TestCase):
    def test_sufficient_budget(self):
        cases, counts, ranking = small()
        self.assertEqual((cases, counts), (9072,(133812,143532,135324)))
        self.assertEqual(tuple(ranking[k] for k in ("hybrid_saves_linear",
                         "hybrid_saves_restarted","hybrid_worse_restarted")),
                         (2592,2619,1755))

    def test_all_budgets(self):
        cases, counts, ranking = small(True)
        self.assertEqual((cases, counts), (45360,(563220,658260,586548)))
        self.assertEqual(tuple(ranking[k] for k in ("hybrid_saves_linear",
                         "hybrid_saves_restarted","hybrid_worse_restarted")),
                         (18144,9207,8289))

    def test_large_and_early_failures(self):
        self.assertEqual(large(), [(1,(2,2,2),(2,3,2)),
                                   (4,(42,32,32),(20,30,20)),
                                   (16,(1192,512,512),(272,408,272)),
                                   (64,(51872,8192,8192),(4160,6240,4160))])
        self.assertEqual(boundaries(), [(4,6,6),(11,14,14),(1,1,1),(0,1,0),(2,2,2)])

    def test_row_order(self):
        self.assertEqual(reordered(), [(23,28,28),(22,27,27),(22,25,25),(21,24,24)])

    def test_actual_lean_every_case(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/OriginFillComparisonCost.olean"
        if not built.is_file():
            self.skipTest("Build Lean OriginFillComparisonCost first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_fill_comparisons.lean", "--cases"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout
        # Parse one invocation: all 45,360 cases, plus large/boundary lists.
        # Avoid recomputing the same matrix through a second process.
        chunks, lines = [], []
        for line in output.splitlines():
            if line.startswith("[") and lines:
                chunks.append(ast.literal_eval("\n".join(lines)))
                lines = []
            lines.append(line)
        if lines:
            chunks.append(ast.literal_eval("\n".join(lines)))
        self.assertEqual(len(chunks), 4)
        actual = chunks[0]
        expected = [list(triple) for triple in all_small_counts()]
        self.assertEqual(len(actual), 45360)
        self.assertEqual(actual, expected)
        self.assertEqual(chunks[1], [[n,*empty,*full] for n,empty,full in large()])
        self.assertEqual(chunks[2], [list(row) for row in boundaries()])
        self.assertEqual(chunks[3], [list(row) for row in reordered()])
