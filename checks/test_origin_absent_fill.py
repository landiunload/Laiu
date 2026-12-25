import ast
from pathlib import Path
import subprocess
import unittest

from origin_absent_fill import all_small_counts, boundaries, large, reordered, small


class OriginAbsentFill(unittest.TestCase):
    def test_sufficient_budget(self):
        self.assertEqual(small(), (9072,(120744,13068,130464,13068,122256,13068),4968))

    def test_all_budgets(self):
        self.assertEqual(small(True), (45360,(516672,46548,611712,46548,540000,46548),19602))

    def test_large(self):
        self.assertEqual(large(), [
            (1,(2,0,2,0,2,0),(2,0,3,0,2,0)),
            (4,(36,6,26,6,26,6),(20,0,30,0,20,0)),
            (16,(1072,120,392,120,392,120),(272,0,408,0,272,0)),
            (64,(49856,2016,6176,2016,6176,2016),(4160,0,6240,0,4160,0))])

    def test_boundaries_and_row_order(self):
        self.assertEqual(boundaries(), [
            (4,0,6,0,6,0), (10,1,13,1,13,1), (1,0,1,0,1,0),
            (0,0,1,0,0,0), (2,0,2,0,2,0), (12,1,13,1,13,1),
            (6,1,6,1,6,1)])
        self.assertEqual(reordered(), [(21,2,26,2,26,2),(20,2,25,2,25,2),
                                      (20,2,23,2,23,2),(19,2,22,2,22,2)])

    def test_actual_lean_every_case_and_outcome(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/OriginAbsentFill.olean"
        if not built.is_file():
            self.skipTest("Build Lean OriginAbsentFill first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_absent_fill.lean", "--cases"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout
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
        self.assertEqual(len(actual), 45360)
        # Each actual Lean row is only emitted after checking all three exact
        # old/new outcomes and totals, plus the exact tail variant.
        # No output-equivalence test is inferred
        # from a checksum or aggregate.
        self.assertEqual(actual, [list(row) for row in all_small_counts()])
        self.assertEqual(chunks[1], [[n,*empty,*full] for n,empty,full in large()])
        self.assertEqual(chunks[2], [list(row) for row in boundaries()])
        self.assertEqual(chunks[3], [list(row) for row in reordered()])


    def test_tail_accumulator_actual_lean(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/OriginTailFill.olean"
        if not built.is_file():
            self.skipTest("Build Lean OriginTailFill first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_absent_fill.lean", "--accumulator-cases"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout
        self.assertEqual(ast.literal_eval(output), [1] * 25)


    def test_tail_long_trace_actual_lean(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/OriginTailFill.olean"
        if not built.is_file():
            self.skipTest("Build Lean OriginTailFill first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_absent_fill.lean", "--stress-cases"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout
        self.assertEqual(ast.literal_eval(output), [1] * 9)
