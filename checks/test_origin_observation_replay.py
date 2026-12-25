"""Cross-formula coverage and combined partial observation replay."""
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import unittest
from test_origin_semantic_trace import STATES, FORMS, evaluate, code, token_code

def fields(state):
    results = [evaluate(f,state) for f in FORMS]
    keys = [frozenset(trace) for _,trace in results]
    for known in keys + [keys[i]|keys[j] for i,j in combinations_with_replacement(range(len(keys)),2)]:
        for value,trace in results:
            missing = next((t for t in trace if t not in known),None)
            yield ("M"+token_code(missing) if missing is not None else
                   code(value)+":"+",".join(token_code(t) for t in trace))

class OriginObservationReplay(unittest.TestCase):
    def test_cross_formula_and_combined_oracle(self):
        rows = [list(fields(s)) for s in STATES]
        self.assertEqual(len(rows),243)
        self.assertTrue(all(len(row)==650 for row in rows))
        self.assertEqual(sum(not x.startswith("M") for row in rows for x in row[:100]),8091)
        self.assertEqual(sum(not x.startswith("M") for row in rows for x in row[100:]),63162)

    def test_actual_lean_cross_formula_and_combined_replay(self):
        root=Path(__file__).resolve().parents[1]
        if not (root/"Lean/.lake/build/lib/lean/Laiu/OriginObservationReplay.olean").is_file():
            self.skipTest("Build Lean OriginObservationReplay first")
        output=subprocess.run(["lake","env","lean","-DwarningAsError=true","--run",
                               "../checks/origin_observation_replay.lean"],cwd=root/"Lean",
                              encoding="utf-8",capture_output=True,timeout=180,check=True)
        for i,(actual,state) in enumerate(zip(output.stdout.splitlines(),STATES,strict=True)):
            self.assertEqual(actual.split("|"),list(fields(state)),f"state {i}")
