"""Independent finite comparison across pairs of distinct source contexts."""
from collections import Counter
from pathlib import Path
import subprocess
import unittest

from test_origin_semantic_trace import STATES, FORMS, evaluate, answer, code, token_code


def prepared():
    states=[s for s in STATES if s[1] is None and s[4] is False]
    return [[(value,trace,{t:answer(s,t) for t in trace})
             for value,trace in (evaluate(f,s) for f in FORMS)] for s in states]


def field(value,trace):
    return code(value)+":"+",".join(token_code(t) for t in trace)


def rows():
    data=prepared()
    for a in data:
        for b in data:
            yield ["C;C" if any(left[k]!=right[k] for k in left.keys() & right.keys())
                   else field(v,t)+";"+field(w,u)
                   for v,t,left in a for w,u,right in b]


class OriginObservationExtension(unittest.TestCase):
    def test_exact_cross_source_scope(self):
        count=Counter()
        for a in prepared():
            for b in prepared():
                for v,t,left in a:
                    for w,u,right in b:
                        shared=left.keys() & right.keys()
                        diff=[k for k in shared if left[k]!=right[k]]
                        count["pairs"]+=1
                        if diff:
                            count["conflict"]+=1
                            count["unknown_vs_known"]+=any((left[k] is None)!=(right[k] is None) for k in diff)
                            count["unknown_vs_empty_domain"]+=any(
                                k[0]=="D" and ((left[k] is None and right[k]==()) or
                                              (right[k] is None and left[k]==())) for k in diff)
                        else:
                            count["compatible"]+=1
                            count["disjoint"]+=not shared
        self.assertEqual(dict(count),dict(pairs=72900,compatible=59376,disjoint=42525,
                                               conflict=13524,unknown_vs_known=9256,unknown_vs_empty_domain=288))
        self.assertEqual(sum(row.count("C;C") for row in rows()),13524)

    def test_actual_lean_cross_source_extension(self):
        root=Path(__file__).resolve().parents[1]
        if not (root/"Lean/.lake/build/lib/lean/Laiu/OriginObservationExtension.olean").is_file():
            self.skipTest("Build Lean OriginObservationExtension first")
        output=subprocess.run(["lake","env","lean","-DwarningAsError=true","--run",
                      "../checks/origin_observation_extension.lean"],cwd=root/"Lean",
                      encoding="utf-8",capture_output=True,timeout=180,check=True)
        for i,(actual,expected) in enumerate(zip(output.stdout.splitlines(),rows(),strict=True)):
            self.assertEqual(actual.split("|"),expected,f"state pair {i}")


if __name__=="__main__":
    unittest.main()
