"""Independent open-formula original-binding dependency comparison."""
from itertools import product
from pathlib import Path
import subprocess
import unittest
import test_origin_semantic_trace as b

class Env:
    def __init__(self,root,trace,local=()):
        self.root,self.trace,self.local=root,trace,local
    def __getitem__(self,key):
        if key<len(self.local):
            return self.local[key]
        i=key-len(self.local)
        self.trace.append(i)
        return self.root[i]
    def __radd__(self,prefix):
        return Env(self.root,self.trace,prefix+self.local)

B=lambda i:("bound",i)
F=b.F0
FORMS=[b.atom(B(0)),b.atom(B(1)),b.atom(F,B(0)),b.atom(B(1),F),
 ("any",("request",0,(B(0),)),b.atom(B(0),B(1))),
 ("every",("fixed",(False,True)),("any",("request",0,(B(1),)),b.atom(B(0),B(3)))),
 ("every",("fixed",()),b.atom(B(1),B(2))),
 ("and",b.atom(F,B(1)),("or",b.atom(B(0)),b.atom(B(1),scope=1)))]
BOUNDS=list(product((False,True),repeat=2))

def observed(f,state,root):
    touched=[]
    actual=b.evaluate(f,state,Env(root,touched))
    assert actual==b.evaluate(f,state,root)
    return actual,tuple(touched)

def guard_rows():
    for old,rev in zip(b.STATES,reversed(b.STATES),strict=True):
        for new in (old,rev):
            row=[]
            for f in FORMS:
                for a,c in product(BOUNDS,repeat=2):
                    (v,t),root=observed(f,old,a)
                    same=all(b.answer(old,key)==b.answer(new,key) for key in t) and all(a[k]==c[k] for k in root)
                    if same:
                        assert observed(f,new,c)==((v,t),root)
                    row.append("1" if same else "0")
            yield "".join(row)

class OriginOuterContext(unittest.TestCase):
    def test_exact_finite_guard(self):
        rows=list(guard_rows())
        self.assertEqual(sum(map(len,rows)),62208)
        self.assertEqual(sum(x.count("1") for x in rows),23796)

    def test_actual_lean_outer_context(self):
        root=Path(__file__).resolve().parents[1]
        if not (root/"Lean/.lake/build/lib/lean/Laiu/OriginOuterContext.olean").is_file():
            self.skipTest("Build Lean OriginOuterContext first")
        output=subprocess.run(["lake","env","lean","-DwarningAsError=true","--run",
              "../checks/origin_outer_context.lean"],cwd=root/"Lean",encoding="utf-8",
              capture_output=True,check=True,timeout=180).stdout.splitlines()
        marker=output.index("--guards--")
        self.assertEqual(marker,243)
        for state,row in zip(b.STATES,output[:marker],strict=True):
            for (f,env),field in zip(product(FORMS,BOUNDS),row.split("|"),strict=True):
                (v,t),bound=observed(f,state,env)
                expected=b.code(v)
                values,trace=field.split(":",1)
                self.assertEqual(values,expected*2)
                tokens=trace.split(",") if trace else []
                self.assertEqual([x for x in tokens if not x.startswith("B")],[b.token_code(z) for z in t])
                self.assertEqual([int(x[1:]) for x in tokens if x.startswith("B")],list(bound))
        self.assertEqual(output[marker+1:],list(guard_rows()))
