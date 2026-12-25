"""Independent eager partial evaluator and ordered semantic-read oracle."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import unittest

VALUES = (None, False, True)
STATES = tuple(product(VALUES, VALUES, (None, (), (False, True)), VALUES, VALUES))
RANK = {False: 0, None: 1, True: 2}
VALUE = {v: k for k, v in RANK.items()}
F0, F1 = ("free", 0), ("free", 1)
B0, B1 = ("bound", 0), ("bound", 1)


def atom(*args, scope=0):
    return ("atom", 0, len(args), scope, args)


FORMS = (
    atom(F0), atom(F0, F1), atom(F1, F0),
    ("any", ("request", 0, (F0,)), atom(B0)),
    ("every", ("request", 1, (F0, F1)), atom(B0)),
    ("every", ("fixed", (False, True)), ("any", ("request", 0, (B0,)), atom(B0, B1))),
    ("and", ("not", atom(F0)), ("or", atom(F0, F1), atom(F1, scope=1))),
    ("every", ("fixed", ()), atom(B0)),
    ("any", ("request", 1, (F1, F0)), atom(B0)),
    atom(("entity", False), scope=1),
)


def answer(state, token):
    f0, f1, low, p0, p1 = state
    if token[0] == "F":
        return {0: f0, 1: f1}.get(token[1])
    if token[0] == "D":
        return {(0, (False,)): low, (0, (True,)): (True, False, True),
                (1, (False, True)): low, (1, (True, False)): (False,)}.get(token[1:])
    if token[0] == "A":
        return {(0, 1, 0, (False,)): p0, (0, 1, 0, (True,)): p1,
                (0, 2, 0, (False, True)): p0, (0, 2, 0, (True, False)): p1,
                (0, 2, 0, (False, False)): True,
                (0, 2, 0, (True, True)): False}.get(token[1:])
    raise AssertionError(token)


def evaluate(formula, state, bound=()):
    reads = []

    def read(token):
        reads.append(token)
        return answer(state, token)

    def args_value(args, env):
        values = []
        for kind, key in args:
            value = (read(("F", key)) if kind == "free" else
                     env[key] if kind == "bound" else key)
            if value is None:
                return None
            values.append(value)
        return tuple(values)

    def go(node, env):
        op, *rest = node
        if op == "atom":
            key, arity, scope, args = rest
            values = args_value(args, env)
            return None if values is None else read(("A", key, arity, scope, values))
        if op == "not":
            return VALUE[2-RANK[go(rest[0], env)]]
        if op in ("and", "or"):
            a, b = [RANK[go(child, env)] for child in rest]
            return VALUE[min(a, b) if op == "and" else max(a, b)]
        domain, body = rest
        if domain[0] == "fixed":
            members = domain[1]
        else:
            key, args = domain[1:]
            values = args_value(args, env)
            members = None if values is None else read(("D", key, values))
        if members is None:
            return None
        values = [RANK[go(body, (e,) + env)] for e in members]
        return VALUE[min(values, default=2) if op == "every" else max(values, default=0)]

    return go(formula, bound), tuple(reads)


def code(value):
    return "U" if value is None else str(int(value))


def token_code(token):
    if token[0] == "F":
        return f"F{token[1]}"
    *prefix, items = token
    return prefix[0] + ":".join(map(str, prefix[1:])) + ":" + "".join(code(x) for x in items)


RESULTS = tuple(tuple(evaluate(f, s) for f in FORMS) for s in STATES)


def state_rows():
    for evaluated in RESULTS:
        yield "|".join(code(v) + ":" + ",".join(token_code(t) for t in reads)
                       for v, reads in evaluated)


def pair_rows():
    for old_state, old in zip(STATES, RESULTS, strict=True):
        for new_state, new in zip(STATES, RESULTS, strict=True):
            fields = []
            for (prev, trace), (actual, new_trace) in zip(old, new, strict=True):
                guard = all(answer(old_state, t) == answer(new_state, t) for t in trace)
                if guard:
                    assert (prev, trace) == (actual, new_trace)
                fields.append(("1" if guard else "0") + code(actual))
            yield "".join(fields)


class OriginSemanticTrace(unittest.TestCase):
    def test_exact_finite_traces(self):
        self.assertEqual(len(STATES), 243)
        self.assertEqual(len(list(state_rows())), 243)
        self.assertEqual(RESULTS[0][1][1], (("F", 0),))
        self.assertEqual(RESULTS[0][2][1], (("F", 1),))
        self.assertEqual(RESULTS[0][7], (True, ()))
        self.assertEqual(RESULTS[0][-1], (None, (("A", 0, 1, 1, (False,)),)))

    def test_missing_and_empty_domain_read_not_same(self):
        old = (False, None, None, True, False)
        new = (False, None, (), True, False)
        a, t = evaluate(FORMS[3], old)
        b, u = evaluate(FORMS[3], new)
        self.assertEqual((a,b), (None,False))
        self.assertEqual(t,u)
        self.assertNotEqual(answer(old,t[-1]), answer(new,t[-1]))

    def test_nonmonotone_revision_outside_trace_and_missing_read(self):
        old = (None, False, None, True, False)
        new = (None, True, (), False, True)
        changed = (False, True, (), False, True)
        a, trace = evaluate(FORMS[1], old)
        self.assertEqual((a, trace), evaluate(FORMS[1], new))
        self.assertTrue(all(answer(old,t)==answer(new,t) for t in trace))
        self.assertFalse(all(answer(old,t)==answer(changed,t) for t in trace))
        self.assertNotEqual(trace, evaluate(FORMS[1], changed)[1])

    def test_actual_lean_order_guard_and_reuse(self):
        root = Path(__file__).resolve().parents[1]
        if not (root / "Lean/.lake/build/lib/lean/Laiu/OriginSemanticTrace.olean").is_file():
            self.skipTest("Build Lean OriginSemanticTrace first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_semantic_trace.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        marker = output.index("--pairs--")
        self.assertEqual(marker, 243)
        for i, (actual, expected) in enumerate(zip(output[:marker], state_rows(), strict=True)):
            self.assertEqual(actual, expected, f"state {i}")
        summary = Counter()
        for i, (actual, expected) in enumerate(zip(output[marker+1:], pair_rows(), strict=True)):
            self.assertEqual(actual, expected, f"pair {i}")
            summary.update(actual[::2])
        self.assertEqual(sum(summary.values()), 590490)
        self.assertGreater(summary["1"], 0)
        self.assertGreater(summary["0"], 0)
