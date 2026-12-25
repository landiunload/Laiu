"""Independent finite correlated constraint and budget oracle."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import unittest

from test_origin_scoped_completions import completions, evaluate, agreement, VALUES, DOMAINS


def permitted(bits, mask):
    index = sum(int(b) << (len(bits) - i - 1) for i, b in enumerate(bits))
    return bool(mask & (1 << index))


def vector_cases():
    for n in range(4):
        masks = range(2 ** (2 ** n)) if n <= 2 else (0, 255, 170, 85, 129, 126)
        for vector in product(VALUES, repeat=n):
            for mask in masks:
                yield [a for a in completions(vector) if permitted(a, mask)]


def vector_rows():
    for assignments in vector_cases():
        yield str(len(assignments)) + ":" + ",".join(
            "".join(str(int(b)) for b in a) for a in assignments)


def scenario(state, mask):
    base = completions(state[3:5])
    models = [evaluate(state[:3] + a + state[5:]) for a in base if permitted(a, mask)]
    row = "".join(agreement([model[i] for model in models]) for i in range(16))
    bounded = [row if len(base) <= budget else "N" * 16 for budget in (0, 2, 4)]
    return row, ";".join([row, *bounded])


def semantic_cases():
    for state in product(VALUES, DOMAINS, (None, (), (False, True)), VALUES, VALUES, VALUES):
        yield state, [scenario(state, mask) for mask in range(16)]


class OriginConstrainedCompletions(unittest.TestCase):
    def test_exact_finite_filter_cases(self):
        rows = list(vector_cases())
        self.assertEqual(len(rows), 320)
        self.assertTrue(all(len(set(row)) == len(row) for row in rows))
        self.assertEqual(rows[0], [])
        self.assertEqual(rows[1], [()])
        self.assertGreater(sum(not row for row in rows), 0)

    def test_correlation_empty_unknown_and_refusal_are_distinct(self):
        state = (False, None, None, None, None, None)
        equal, _ = scenario(state, 9)
        crossed, _ = scenario(state, 6)
        unconstrained, _ = scenario(state, 15)
        self.assertEqual((equal[14], crossed[14], unconstrained[14]), ("1", "0", "U"))
        self.assertEqual(equal[-1], "U")  # same relation and args, outside scope
        self.assertEqual(equal[2:4], "UU")  # missing domain not completed
        empty, bounded = scenario(state, 0)
        self.assertEqual(empty, "E"*16)
        self.assertEqual(bounded.split(";")[1:3], ["N"*16]*2)
        self.assertEqual(bounded.split(";")[3], empty)
        known = (False, (), None, True, False, None)
        self.assertEqual(scenario(known, 9)[0], "E"*16)
        self.assertEqual(scenario(known, 6)[0][2:4], "01")

    def test_nonempty_strengthening_and_known_preservation(self):
        count = Counter()
        for state, scopes in semantic_cases():
            old = evaluate(state)
            for mask, (row, bounded) in enumerate(scopes):
                count.update(row)
                self.assertEqual(bounded.split(";")[1], "N"*16)
                if row[0] == "E":
                    self.assertEqual(row, "E"*16)
                    continue
                for prior, answer in zip(old, row, strict=True):
                    if prior is not None:
                        self.assertEqual(answer, "1" if prior else "0")
                for weak in range(16):
                    if mask & weak == mask:
                        weak_row = scopes[weak][0]
                        self.assertTrue(all(a not in "01" or a == b
                                            for a, b in zip(weak_row, row, strict=True)))
        self.assertEqual(sum(count.values()), 311040)

    def test_actual_lean_every_constrained_assignment_and_outcome(self):
        root = Path(__file__).resolve().parents[1]
        if not (root / "Lean/.lake/build/lib/lean/Laiu/OriginConstrainedCompletions.olean").is_file():
            self.skipTest("Build Lean OriginConstrainedCompletions first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_constrained_completions.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        marker = output.index("--semantic--")
        self.assertEqual(marker, 320)
        for i, (actual, expected) in enumerate(zip(output[:marker], vector_rows(), strict=True)):
            self.assertEqual(actual, expected, f"vector {i}")
        semantic = (row for _, scopes in semantic_cases() for _, row in scopes)
        for i, (actual, expected) in enumerate(zip(output[marker+1:], semantic, strict=True)):
            self.assertEqual(actual, expected, f"semantic {i}")
