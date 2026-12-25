"""Independent exhaustive Boolean slot coverage and actual evaluator checks."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import unittest

from test_origin_alternatives import evaluate as base_evaluate, agreement, VALUES, DOMAINS


def completions(vector):
    return [a for a in product((False, True), repeat=len(vector))
            if all(v is None or v == b for v, b in zip(vector, a, strict=True))]


def vectors():
    for n in range(7):
        yield from product(VALUES, repeat=n)


def vector_rows():
    for vector in vectors():
        assignments = completions(vector)
        yield str(len(assignments)) + ":" + ",".join(
            "".join(str(int(b)) for b in a) for a in assignments)


def evaluate(state):
    # Same relation and arguments but distinct scope: no specified slot.
    return base_evaluate(state) + (None,)


def scenario(state, slots):
    models = []
    for assignment in completions(tuple(state[i] for i in slots)):
        candidate = list(state)
        for i, b in zip(slots, assignment, strict=True):
            candidate[i] = b
        models.append(evaluate(tuple(candidate)))
    row = "".join(agreement([model[i] for model in models]) for i in range(16))
    bounded = [row if len(models) <= budget else "N" * 16 for budget in range(5)]
    return row, ";".join([row, *bounded])


def semantic_cases():
    scopes = ((), (3,), (4,), (3, 4), (4, 3))
    for state in product(VALUES, DOMAINS, (None, (), (False, True)), VALUES, VALUES, VALUES):
        yield state, [scenario(state, slots) for slots in scopes]


class OriginScopedCompletions(unittest.TestCase):
    def test_exact_finite_coverage_and_no_duplicates(self):
        count = 0
        total = 0
        for vector in vectors():
            assignments = completions(vector)
            count += 1
            total += len(assignments)
            self.assertEqual(len(assignments), 2 ** vector.count(None))
            self.assertEqual(len(set(assignments)), len(assignments))
        self.assertEqual((count, total), (1093, 5461))

    def test_actual_scope_boundaries_and_budget(self):
        state = (False, None, None, None, None, None)
        no_slots, _ = scenario(state, ())
        both, bounded = scenario(state, (3, 4))
        self.assertEqual(no_slots[8], "U")
        self.assertEqual(both[8], "1")
        self.assertEqual(both[2:4], "UU")  # missing domain remains missing
        self.assertEqual(both[11], "U")  # unresolved outside free variable
        self.assertEqual(both[-1], "U")  # identical relation/arguments, different scope
        self.assertEqual(bounded.split(";")[1:5], ["N" * 16] * 4)
        self.assertEqual(bounded.split(";")[5], both)
        empty = (False, (), None, None, None, None)
        self.assertEqual(scenario(empty, (3, 4))[0][2:4], "01")

    def test_every_known_result_preserved_and_scope_order(self):
        count = Counter()
        for state, scopes in semantic_cases():
            old = evaluate(state)
            self.assertEqual(scopes[3], scopes[4])
            for result, bounded in scopes:
                count.update(result)
                self.assertNotIn("E", result)
                for prior, answer in zip(old, result, strict=True):
                    if prior is not None:
                        self.assertEqual(answer, "1" if prior else "0")
                self.assertEqual(result[-1], "U")
                self.assertEqual(bounded.split(";")[1], "N" * 16)
        self.assertEqual(sum(count.values()), 97200)

    def test_actual_lean_every_assignment_and_result(self):
        root = Path(__file__).resolve().parents[1]
        if not (root / "Lean/.lake/build/lib/lean/Laiu/OriginScopedCompletions.olean").is_file():
            self.skipTest("Build Lean OriginScopedCompletions first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_scoped_completions.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        marker = output.index("--semantic--")
        self.assertEqual(marker, 1093)
        for i, (actual, expected) in enumerate(zip(output[:marker], vector_rows(), strict=True)):
            self.assertEqual(actual, expected, f"vector {i}")
        for i, (actual, (_, scopes)) in enumerate(zip(output[marker+1:], semantic_cases(), strict=True)):
            self.assertEqual(actual, "|".join(row for _, row in scopes), f"state {i}")
