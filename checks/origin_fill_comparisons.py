"""Independent finite complete-key comparison model for ORIGIN-31.

This implementation uses direct recursive event traversal, not the Lean
counter's reconstruction of a stopped prefix from an eager lookup trace.
It counts each complete-key equality tested in list lookup. Other work
(answer equality, allocation, resolver argument construction) is not counted.
"""
from collections import Counter
from itertools import product
from time import perf_counter
from statistics import median

TOKENS = ((0, (False, True)), (0, (True, False)), (1, (False,)), (1, (True,)))
T0, T1, T2, T3 = TOKENS
ANSWERS = (None, (), (False, True, False))
MISSING = object()


class CounterModel:
    def __init__(self):
        self.count = 0

    def lookup(self, rows, key):
        for rowkey, answer in rows:
            self.count += 1
            if rowkey == key:
                return answer
        return MISSING

    def compatible(self, old, reference):
        return all(self.lookup(reference, key) == answer for key, answer in old)

    def visit(self, formula, rows):
        """One lookup per yielded token, then recurse only through known members."""
        if formula == "atom":
            return
        op = formula[0]
        if op == "neg":
            yield from self.visit(formula[1], rows)
        elif op == "join":
            yield from self.visit(formula[1], rows)
            yield from self.visit(formula[2], rows)
        elif op == "fixed":
            for value in formula[1]:
                yield from self.visit(formula[2](value), rows)
        elif op == "request":
            key = formula[1]
            if key is None:
                return
            answer = self.lookup(rows, key)
            yield key, answer
            if answer is not MISSING and answer is not None:
                for value in answer:
                    yield from self.visit(formula[2](value), rows)
        else:
            raise ValueError(op)

    def first_gap(self, formula, rows):
        for index, (key, answer) in enumerate(self.visit(formula, rows)):
            if answer is MISSING:
                return index, key
        return None

    def observe(self, rows, token, answer):
        # Actual CheckedSnapshot.observe repeats the key lookup on a missing row.
        old = self.lookup(rows, token)
        if old is MISSING:
            return rows + [(token, answer)]
        if old == answer:
            return rows
        return None

    def fill_gap(self, old, reference, token, budget, index):
        if not budget:
            return ("budget", index, token), old
        answer = self.lookup(reference, token)
        if answer is MISSING:
            return ("unavailable", index, token), old
        updated = self.observe(old, token, answer)
        if updated is None:
            return ("conflict", index, token), old
        return ("ok",), updated

    def walk(self, tokens, start_index, old, reference, budget):
        added = []
        for index, key in enumerate(tokens, start_index):
            if self.lookup(old, key) is not MISSING:
                continue
            outcome, updated = self.fill_gap(old, reference, key, budget, index)
            if outcome != ("ok",):
                return outcome
            added.extend(updated[len(old):])
            old = updated
            budget -= 1
        return ("ok", tuple(old), tuple(added))

    def restarted(self, formula, old, reference, budget):
        added = []
        while True:
            gap = self.first_gap(formula, old)
            if gap is None:
                return ("ok", tuple(old), tuple(added))
            outcome, updated = self.fill_gap(old, reference, gap[1], budget, gap[0])
            if outcome != ("ok",):
                return outcome
            added.extend(updated[len(old):])
            old = updated
            budget -= 1

    def linear(self, formula, old, reference, budget):
        tokens = [key for key, _ in self.visit(formula, reference)]
        return self.walk(tokens, 0, old, reference, budget)

    def hybrid(self, formula, old, reference, budget):
        gap = self.first_gap(formula, old)
        if gap is None:
            return ("ok", tuple(old), ())
        outcome, updated = self.fill_gap(old, reference, gap[1], budget, gap[0])
        if outcome != ("ok",):
            return outcome
        tokens = [key for key, _ in self.visit(formula, reference)]
        rest = self.walk(tokens[gap[0]+1:], gap[0]+1, updated, reference, budget-1)
        if rest[0] != "ok":
            return rest
        return ("ok", rest[1], tuple(updated[len(old):]) + rest[2])


def leaf(_):
    return "atom"


def nested(value):
    return ("request", (1, (value,)), leaf)


FORMS = (
    ("request", T0, leaf), ("request", T1, leaf), ("request", T0, nested),
    ("join", ("request", T0, nested), ("request", T1, leaf)),
    ("join", ("request", T1, leaf), ("neg", ("request", T0, nested))),
    ("fixed", (False, True, False), nested), ("request", None, leaf),
)


def measure(mode, formula, old, reference, budget):
    counter = CounterModel()
    old, reference = list(old), list(reference)
    if not counter.compatible(old, reference):
        return ("incompatible",), counter.count
    result = getattr(counter, mode)(formula, old, reference, budget)
    return result, counter.count


def expected_saving(formula, old, reference, budget):
    # Independent actual branch decision: either the hybrid reaches the
    # eager reference traversal or refuses/finishes before it.
    branch = CounterModel()
    old, reference = list(old), list(reference)
    if not branch.compatible(old, reference):
        return 0
    gap = branch.first_gap(formula, old)
    if gap is not None:
        outcome, _ = branch.fill_gap(old, reference, gap[1], budget, gap[0])
        if outcome == ("ok",):
            return 0
    eager = CounterModel()
    list(eager.visit(formula, reference))
    return eager.count


def compare(formula, old, reference, budget):
    outputs = [measure(mode, formula, old, reference, budget)
               for mode in ("restarted", "linear", "hybrid")]
    assert outputs[0][0] == outputs[1][0] == outputs[2][0], outputs
    counts = tuple(row[1] for row in outputs)
    assert counts[2] <= counts[1], counts
    assert counts[1]-counts[2] == expected_saving(formula,old,reference,budget), counts
    return counts


def fixture_rows():
    for answers in product(ANSWERS, repeat=4):
        reference = tuple(zip(TOKENS, answers))
        for mask in range(16):
            old = tuple(row for i,row in enumerate(reference) if mask & (1 << (3-i)))
            yield reference, old


def all_small_counts():
    for reference, old in fixture_rows():
        for formula in FORMS:
            for budget in range(5):
                yield compare(formula, old, reference, budget)


def small(budgets=False):
    totals = [0,0,0]
    cases = 0
    ranking = Counter()
    for reference, old in fixture_rows():
        for formula in FORMS:
            for budget in (range(5) if budgets else (len(reference)-len(old),)):
                counts = compare(formula, old, reference, budget)
                totals = [a+b for a,b in zip(totals,counts)]
                cases += 1
                ranking["hybrid_saves_linear"] += counts[2] < counts[1]
                ranking["hybrid_saves_restarted"] += counts[2] < counts[0]
                ranking["hybrid_worse_restarted"] += counts[2] > counts[0]
    return cases, tuple(totals), ranking


def many(n):
    form = "atom"
    for k in range(n):
        form = ("join", ("request", (k, ()), leaf), form)
    return form


def many_rows(n):
    return tuple(((k, ()), (True,)) for k in range(n))


def large():
    out = []
    for n in (1,4,16,64):
        reference = many_rows(n)
        f = many(n)
        out.append((n, compare(f, (), reference, n), compare(f, reference, reference, 0)))
    return out


def boundaries():
    # Missing reference, exhausted budget, incompatible and known unknown
    # versus known empty (both separate from absence).
    return [
        compare(FORMS[2], (), ((T0,(False,True)),), 3),
        compare(FORMS[2], ((T0,(False,True)),), ((T0,(False,True)),(T2,None),(T3,None)), 1),
        compare(FORMS[0], ((T0,None),), ((T0,()),), 1),
        compare(FORMS[0], (), ((T0,None),), 0),
        compare(FORMS[0], (), ((T0,()),), 1),
    ]


def reordered():
    reference = ((T0,(False,True,False)), (T1,()), (T2,None), (T3,()))
    return [compare(FORMS[2], old, ref, 4)
            for ref in (reference, tuple(reversed(reference)))
            for old in ((reference[0],reference[2]), (reference[2],reference[0]))]


def report():
    print("Sufficient budget:", small())
    print("All five budgets:", small(True))
    print("Large (n, empty old, complete old):", large())
    print("Boundary scenarios:", boundaries())
    print("Different row orders:", reordered())


def benchmark():
    times = []
    for _ in range(7):
        start = perf_counter()
        small()
        times.append((perf_counter()-start)*1000)
    print("All 9072 independent comparisons, ms:", [round(t,3) for t in times],
          "median",round(median(times),3))


if __name__ == "__main__":
    report()
    benchmark()
