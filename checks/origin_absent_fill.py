"""Independent direct-traversal experiment: reuse local absence, not observe.

The subclass asserts the premise independently without charging that
assertion to the model. The actual optional Lean paths carry erased proofs.
No existing fill or human-language rule is changed.
"""
from collections import Counter
from origin_fill_comparisons import (CounterModel, FORMS, fixture_rows, many,
                                     many_rows, TOKENS, MISSING)

MODES = ("restarted", "linear", "hybrid")
T0,T1,T2,T3 = TOKENS


class AbsentCounterModel(CounterModel):
    def __init__(self):
        super().__init__()
        self.removed = 0

    def observe(self, rows, token, answer):
        # The preceding direct scan/walk checked the identical immutable
        # row set. Independently validate the premise; the proof itself
        # does not execute this extra validation in the optimized algorithm.
        if any(key == token for key,_ in rows):
            raise AssertionError("Only a genuinely absent token may be appended")
        self.removed += len(rows)
        return rows + [(token,answer)]


def measure_pair(mode, formula, old, reference, budget):
    old_rows, reference_rows = list(old), list(reference)
    previous = CounterModel()
    candidate = AbsentCounterModel()
    allowed = previous.compatible(old_rows, reference_rows)
    assert candidate.compatible(old_rows, reference_rows) == allowed
    if allowed:
        base = getattr(previous, mode)(formula, old_rows, reference_rows, budget)
        new = getattr(candidate, mode)(formula, old_rows, reference_rows, budget)
    else:
        base = new = ("incompatible",)
    assert new == base, (mode, new, base)
    assert previous.count == candidate.count + candidate.removed
    return base, (candidate.count, candidate.removed)


def compare(formula, old, reference, budget):
    actual = [measure_pair(mode,formula,old,reference,budget) for mode in MODES]
    assert actual[0][0] == actual[1][0] == actual[2][0]
    # The number of tested absent rows depends on the ordered additions prior
    # to termination. It is the same across equivalent fills, including refusal.
    costs = tuple(n for _, pair in actual for n in pair)
    assert costs[1] == costs[3] == costs[5], costs
    return costs


def all_small_counts(budgets=True):
    for reference, old in fixture_rows():
        for formula in FORMS:
            for budget in (range(5) if budgets else (len(reference)-len(old),)):
                yield compare(formula,old,reference,budget)


def small(budgets=False):
    totals = [0]*6
    cases = 0
    nonzero = 0
    for row in all_small_counts(budgets):
        totals = [a+b for a,b in zip(totals,row)]
        cases += 1
        nonzero += row[1]>0
    return cases, tuple(totals), nonzero


def large():
    out = []
    for n in (1,4,16,64):
        reference = many_rows(n)
        f = many(n)
        out.append((n, compare(f,(),reference,n), compare(f,reference,reference,0)))
    return out


def boundaries():
    return [
        compare(FORMS[2], (), ((T0,(False,True)),), 3),
        compare(FORMS[2], ((T0,(False,True)),), ((T0,(False,True)),(T2,None),(T3,None)), 1),
        compare(FORMS[0], ((T0,None),), ((T0,()),), 1),
        compare(FORMS[0], (), ((T0,None),), 0),
        compare(FORMS[0], (), ((T0,()),), 1),
        # Several successful appends before an unavailable answer. No failed
        # invocation ever publishes the partially updated snapshot.
        compare(FORMS[2], (), ((T0,(False,True)),(T2,())), 4),
        # Same key but reversed ordered parameters are distinct.
        compare(FORMS[1], ((T0,None),), ((T0,None),(T1,())), 1),
    ]


def reordered():
    reference = ((T0,(False,True,False)), (T1,()), (T2,None), (T3,()))
    return [compare(FORMS[2], old, ref, 4)
            for ref in (reference, tuple(reversed(reference)))
            for old in ((reference[0],reference[2]), (reference[2],reference[0]))]


def report():
    print("Sufficient budget (cases, kept/removed by mode, nonzero):", small())
    print("All five budgets:", small(True))
    print("Large (n, empty old, complete old):", large())
    print("Boundary scenarios:", boundaries())
    print("Different row orders:", reordered())


if __name__ == "__main__":
    report()
