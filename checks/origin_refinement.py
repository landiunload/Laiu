"""Independent finite reference for information updates; no human semantics."""
from collections import Counter
from itertools import product


def updates(values):
    yield None, None
    for value in values:
        yield None, value
        yield value, value


BOOL = tuple(updates((False, True)))
DOMAIN = tuple(updates(((), (False,), (True,), (False, True))))
RANK = {False: 0, None: 1, True: 2}
VALUE = {v: k for k, v in RANK.items()}
CODE = {None: "0", False: "1", True: "2"}


def negate(x):
    return VALUE[2-RANK[x]]


def conjunction(x, y):
    return VALUE[min(RANK[x], RANK[y])]


def disjunction(x, y):
    return VALUE[max(RANK[x], RANK[y])]


def quantified(domain, predicate, universal):
    if domain is None:
        return None
    ranks = [RANK[predicate(entity)] for entity in domain]
    return VALUE[min(ranks, default=2) if universal else max(ranks, default=0)]


def evaluate(state):
    free, low, high, p0, p1, q = state

    def domain(x):
        if x is None:
            return None
        return high if x else low

    def p(x):
        if x is None:
            return None
        return p1 if x else p0

    def q_at(x):
        return None if x is None else q

    exists_free = quantified(domain(free), p, False)
    all_free = quantified(domain(free), p, True)
    claim = p(free)
    q_free = q_at(free)
    return (
        claim, negate(claim), exists_free, all_free,
        quantified((False, True), lambda x: quantified(domain(x), p, False), True),
        quantified((False, True), lambda x: quantified(domain(x), q_at, True), False),
        conjunction(exists_free, negate(all_free)),
        disjunction(q_free, negate(exists_free)),
        disjunction(claim, negate(claim)),
        conjunction(q_free, all_free),
        True, None,
    )


def cases():
    for changes in product(BOOL, DOMAIN, DOMAIN, BOOL, BOOL, BOOL):
        old = evaluate(tuple(pair[0] for pair in changes))
        new = evaluate(tuple(pair[1] for pair in changes))
        yield old, new


def compare_lines():
    for old, new in cases():
        # Direct reference computes the new result, not a cached decision.
        # The third digit is that same independently evaluated new value.
        yield "".join(CODE[a] + CODE[b] + CODE[b] for a, b in zip(old, new, strict=True))


def counts():
    transitions = Counter()
    for old, new in cases():
        for a, b in zip(old, new, strict=True):
            if a is not None and a != b:
                raise AssertionError("A known result changed under refinement")
            transitions[a, b] += 1
    return transitions


if __name__ == "__main__":
    for (old, new), n in counts().items():
        print(f"{old!s:5} -> {new!s:5}: {n}")
