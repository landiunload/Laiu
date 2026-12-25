"""Independent finite semantic-join reference. No observation history is edited."""
from collections import Counter
from itertools import product

from origin_refinement import CODE, conjunction, disjunction, negate, quantified

BOOL = (None, False, True)
DOMAIN = (None, (), (False,), (True,))
DOMAIN_CODE = {None: "0", (): "1", (False,): "2", (True,): "3",
               (False, True): "4", (True, False): "5"}
KEYS = "FLHPQ"
UNKNOWN = (None,) * 5


def states():
    return product(BOOL, DOMAIN, DOMAIN, BOOL, BOOL)


def join(left, right):
    """Use a separate conflict discriminator, not a null value."""
    result = []
    for key, a, b in zip(KEYS, left, right, strict=True):
        if a is not None and b is not None and a != b:
            return key
        result.append(b if a is None else a)
    return tuple(result)


def evaluates(state):
    free, low, high, p0, p1 = state

    def domain(x):
        if x is None:
            return None
        return high if x else low

    def p(x):
        if x is None:
            return None
        return p1 if x else p0

    exists_free = quantified(domain(free), p, False)
    all_free = quantified(domain(free), p, True)
    claim = p(free)
    return (
        claim, negate(claim), exists_free, all_free,
        quantified((False, True), lambda x: quantified(domain(x), p, False), True),
        quantified((False, True), lambda x: quantified(domain(x), p, True), False),
        conjunction(exists_free, negate(all_free)),
        disjunction(claim, negate(exists_free)),
    )


def outcome(left, right):
    joined = join(left, right)
    if isinstance(joined, str):
        return joined
    free, low, high, p0, p1 = joined
    code = CODE[free] + DOMAIN_CODE[low] + DOMAIN_CODE[high] + CODE[p0] + CODE[p1]
    incoming = zip(evaluates(left), evaluates(right), evaluates(joined), strict=True)
    for a, b, result in incoming:
        if ((a is not None and a != result) or (b is not None and b != result)):
            raise AssertionError("A known incoming decision was lost")
        code += CODE[a] + CODE[b] + CODE[result]
    return code


def cases():
    for left, right in product(states(), repeat=2):
        yield outcome(left, right)


def boundary():
    left = (False, None, (True,), True, None)
    right = (None, (False,), None, None, False)
    empty = (None, (), None, None, None)
    order_a = (None, (False, True), None, None, None)
    order_b = (None, (True, False), None, None, None)
    return [outcome(left, right), outcome(right, left),
            outcome(UNKNOWN, empty), outcome(empty, UNKNOWN),
            outcome(order_a, order_b),
            outcome((False, (), None, None, None), (True, (False,), None, None, None)),
            outcome((None, None, None, False, None), (None, None, None, True, None))]


def counts():
    return Counter("accepted" if len(row) > 1 else row for row in cases())


if __name__ == "__main__":
    print(dict(counts()))
    print(boundary())
