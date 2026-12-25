"""Independent finite known-record oracle, distinct from observation histories."""
from collections import Counter
from itertools import product

from origin_knowledge_join import evaluates
from origin_refinement import CODE

GENERIC_RECORDS = tuple(product(range(3), (False, True)))
DOMAIN_VALUES = ((), (False,), (True,), (False, True), (True, False))
DOMAIN_CODES = {v: str(i) for i, v in enumerate(DOMAIN_VALUES)}


def all_lists(items, depth):
    yield ()
    if depth:
        for head in items:
            for tail in all_lists(items, depth-1):
                yield (head,) + tail


def ingest(base, records):
    """Return a conflict key or the exact distinct rows in prepend order."""
    rows = list(base)
    known = dict(base)
    for key, value in records:
        if key in known:
            if known[key] != value:
                return key
        else:
            known[key] = value
            rows.insert(0, (key, value))
    return tuple(rows)


def generic_rows(rows):
    return "".join(str(k) + str(int(v)) for k, v in rows)


def generic_outcome(result):
    return "E" + str(result) if isinstance(result, int) else "O" + generic_rows(result)


def generic_raw():
    for records in all_lists(GENERIC_RECORDS, 5):
        yield generic_outcome(ingest((), records))


def generic_merges():
    good = [state for raw in all_lists(GENERIC_RECORDS, 2)
            if not isinstance(state := ingest((), raw), int)]
    for left, right in product(good, repeat=2):
        yield generic_outcome(ingest(left, right))


def state_ingest(base, raw):
    result = []
    for kind, known, incoming in zip("FDA", base, raw, strict=True):
        accepted = ingest(known, incoming)
        if isinstance(accepted, int):
            return kind + str(accepted)
        result.append(accepted)
    return tuple(result)


def state_rows(state):
    free, domains, atoms = state
    return (generic_rows(free) + "|" +
            "".join(str(k) + DOMAIN_CODES[v] for k, v in domains) + "|" +
            generic_rows(atoms))


def raw_states():
    for state in product(all_lists(((0, False), (0, True)), 2),
                         all_lists(tuple(product(range(2), DOMAIN_VALUES)), 2),
                         all_lists(tuple(product(range(2), (False, True))), 2)):
        result = state_ingest(((), (), ()), state)
        yield result if isinstance(result, str) else "S" + state_rows(result)


def initial_states():
    free = ((), ((0, False),), ((0, True),), ((0, False), (0, False)))
    domains = ((), ((0, ()),), ((1, (True,)),), ((0, (True, False)),),
               ((0, (False, True)), (0, (False, True))))
    atoms = ((), ((0, True),), ((1, False),), ((0, True), (1, True)))
    for raw in product(free, domains, atoms):
        result = state_ingest(((), (), ()), raw)
        assert not isinstance(result, str)
        yield result


def view(state):
    free, domains, atoms = map(dict, state)
    return free.get(0), domains.get(0), domains.get(1), atoms.get(0), atoms.get(1)


def finite_merges():
    for left, right in product(initial_states(), repeat=2):
        merged = state_ingest(left, right)
        if isinstance(merged, str):
            yield merged
            continue
        triples = zip(evaluates(view(left)), evaluates(view(right)),
                      evaluates(view(merged)), strict=True)
        suffix = ""
        for a, b, result in triples:
            assert a is None or a == result
            assert b is None or b == result
            suffix += CODE[a] + CODE[b] + CODE[result]
        yield "S" + state_rows(merged) + "|" + suffix


def counts():
    return [dict(Counter(row[0] for row in cases)) for cases in
            (generic_raw(), generic_merges(), raw_states(), finite_merges())]


if __name__ == "__main__":
    for counts_by_kind in counts():
        print(counts_by_kind)
