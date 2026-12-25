"""Minimum true cuts only among distinct structures accepted by the fragment."""
from collections import Counter
from itertools import combinations
from functools import lru_cache

from preference_grammar import assess, dialogue_rows, inspect, presentation_rows
from preference_profiles import TOKEN, MARKS, profile


def positions(phrase):
    """Letter/punctuation offsets of cuts between adjacent lexical tokens."""
    profile(phrase)
    offset = 0
    cuts = set()
    previous = False
    for token in TOKEN.findall(phrase):
        word = token not in MARKS
        if word and previous:
            cuts.add(offset)
        offset += len(token)
        previous = word
    return frozenset(cuts)


def spelling(phrase):
    return "".join(TOKEN.findall(phrase))


def minimum_cuts(original, competitors):
    """None if an accepted competitor preserves every original cut.

    Competitors must have the same exact letter/punctuation sequence and
    a different structure in an explicitly specified parser. Each must lose
    at least one forced cut. Use a minimum hitting set, lexicographic ties.
    """
    true = positions(original)
    misses = set()
    for other in competitors:
        if spelling(original) != spelling(other):
            raise ValueError("different exact spelling")
        missing = true - positions(other)
        if not missing:
            return None
        misses.add(missing)
    # A superset conflict is redundant: hitting its subset also hits it.
    misses = frozenset(m for m in misses if not any(n < m for n in misses))

    @lru_cache(maxsize=None)
    def visit(remaining):
        if not remaining:
            return ()
        conflict = min(remaining, key=lambda x: (len(x), tuple(sorted(x))))
        choices = []
        for cut in sorted(conflict):
            rest = visit(frozenset(m for m in remaining if cut not in m))
            choices.append(tuple(sorted((cut, *rest))))
        return min(choices, key=lambda x: (len(x), x))
    return visit(misses)


def brute_cuts(original, competitors):
    """Independent exhaustive subset oracle for small finite cases."""
    true = sorted(positions(original))
    if any(spelling(other) != spelling(original) for other in competitors):
        raise ValueError("different exact spelling")
    other_cuts = [positions(other) for other in competitors]
    for size in range(len(true)+1):
        for chosen in combinations(true, size):
            if all(not set(chosen) <= path for path in other_cuts):
                return chosen
    return None


def assess_cuts():
    cases = []
    for label, presentations in (("listening", presentation_rows()),
                                 ("dialogue-release", dialogue_rows())):
        _, rows = assess(presentations)
        for study, key, number, original, status, count, outcomes, accepted in rows:
            if status != "ok":
                continue
            cases.append((label, study, key, number, original, count, tuple(accepted), outcomes))
    phrases = list(dict.fromkeys(t for *_, original, count, accepted, outcomes in cases
                                for t in (original, *accepted)))
    parsed = dict(zip(phrases, inspect(phrases)))
    stats = Counter()
    details = []
    for label, study, key, number, original, count, accepted, outcomes in cases:
        signature = parsed[original]["signature"]
        others = [t for t in accepted if parsed[t]["signature"] != signature]
        chosen = minimum_cuts(original, others)
        if chosen != brute_cuts(original, others):
            raise AssertionError("independent minimum disagrees")
        stats[label + "_original_ok"] += 1
        stats[label + "_distinct_accepted"] += len(others)
        stats[label + "_unresolved"] += chosen is None
        stats[label + "_marked"] += bool(chosen)
        stats[label + "_zero"] += chosen == ()
        stats[label + "_outside_or_check_alternatives"] += count - len(accepted)
        details.append((study, key, number, original, tuple(others), chosen))
    return stats, details


def report():
    stats, details = assess_cuts()
    for name, value in sorted(stats.items()):
        print(f"{name}: {value}")
    for study, key, number, phrase, alternatives, cuts in details:
        if alternatives:
            print(study, key, number, phrase, alternatives, "minimum offsets:", cuts)


if __name__ == "__main__":
    report()
