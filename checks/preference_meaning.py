"""A separate finite structural and cost check for the semantic witnesses.

No new lexical rule or human preference. The actual browser parser supplies
the structure; a synthetic table can assign the distinct structures any truth.
The Lean witness checks the real formula semantics separately.
"""
from itertools import product

from preference_grammar import inspect
from preference_profiles import profile


ORIGINAL = ("и бис а", "и би са", "и нэм ил", "инэ мил")
MARKED = ("и бис ас а", "и би ас са", "и нэм ас ил")


def projection(parsed):
    if parsed["status"] != "ok":
        raise ValueError("outside the supported fragment")
    sig = parsed["signature"]
    main = sig["main"]
    if (sig["kind"] != "statement" or not main or sig["child"] is not None
            or sig["preface"] is not None or sig["answer"] is not None):
        raise ValueError("not a simple standalone statement")
    # Keep every field except the existing orthographic object marker.
    return tuple((name, tuple(value) if isinstance(value, list) else value)
                 for name, value in sorted(main.items()) if name != "mark")


def assess():
    parsed = inspect([*ORIGINAL, *MARKED])
    keys = [projection(row) for row in parsed]
    if len(set(keys[:4])) != 4 or keys[4:] != keys[:3]:
        raise AssertionError("Unexpected structure or optional mark distinction")
    assignments = []
    for bits in product((False, True), repeat=4):
        model = dict(zip(keys[:4], bits))
        result = tuple(model[key] for key in keys)
        assignments.append((bits, result))
    changes = []
    for original, marked in zip(ORIGINAL, MARKED):
        p, q = profile(original), profile(marked)
        changes.append((original, marked, q.beats-p.beats,
                        q.words-p.words, q.marked_joins-p.marked_joins))
    return assignments, changes


def report():
    assignments, changes = assess()
    # The independent synthetic browser projection, not the actual meanings
    # of words, has the four independent fields of the Lean witness.
    print("Actual fragment structures accepted: 7/7")
    print("Synthetic truth assignments:", len(assignments))
    print("Pair1 distinguishes:", sum(row[1][0]!=row[1][1] for row in assignments))
    print("Pair2 distinguishes:", sum(row[1][2]!=row[1][3] for row in assignments))
    print("Both distinguish:", sum(row[1][0]!=row[1][1] and row[1][2]!=row[1][3]
                                  for row in assignments))
    for original, marked, beats, words, joins in changes:
        print(f"{original} | {marked}: Δbeats {beats}, Δwords {words}, Δmarked joins {joins}")


def benchmark():
    """Compare identical batch lengths using the same actual Node adapter.
    This includes process startup and JSON serialization, not speech speed.
    """
    from statistics import median
    from time import perf_counter
    batches = {"unmarked": list(ORIGINAL[:3]) * 1000,
               "marked": list(MARKED) * 1000}
    samples = {name: [] for name in batches}
    for batch in batches.values():
        assert all(row["status"] == "ok" for row in inspect(batch))
    for trial in range(7):
        order = list(batches)
        if trial % 2:
            order.reverse()
        for name in order:
            start = perf_counter()
            result = inspect(batches[name])
            samples[name].append((perf_counter()-start)*1000)
            assert all(row["status"] == "ok" for row in result)
    for name, durations in samples.items():
        print(f"{name}: 3000 rows/batch, ms",
              [round(n,3) for n in durations], "median", round(median(durations),3))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true")
    args = parser.parse_args()
    report()
    if args.benchmark:
        benchmark()
