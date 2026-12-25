"""Experimental minimum audible boundaries for exact-letter lexical segmentation.

No grammar, pronunciation changes, acoustics, listener judgments or new words.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache

from preference_profiles import deck, MARKS, TOKEN, profile
from sense_frequency import inventory


def groups(phrase):
    profile(phrase)  # Reject unexpected symbols rather than dropping them.
    run = []
    for token in TOKEN.findall(phrase):
        if token in MARKS:
            if run:
                yield tuple(run)
                run.clear()
        else:
            run.append(token)
    if run:
        yield tuple(run)


def count_paths(text, lexicon):
    """0, 1 or at least 2 lexical segmentations of an exact letter string."""
    ways = [0] * (len(text) + 1)
    ways[0] = 1
    for end in range(1, len(text) + 1):
        ways[end] = min(2, sum(ways[start] for start in range(end)
                              if text[start:end] in lexicon))
    return ways[-1]


def split_witness(word, lexicon):
    """One exact internal split, not a claim that the split is grammatical."""
    if word not in lexicon or count_paths(word, lexicon) != 2:
        return None

    @lru_cache(maxsize=None)
    def suffix(start):
        if start == len(word):
            return ()
        for stop in range(start+1, len(word)+1):
            if word[start:stop] in lexicon and (rest := suffix(stop)) is not None:
                return (word[start:stop], *rest)
        return None

    for cut in range(1, len(word)):
        if word[:cut] in lexicon and (rest := suffix(cut)) is not None:
            return (word[:cut], *rest)
    raise AssertionError("ambiguous full word should have an internal split")


@dataclass(frozen=True)
class Plan:
    status: str
    marks: tuple[int, ...] = ()
    # Word-boundary positions, counted in words from the beginning of a group.


def minimum_marks(words, lexicon):
    """Minimum subset of intended internal boundaries with unique decoding.

    Forced boundaries divide the string into independent blocks. A shortest
    path on true word positions uses an edge iff that block has one decoding.
    A pause only forces a cut; unmarked cuts remain possible.
    """
    if any(w not in lexicon for w in words):
        return Plan("outside")
    n = len(words)
    if not n:
        return Plan("unique")
    block_count = lru_cache(maxsize=None)(lambda lo, hi: count_paths("".join(words[lo:hi]), lexicon))
    if block_count(0, n) == 1:
        return Plan("unique")
    if any(block_count(i, i + 1) != 1 for i in range(n)):
        return Plan("unresolved")
    best = [None] * (n + 1)
    best[0] = ()
    for hi in range(1, n + 1):
        choices = [best[lo] + ((lo,) if lo else ())
                   for lo in range(hi) if best[lo] is not None and block_count(lo, hi) == 1]
        if choices:
            best[hi] = min(choices, key=lambda cuts: (len(cuts), cuts))
    if best[-1] is None:  # Every singleton was unique, so all cuts must work.
        raise AssertionError("all intended word boundaries should suffice")
    return Plan("marked", best[-1])


def phrase_plan(phrase, lexicon):
    return [(words, minimum_marks(words, lexicon)) for words in groups(phrase)]


def assess(items=None):
    if items is None:
        items = list(deck())
    active = set(inventory())
    trial = {w for _, _, _, phrases in items for phrase in phrases
             for words in groups(phrase) for w in words}
    lexicons = {"atlas": active, "atlas_plus_stimuli": active | trial}
    summaries = {}
    detail = {}
    for name, lexicon in lexicons.items():
        stats = Counter()
        pairs = {}
        for study, key, title, phrases in items:
            variants = []
            for phrase in phrases:
                results = phrase_plan(phrase, lexicon)
                stats["presentations"] += 1
                status = Counter(p.status for _, p in results)
                stats.update(status)
                stats["groups"] += len(results)
                stats["words"] += sum(len(words) for words, _ in results)
                stats["joins"] += sum(max(0, len(words)-1) for words, _ in results)
                stats["minimum_marks"] += sum(len(p.marks) for _, p in results)
                if status["outside"]:
                    stats["outside_presentations"] += 1
                elif status["unresolved"]:
                    stats["unresolved_presentations"] += 1
                elif status["marked"]:
                    stats["marked_presentations"] += 1
                else:
                    stats["unique_presentations"] += 1
                variants.append((phrase, results))
            pairs[(study, key)] = (title, variants)
        summaries[name] = stats
        detail[name] = pairs
    return summaries, detail, trial - active


def describe(variant):
    phrase, plans = variant
    fields = []
    for words, plan in plans:
        text = " ".join(("· " if i in plan.marks else "") + w for i, w in enumerate(words))
        fields.append(f"{plan.status}: {text}")
    return " | ".join(fields)


def report():
    summaries, detail, extra = assess()
    print("Non-Atlas stimulus forms (not adopted):", ", ".join(sorted(extra)))
    for name, stats in summaries.items():
        print(name)
        for key, value in sorted(stats.items()):
            print(f"  {key}: {value}")
    lexicon = set(inventory()) | extra
    words = Counter(w for *_, phrases in deck() for phrase in phrases
                    for group in groups(phrase) for w in group)
    print("Internal split witnesses in augmented vocabulary:")
    for w, count in words.most_common():
        if witness := split_witness(w, lexicon):
            print(f"  {w}: {count} presentations; " + " ".join(witness))
    for key in (("general", "order"), ("time", "soon"), ("time", "recent"),
                ("general", "object"), ("love", "past"), ("quantifiers", "voice"),
                ("locations", "intime")):
        title, variants = detail["atlas_plus_stimuli"][key]
        print(f"{key[0]}/{key[1]} {title}")
        for variant in variants:
            print("  " + describe(variant))


if __name__ == "__main__":
    report()
