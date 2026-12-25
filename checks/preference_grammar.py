"""Exact-letter alternatives through the actual optional browser grammar.

Preserve punctuation and length. Outside/check are fragment statuses, not
judgments of grammaticality in the entire language or listener understanding.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess

from preference_profiles import deck, TOKEN, MARKS, profile
from sense_frequency import inventory

ROOT = Path(__file__).resolve().parents[1]


def blocks(phrase):
    profile(phrase)
    run = []
    for token in TOKEN.findall(phrase):
        if token in MARKS:
            if run:
                yield "".join(run)
                run.clear()
            yield token
        else:
            run.append(token)
    if run:
        yield "".join(run)


def paths(text, lexicon, limit):
    """Enumerate all paths or raise; no unnoticed sampling."""
    endings = [()] * (len(text) + 1)
    counts = [0] * (len(text) + 1)
    counts[-1] = 1
    for start in range(len(text)-1, -1, -1):
        endings[start] = tuple(end for end in range(start+1, len(text)+1)
                               if text[start:end] in lexicon and counts[end])
        counts[start] = sum(counts[end] for end in endings[start])
    if counts[0] > limit:
        raise ValueError(f"{counts[0]} lexical paths exceed {limit}")

    @lru_cache(maxsize=None)
    def visit(start):
        if start == len(text):
            return ((),)
        return tuple((text[start:end], *tail) for end in endings[start]
                     for tail in visit(end))
    return visit(0)


def render(tokens):
    # Put punctuation back at its original letter position.
    out = ""
    for tok in tokens:
        if tok in MARKS and tok != "·":
            out += tok
        else:
            out += " " * bool(out) + tok
    return out


def alternatives(phrase, lexicon, limit=4096):
    choices = []
    total = 1
    for block in blocks(phrase):
        segments = ((block,),) if block in MARKS else paths(block, lexicon, limit)
        choices.append(segments)
        total *= len(segments)
        if total > limit:
            raise ValueError(f"more than {limit} phrase paths")
    return [render(tok for part in seq for tok in part) for seq in product(*choices)]


def inspect(phrases):
    run = subprocess.run(["node", "checks/preference_grammar.mjs"], cwd=ROOT,
                         input=json.dumps(phrases, ensure_ascii=False), encoding="utf-8",
                         capture_output=True, check=True, timeout=60)
    results = json.loads(run.stdout)
    if len(results) != len(phrases):
        raise AssertionError("Grammar returned a different number of rows")
    return results


def presentation_rows():
    for study, key, title, variants in deck():
        for number, phrase in enumerate(variants, 1):
            yield study, key, number, phrase


def dialogue_rows():
    from dialogue_release import build
    for i, pair in enumerate(build(), 1):
        for number, phrase in enumerate((pair.a, pair.b), 1):
            yield "dialogue-release", str(i), number, phrase


def assess(presentations=None):
    if presentations is None:
        presentations = presentation_rows()
    lexicon = set(inventory())
    rows = []
    for study, key, number, phrase in presentations:
        try:
            profile(phrase)
        except ValueError:
            rows.append((study, key, number, phrase, False, [], phrase, False))
            continue
        original = render(TOKEN.findall(phrase))
        known = all(w in lexicon or w in MARKS for w in TOKEN.findall(phrase))
        # Exclude originals outside the finite Atlas; no inference about
        # their grammar even if the concatenation admits Atlas parses.
        candidates = alternatives(phrase, lexicon) if known else []
        if known and original not in candidates:
            raise AssertionError("Original path lost")
        rows.append((study, key, number, original, known, candidates, phrase, True))
    texts = list(dict.fromkeys(t for _, _, _, original, _, candidates, phrase, _ in rows
                              for t in (phrase, original, *candidates)))
    results = dict(zip(texts, inspect(texts)))
    stats = Counter()
    details = []
    for study, key, number, original, known, candidates, phrase, alphabet in rows:
        status = results[phrase]["status"]
        if alphabet and results[original] != results[phrase]:
            raise AssertionError("Original normalization changed parser result")
        stats["presentations"] += 1
        stats["original_" + status] += 1
        if not alphabet:
            stats["outside_alphabet"] += 1
            continue
        if not known:
            stats["non_atlas"] += 1
            continue
        stats["atlas_presentations"] += 1
        stats["paths"] += len(candidates)
        accepted = [t for t in candidates if results[t]["status"] == "ok"]
        stats.update("path_" + results[t]["status"] for t in candidates)
        if status != "ok":
            stats["original_not_covered"] += 1
        else:
            stats["covered"] += 1
            if len(candidates) > 1:
                stats["covered_lexically_multiple"] += 1
            stats["covered_alternative_paths"] += len(candidates) - 1
            stats.update("covered_alternative_" + results[t]["status"]
                         for t in candidates if t != original)
            same = [t for t in accepted if results[t]["signature"] == results[original]["signature"]]
            stats["covered_same_signature_alts"] += len(same) - 1
            stats["covered_different_signature_alts"] += len(accepted) - len(same)
            if len(accepted) == 1:
                stats["covered_only_original_accepted"] += 1
            else:
                stats["covered_multiple_accepted"] += 1
        details.append((study, key, number, original, status, len(candidates),
                        Counter(results[t]["status"] for t in candidates), accepted))
    return stats, details


def report():
    stats, details = assess()
    dialogue_stats, dialogue_details = assess(dialogue_rows())
    for label, totals in (("listening", stats), ("dialogue-release", dialogue_stats)):
        print(label)
        for key, value in sorted(totals.items()):
            print(f"  {key}: {value}")
    for study, key, number, original, status, count, outcomes, accepted in details + dialogue_details:
        if (study == "dialogue-release" and any(t != original for t in accepted)) or (study != "dialogue-release" and status == "ok") or (study, key) in {("general","order"),("time","soon"),
                                             ("time","recent"),("general","object")}:
            print(f"{study}/{key}/{number}: {original}: {status}; {count} paths; {dict(outcomes)}")
            for t in accepted:
                if t != original:
                    print("  accepted alternative:", t)


if __name__ == "__main__":
    report()
