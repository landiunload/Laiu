"""Report written length and explicit out-of-course hints for the blind reader."""
import argparse
from collections import Counter
import json
from pathlib import Path

import interface
import precision
import pud_handout
import pud_laiu as pud
import standard


def size(text):
    return pud.written_counts(text)["orthographic_codepoints_nonspace"]


def measure(cards, scope, hints):
    """Count a printed form + em dash + gloss once per agreed context."""
    if not cards or len({c.position for c in cards}) != len(cards):
        raise ValueError("An assessment must use distinct messages")
    needed = [{w for w in c.words if scope[w] != "standard"} for c in cards]
    counts = Counter(word for line in needed for word in line)
    if not counts.keys() <= hints.keys() or not all(hints[w] for w in counts):
        raise ValueError("Unknown reading without a hint")
    one = {w: size(w + " — " + hints[w]) for w in counts}
    body = sum(size(c.form) for c in cards)
    return {
        "messages": len(cards), "without_extra_hints": needed.count(set()),
        "body": body, "distinct_forms_outside_course": sum(scope[w] == "local" for w in counts),
        "different_hints_for_known_forms": sum(scope[w] == "context" for w in counts),
        "body_plus_shared_sheet": body + sum(one.values()),
        "body_plus_each_sheet": body + sum(cost * counts[w] for w, cost in one.items()),
    }


def assess(source=None, *, reader=False):
    aligned = pud.load_rows(source, json.loads(pud.LOCK.read_text(encoding="utf-8"))) if source else None
    reviewed = pud.latest_reviews(pud.build(aligned=aligned))
    rows = {c.position: c for c, *_ in reviewed}
    if set(rows) != set(range(1, 1001)) or len(rows) != len(reviewed):
        raise ValueError("Expected 1,000 different positions")
    local = {}
    if reader:
        current, local = precision.prepare(reviews=reviewed)
        rows = {c.position: c for c in current}
    glossary = pud_handout.meanings(rows.values())
    translated = interface.hints(glossary)
    scope = standard.reading_scope(glossary, extended=reader)
    report = {}
    for group, cards in (
        ("pilot", [rows[p] for p in pud.PILOT_POSITIONS]),
        ("all", list(rows.values())),
        ("risk", [rows[c.position] for c, _, label, _ in reviewed if label == "риск"]),
    ):
        ru = measure(cards, scope, glossary)
        en = measure(cards, scope, {w: translated[hint] for w, hint in glossary.items()})
        result = {k: v for k, v in ru.items() if not k.startswith("body_plus")}
        for lang, counts in [("ru", ru), ("en", en)]:
            result[lang] = {k: v for k, v in counts.items() if k.startswith("body_plus")}
        if reader:
            excerpts = [local[c.digest[:16]] for c in cards if c.digest[:16] in local]
            result["phrase_hints"] = len(excerpts)
            result["beats_excluding_names"] = sum(c.beats for c in cards)
            result["words_excluding_names"] = sum(len(c.words) for c in cards)
            for lang in ("ru", "en"):
                # The note is scoped to this utterance. Pay once per use even
                # with a shared word list. Include both the anchor and gloss.
                cost = sum(size(h["anchor"] + " — " + h[lang]) for h in excerpts)
                result[lang]["phrase_cost"] = cost
                for field in ("shared", "each"):
                    result[lang][field + "_with_phrases"] = result[lang]["body_plus_" + field + "_sheet"] + cost
        if aligned:
            result["parallel_texts"] = {
                lang: sum(aligned[lang][c.position-1]["orthographic_codepoints_nonspace"] for c in cards)
                for lang in pud.LANGUAGE_ORDER
            }
        report[group] = result
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", nargs="?", type=Path, help="Local copy of the six PUD datasets")
    cli.add_argument("--reader", action="store_true", help="Include current cards and phrase-specific context")
    args = cli.parse_args()
    print(json.dumps(assess(args.source, reader=args.reader), ensure_ascii=False, indent=2))
