"""Paired length of the current reader deck and the optional decimal display."""
import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
import re
from statistics import median

import precision
import pud_laiu as pud
import reading_cost
from reading_cost import size


@cache
def places():
    """Single nonzero places and standalone zero, from the checked Atlas."""
    data = {word: int(match[1]) for word, entry in pud.inventory().items()
            if (match := re.fullmatch(r"число ([0-9]+)", entry["d"]))}
    expected = {d * 10**i for d in range(1, 10) for i in range(7)} | {0}
    if len(data) != len(expected) or set(data.values()) != expected:
        raise ValueError("Expected one Laiu word for each place and for zero")
    return data


@cache
def _words():
    return {n: word for word, n in places().items()}


def _block(tokens, encode):
    if not tokens:
        raise ValueError("Empty number block")
    if len(tokens) == 1 and tokens[0].isdigit():
        digits = tokens[0]
        if encode or not re.fullmatch(r"0|[1-9][0-9]{0,6}", digits):
            raise ValueError("Expected words or a canonical decimal block")
        words = _words()
        parts = [words[int(d) * 10**i] for i, d in enumerate(reversed(digits)) if d != "0"]
        return " ".join(reversed(parts)) if parts else words[0]

    if len(tokens) > 7 or any(t not in places() for t in tokens):
        raise ValueError("Expected one number format per block")
    values = [places()[t] for t in tokens]
    if any(not b or len(str(a)) <= len(str(b)) for a, b in zip(values, values[1:])):
        raise ValueError("Expected strictly descending places with no embedded zero")
    digits = str(sum(values))
    if encode and len(digits) < sum(map(len, tokens)):
        return digits
    return " ".join(tokens)


_TOKEN = re.compile(pud.TOKEN.pattern + r"|[0-9]+")


def _convert(text, encode):
    # Tokenise names first. The digits and spaces inside ‹…› are opaque.
    tokens = _TOKEN.findall(text)
    if not text.strip() or "".join(tokens) != text or "  " in text:
        raise ValueError("Invalid Laiu text")
    for left, right in zip(tokens, tokens[1:]):
        if (left.isalnum() or left.endswith("›")) and (right.isalnum() or right.startswith("‹")):
            raise ValueError("Missing space between tokens")

    def numeric(t):
        return t in places() or t == "па" or t.isdigit()

    out = []
    i = 0
    while i < len(tokens):
        if not numeric(tokens[i]):
            out.append(tokens[i])
            i += 1
            continue
        start = i
        while i + 2 < len(tokens) and tokens[i+1] == " " and numeric(tokens[i+2]):
            i += 2
        # A block boundary remains visible even when the next block is zero.
        blocks = [[]]
        for token in tokens[start:i+1:2]:
            if token == "па":
                blocks.append([])
            else:
                blocks[-1].append(token)
        if len(blocks) > 1 and blocks[0] in (["0"], [_words()[0]]):
            raise ValueError("Zero leading block")
        out.append(" па ".join(_block(block, encode) for block in blocks))
        i += 1
    result = "".join(out)
    if re.search(r"[0-9][.,][0-9]", result if encode else text):
        raise ValueError("Ambiguous numeric punctuation")
    return result


def compact(text: str) -> str:
    """Encode written-out numbers, only where the block becomes shorter."""
    return _convert(text, True)


def expand(text: str) -> str:
    """Recover the exact place words. Never infer a missing па or repair a typo."""
    return _convert(text, False)


def narrow(cards):
    """Shape only Laiu words. Narrow does not render external names in the reader."""
    import uharfbuzz as hb
    from check_fonts import shape
    import lettering

    words = Counter(word for card in cards for word in card.words)
    letters = sum(len(w) * n for w, n in words.items())
    reduction = Counter()
    for word, n in words.items():
        for run in re.finditer(r"(.)\1+", word):
            reduction[run[1] in pud.VOWELS] += (len(run[0]) - 1) * n
    glyphs = {}
    for face in lettering.FACES:
        font = hb.Font(hb.Face(lettering.content(face)))
        count = 0
        for word, n in words.items():
            ids = shape(font, word)
            if 0 in ids or len(ids) != len(re.sub(r"(.)\1+", r"\1", word)):
                raise ValueError(f"{face} has unexpected glyphs for {word}")
            count += len(ids) * n
        glyphs[face] = count
    return {"letters": letters, "vowel_reduction": reduction[True],
            "other_reduction": reduction[False], "glyphs": glyphs}


def compare(values, references):
    """Compare with the shortest reference at each position, including ties."""
    if not values or not references:
        raise ValueError("Empty sample")
    best = [min(group) for group in zip(*references, strict=True)]
    if min(best) <= 0 or min(values) <= 0:
        raise ValueError("Empty sentence")
    pairs = list(zip(values, best, strict=True))
    shorter, equal = sum(v < r for v, r in pairs), sum(v == r for v, r in pairs)
    return {"reference": sum(best), "shorter": shorter, "equal": equal,
            "longer": len(values) - shorter - equal, "share": shorter / len(values),
            "median_ratio": round(median(v / r for v, r in pairs), 4)}


GROUPS = {**{k: (k,) for k in pud.LANGUAGE_ORDER},
          "latin": ("en", "it", "fr"), "latin_cyrillic": ("en", "ru", "it", "fr"),
          "all": pud.LANGUAGE_ORDER}


def sample(cards, aligned, costs):
    original = [c.form for c in cards]
    printed = [compact(t) for t in original]
    if [expand(t) for t in printed] != original:
        raise ValueError("Reader text does not round-trip")
    changed = [i for i, t in enumerate(original) if t != printed[i]]
    result = {
        "messages": len(cards), "changed": len(changed),
        "printed_blocks": sum(t.isdigit() for text in printed for t in _TOKEN.findall(text)),
        "name_codepoints": sum(size(n) for t in original for n in re.findall(pud.NAME, t)),
        "narrow_words_only": narrow(cards),
    }
    if costs["body"] != sum(map(size, original)):
        raise ValueError("Different text in reading_cost")
    result["extra_context"] = {
        lang: {"phrase": costs[lang]["phrase_cost"],
               **{k: costs[lang]["body_plus_" + k + "_sheet"] - costs["body"] for k in ("shared", "each")}}
        for lang in ("ru", "en")
    }
    for metric in ("orthographic_codepoints_nonspace", "letters_numbers_marks"):
        parallel = {k: [aligned[k][c.position-1][metric] for c in cards] for k in pud.LANGUAGE_ORDER}
        result[metric] = {}
        for mode, texts in (("words", original), ("decimal", printed)):
            counts = [pud.written_counts(t)[metric] for t in texts]
            row = {"body": sum(counts)}
            for key, languages in GROUPS.items():
                row[key] = compare(counts, [parallel[k] for k in languages])
            result[metric][mode] = row
            if metric == "orthographic_codepoints_nonspace":
                row["changed_only"] = compare([counts[i] for i in changed],
                                              [[parallel["en"][i] for i in changed]])
                row["changed_only"]["body"] = sum(counts[i] for i in changed)
    return result


def assess(source):
    aligned = pud.load_rows(source, json.loads(pud.LOCK.read_text(encoding="utf-8")))
    reviews = pud.latest_reviews(pud.build(aligned=aligned))
    cards, _ = precision.prepare(reviews=reviews)
    costs = reading_cost.assess(reader=True)
    pilot = [c for c in cards if c.position in pud.PILOT_POSITIONS]
    return {key: sample(group, aligned, costs[key]) for key, group in (("all", cards), ("pilot", pilot))}


def table_rows(report):
    """Keep the published paired totals reproducible without storing any source text."""
    for group in ("all", "pilot"):
        sample_data = report[group]
        data = sample_data["orthographic_codepoints_nonspace"]
        for key, langs in GROUPS.items():
            fields = [str(sample_data["messages"]), "+".join(langs).upper(),
                      f'{data["words"][key]["reference"]:,}'.replace(",", " ")]
            for mode in ("words", "decimal"):
                row = data[mode][key]
                fields.append(" / ".join(str(row[k]) for k in ("shorter", "equal", "longer")))
            yield "| " + " | ".join(fields) + " |"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Local copy of the six locked PUD datasets")
    parser.add_argument("--check", action="store_true", help="Verify the paired tables in the note")
    args = parser.parse_args()
    report = assess(args.source)
    if args.check:
        note = (pud.CORPUS / "Сравнение длины.md").read_text(encoding="utf-8")
        observed = [line for line in note.splitlines() if line.startswith(("| 1000 |", "| 20 |"))]
        if observed != list(table_rows(report)):
            raise SystemExit("Сравнение длины.md · paired counts differ")
        print("PUD · 1000 exact restorations, paired tables verified")
    else:
        print(json.dumps(report, ensure_ascii=False, indent=2))
