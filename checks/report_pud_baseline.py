"""Compute reproducible orthographic baselines for the locked PUD corpus.

The report stores aggregate counts only. It does not copy sentence text into
the repository and does not estimate pronunciation or semantic equivalence.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import json
import math
from pathlib import Path
import statistics
import unicodedata

from check_pud_lock import canonicalize_newlines


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "Корпус" / "pud-r2.19.lock.json"
DEFAULT_SNAPSHOT = ROOT / "Корпус" / "pud-baseline.json"
LANGUAGE_ORDER = ("en", "ru", "zh", "it", "fr", "ja")
METRICS = (
    "ud_tokens_excluding_punctuation",
    "orthographic_codepoints_nonspace",
    "letters_numbers_marks",
)


def fail(message: str) -> None:
    raise SystemExit(message)


def parse_conllu(data: bytes, language_code: str) -> list[dict[str, int | str]]:
    """Read exact sentence surfaces and UD word rows from one CoNLL-U file."""
    try:
        text = canonicalize_newlines(data).decode("utf-8")
    except (ValueError, UnicodeDecodeError) as error:
        raise ValueError(f"{language_code}: invalid UTF-8 or line endings: {error}") from error

    sentences: list[dict[str, int | str]] = []
    seen_ids: set[str] = set()
    for block_number, block in enumerate(text.split("\n\n"), start=1):
        if not block.strip():
            continue

        sent_id: str | None = None
        surface: str | None = None
        syntactic_words = 0
        tokens_excluding_punctuation = 0
        for line in block.splitlines():
            if line.startswith("# sent_id = "):
                if sent_id is not None:
                    raise ValueError(f"{language_code}: duplicate sent_id in block {block_number}")
                sent_id = line.removeprefix("# sent_id = ")
            elif line.startswith("# text = "):
                if surface is not None:
                    raise ValueError(f"{language_code}: duplicate # text in block {block_number}")
                surface = line.removeprefix("# text = ")
            elif line and not line.startswith("#"):
                columns = line.split("\t")
                if len(columns) != 10:
                    raise ValueError(
                        f"{language_code}: expected 10 CoNLL-U columns in block {block_number}"
                    )
                token_id, upos = columns[0], columns[3]
                # Multiword-token ranges and empty nodes are not syntactic words.
                if token_id.isdecimal():
                    syntactic_words += 1
                    if upos != "PUNCT":
                        tokens_excluding_punctuation += 1

        if not sent_id:
            raise ValueError(f"{language_code}: missing sent_id in block {block_number}")
        if sent_id in seen_ids:
            raise ValueError(f"{language_code}: duplicate sent_id {sent_id}")
        seen_ids.add(sent_id)
        if surface is None:
            raise ValueError(f"{language_code}: missing # text for {sent_id}")

        normalized = unicodedata.normalize("NFC", surface)
        visible = [character for character in normalized if not character.isspace()]
        letters_numbers_marks = sum(
            unicodedata.category(character)[0] in "LNM" for character in visible
        )
        sentences.append(
            {
                "sent_id": sent_id,
                "syntactic_words": syntactic_words,
                "ud_tokens_excluding_punctuation": tokens_excluding_punctuation,
                "orthographic_codepoints_nonspace": len(visible),
                "letters_numbers_marks": letters_numbers_marks,
            }
        )

    return sentences


def percentile(values: list[float], quantile: float) -> float:
    """Linear interpolation at a fixed quantile, matching the common type-7 rule."""
    if not values:
        raise ValueError("cannot compute a percentile of no values")
    ordered = sorted(values)
    position = (len(ordered) - 1) * quantile
    lower = math.floor(position)
    upper = math.ceil(position)
    weight = position - lower
    return ordered[lower] * (1 - weight) + ordered[upper] * weight


def rounded(value: float) -> float:
    return round(value, 4)


def display_number(value: float) -> str:
    return f"{value:.2f}".rstrip("0").rstrip(".").replace(".", ",")


def display_percent(value: float) -> str:
    percent = (Decimal(str(value)) * 100).quantize(Decimal("0.1"), rounding=ROUND_HALF_UP)
    return f"{percent:.1f}".replace(".", ",") + "%"


def metric_summary(values: list[int], reference: list[int]) -> dict[str, float]:
    if len(values) != len(reference) or not values:
        raise ValueError("unaligned or empty measurement vectors")
    ratios = [value / base for value, base in zip(values, reference, strict=True) if base]
    if len(ratios) != len(values):
        raise ValueError("reference contains a zero-length sentence")
    return {
        "mean": rounded(statistics.fmean(values)),
        "median": rounded(statistics.median(values)),
        "p10": rounded(percentile([float(value) for value in values], 0.1)),
        "p90": rounded(percentile([float(value) for value in values], 0.9)),
        "median_paired_ratio_to_english": rounded(statistics.median(ratios)),
        "mean_paired_ratio_to_english": rounded(statistics.fmean(ratios)),
    }


def analyze(source_root: Path, lock: dict) -> dict:
    expected_count = lock["sentences_per_language"]
    rows_by_language: dict[str, list[dict[str, int | str]]] = {}
    language_info: dict[str, dict] = {}
    reference_ids: list[str] | None = None

    for language in lock["languages"]:
        code = language["code"]
        source = source_root / language["repository"] / language["file"]
        if not source.is_file():
            fail(f"Missing pinned source file: {source}")
        raw = source.read_bytes()
        try:
            canonical = canonicalize_newlines(raw)
        except ValueError as error:
            fail(f"{code}: {error}")
        digest = hashlib.sha256(canonical).hexdigest()
        if digest != language["sha256"]:
            fail(f"SHA-256 mismatch for {code}: {digest}")
        try:
            rows = parse_conllu(raw, code)
        except ValueError as error:
            fail(str(error))

        ids = [str(row["sent_id"]) for row in rows]
        if len(rows) != expected_count:
            fail(f"{code}: expected {expected_count} sentences, got {len(rows)}")
        if len(set(ids)) != expected_count:
            fail(f"{code}: sentence IDs are not unique")
        if reference_ids is None:
            reference_ids = ids
        elif ids != reference_ids:
            fail(f"{code}: sentence IDs/order differ from {lock['languages'][0]['code']}")

        rows_by_language[code] = rows
        language_info[code] = {
            "name": language["name"],
            "source_sha256": digest,
        }

    english_code = next(item["code"] for item in lock["languages"] if item["code"] == "en")
    english_rows = rows_by_language[english_code]
    for language in lock["languages"]:
        code = language["code"]
        current = rows_by_language[code]
        language_info[code]["sentences"] = len(current)
        language_info[code]["mean_syntactic_words_including_punctuation"] = rounded(
            statistics.fmean(int(row["syntactic_words"]) for row in current)
        )
        language_info[code]["metrics"] = {}
        for metric in METRICS:
            values = [int(row[metric]) for row in current]
            reference = [int(row[metric]) for row in english_rows]
            language_info[code]["metrics"][metric] = metric_summary(values, reference)

    return {
        "schema_version": 1,
        "corpus": lock["corpus"],
        "ud_release": lock["ud_release"],
        "sentence_count_per_language": expected_count,
        "alignment_key": lock["alignment_key"],
        "surface_normalization": "Unicode NFC; whitespace excluded from character counts",
        "metrics": {
            "ud_tokens_excluding_punctuation": (
                "Integer-ID CoNLL-U rows with UPOS other than PUNCT (including SYM); "
                "tokenization is treebank-specific and this is not a language-neutral word count."
            ),
            "orthographic_codepoints_nonspace": (
                "Unicode code points in # text after NFC, excluding whitespace and "
                "including punctuation; not grapheme clusters, phonemes, or syllables."
            ),
            "letters_numbers_marks": (
                "NFC Unicode code points categorized as letters, numbers, or combining "
                "marks; excludes whitespace and punctuation."
            ),
            "paired_ratio": (
                "Per-sentence target/English ratio for identical sent_id values, then "
                "summarized across 1000 pairs."
            ),
            "percentiles": "p10/p90 use linear interpolation at (n - 1) * q.",
        },
        "languages": language_info,
    }


def render_markdown(report: dict) -> str:
    language_labels = {
        "en": "Английский",
        "ru": "Русский",
        "zh": "Китайский",
        "it": "Итальянский",
        "fr": "Французский",
        "ja": "Японский",
    }
    lines = [
        "| Язык | Токены UD без пунктуации, среднее / медиана | "
        "Видимые кодовые точки Unicode, среднее / медиана | "
        "Медиана парного отношения кодовых точек к английскому |",
        "| --- | ---: | ---: | ---: |",
    ]
    for code in LANGUAGE_ORDER:
        language = report["languages"][code]
        token = language["metrics"]["ud_tokens_excluding_punctuation"]
        chars = language["metrics"]["orthographic_codepoints_nonspace"]
        lines.append(
            f"| {language_labels[code]} | {display_number(token['mean'])} / "
            f"{display_number(token['median'])} | {display_number(chars['mean'])} / "
            f"{display_number(chars['median'])} "
            f"| {display_percent(chars['median_paired_ratio_to_english'])} |"
        )
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_root", type=Path, help="directory containing the pinned PUD files")
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument(
        "--write-snapshot",
        nargs="?",
        const=DEFAULT_SNAPSHOT,
        type=Path,
        help="write aggregate metrics JSON (default: Корпус/pud-baseline.json)",
    )
    outputs.add_argument(
        "--check-snapshot",
        type=Path,
        help="fail unless the existing aggregate JSON matches the computed metrics",
    )
    args = parser.parse_args()
    lock = json.loads(LOCK.read_text(encoding="utf-8"))
    report = analyze(args.source_root, lock)
    rendered = json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n"

    if args.write_snapshot:
        args.write_snapshot.parent.mkdir(parents=True, exist_ok=True)
        args.write_snapshot.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"Aggregate PUD snapshot written: {args.write_snapshot}")
    elif args.check_snapshot:
        try:
            existing = json.loads(args.check_snapshot.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as error:
            fail(f"Cannot read PUD snapshot {args.check_snapshot}: {error}")
        if existing != report:
            fail(f"PUD baseline differs from committed snapshot: {args.check_snapshot}")
        print(f"PUD baseline matches snapshot: {args.check_snapshot}")
    else:
        print(render_markdown(report))
        print("\nAggregate metrics only; no source sentences or pronunciation claims are included.")

    print(
        f"Verified {report['sentence_count_per_language']} aligned sentence pairs "
        f"across {len(report['languages'])} languages."
    )


if __name__ == "__main__":
    main()
