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


# A marker describes an annotation, not a language-independent meaning.
MARKERS = {
    "acl": "Определительная зависимая часть",
    "advcl": "Обстоятельственная зависимая часть",
    "complement": "Изъяснение или зависимый предикат",
    "coordination": "Сочинение",
    "negation": "Отрицание",
    "passive": "Пассив",
    "number": "Числительное",
    "possessive": "Притяжательная форма",
    "time_aspect": "Морфологическое время или вид",
    "proper_name": "Собственное имя",
}
INTERACTIONS = {
    "negation+complement": "Отрицание и зависимый предикат",
    "negation+passive": "Отрицание и пассив",
    "number+coordination": "Числительное и сочинение",
}


def token_markers(columns: list[str]) -> set[str]:
    upos, features, relation = columns[3], set(columns[5].split("|")), columns[7]
    base, _, subtype = relation.partition(":")
    matches = {
        "acl": base == "acl",
        "advcl": base == "advcl",
        "complement": base in {"ccomp", "xcomp", "csubj"},
        "coordination": base == "conj",
        "negation": "Polarity=Neg" in features or base == "neg",
        "passive": "Voice=Pass" in features or subtype == "pass",
        "number": upos == "NUM" or base == "nummod",
        "possessive": "Poss=Yes" in features or subtype == "poss",
        "time_aspect": any(f.startswith(("Tense=", "Aspect=")) for f in features),
        "proper_name": upos == "PROPN",
    }
    return {name for name, present in matches.items() if present}


def sentence_markers(markers: set[str]) -> frozenset[str]:
    # Separate translations cannot supply the two halves of one interaction.
    pairs = {key for key in INTERACTIONS if markers.issuperset(key.split("+"))}
    return frozenset(markers | pairs)


def marker_counts(rows_by_language: dict) -> dict:
    languages = list(rows_by_language)
    groups = zip(*rows_by_language.values(), strict=True)
    counts = {key: [0] * (len(languages) + 1) for key in MARKERS | INTERACTIONS}
    for translations in groups:
        if len({row["sent_id"] for row in translations}) != 1:
            raise ValueError("different sentence IDs at same position")
        for key, histogram in counts.items():
            support = sum(key in row["markers"] for row in translations)
            histogram[support] += 1
    return counts


def render_markers(report: dict) -> str:
    lines = [
        "| Признак разметки | Хотя бы 1 язык | Хотя бы 3 языка | Все 6 языков |",
        "| --- | ---: | ---: | ---: |",
    ]
    for key, label in (MARKERS | INTERACTIONS).items():
        histogram = report["annotation_support"][key]
        lines.append(
            f"| {label} | {sum(histogram[1:])} | {sum(histogram[3:])} | {histogram[6]} |"
        )
    return "\n".join(lines)


def fail(message: str) -> None:
    raise SystemExit(message)


def written_counts(surface: str) -> dict[str, int]:
    visible = [c for c in unicodedata.normalize("NFC", surface) if not c.isspace()]
    return {
        "orthographic_codepoints_nonspace": len(visible),
        "letters_numbers_marks": sum(unicodedata.category(c)[0] in "LNM" for c in visible),
    }


def parse_conllu(data: bytes, language_code: str) -> list[dict[str, int | str | frozenset[str]]]:
    """Read exact sentence surfaces and UD word rows from one CoNLL-U file."""
    try:
        text = canonicalize_newlines(data).decode("utf-8")
    except (ValueError, UnicodeDecodeError) as error:
        raise ValueError(f"{language_code}: invalid UTF-8 or line endings: {error}") from error

    sentences: list[dict[str, int | str | frozenset[str]]] = []
    seen_ids: set[str] = set()
    for block_number, block in enumerate(text.split("\n\n"), start=1):
        if not block.strip():
            continue

        sent_id: str | None = None
        surface: str | None = None
        markers: set[str] = set()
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
                    markers.update(token_markers(columns))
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

        sentences.append(
            {
                "sent_id": sent_id,
                "markers": sentence_markers(markers),
                "syntactic_words": syntactic_words,
                "ud_tokens_excluding_punctuation": tokens_excluding_punctuation,
                **written_counts(surface),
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


def load_rows(source_root: Path, lock: dict) -> dict:
    expected_count = lock["sentences_per_language"]
    if tuple(item["code"] for item in lock["languages"]) != LANGUAGE_ORDER:
        fail("Expected the six pinned languages in reference order")
    rows_by_language: dict[str, list[dict[str, int | str | frozenset[str]]]] = {}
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
    return rows_by_language


PILOT_POSITIONS = range(1, 1001, 50)


def verify_pilot(rows_by_language: dict, notes: str) -> None:
    """Bind the existing 1, 51, ..., 951 sample to the locked aligned sources."""
    _, heading, body = notes.partition("\n### Что сохранить при переводе\n")
    table = [line for line in body.split("\n\n> ", 1)[0].splitlines() if line.startswith("|")]
    if not heading or len(table) != 22 or any(len(rows_by_language[k]) != 1000 for k in LANGUAGE_ORDER):
        raise ValueError("Expected 20 pilot rows in the 1000-sentence benchmark")
    for pos, line in zip(PILOT_POSITIONS, table[2:], strict=True):
        alignment = [rows_by_language[k][pos - 1] for k in LANGUAGE_ORDER]
        sid = alignment[0]["sent_id"]
        counts = " · ".join(str(entry["ud_tokens_excluding_punctuation"]) for entry in alignment)
        cells = [s.strip() for s in line.split("|")]
        if (any(entry["sent_id"] != sid for entry in alignment)
                or len(cells) != 6 or cells[-1] or not cells[4]
                or cells[1:4] != [str(pos), f"`{sid}`", counts]):
            raise ValueError(f"Check pilot position {pos} ({sid}) and six UD counts")


def verify_draft(rows_by_language: dict, notes: str, position: int, sid: str) -> None:
    """Measure draft text separately. Never add its counts to the locked baseline."""
    if position not in PILOT_POSITIONS or any(len(rows_by_language.get(k, ())) < position
                                              for k in LANGUAGE_ORDER):
        raise ValueError(f"Invalid or missing pilot position {position}")
    parts = notes.split(f"\n### Позиция {position}\n")
    if len(parts) != 2:
        raise ValueError(f"Missing or duplicate draft {position}")
    section = parts[1].split("\n#", 1)[0].splitlines()
    heading = f"> [!example] `{sid}` · пробный перевод"
    texts = [line.removeprefix("> **`").removesuffix("`**") for line in section
             if line.startswith("> **`") and line.endswith("`**")]
    sources = [rows_by_language[k][position - 1] for k in LANGUAGE_ORDER]
    if (heading not in section or len(texts) != 1 or not texts[0].strip()
            or any(row["sent_id"] != sid for row in sources)):
        raise ValueError(f"Check draft and alignment for {sid}")
    rows = [written_counts(texts[0]), *sources]
    table = [line for line in section if line.startswith("|")]
    if len(table) != 4 or table[0] != "| Что считаем | Laiu | English | Русский | 中文 | Italiano | Français | 日本語 |":
        raise ValueError(f"Check comparison columns for {sid}")
    for label, key, line in [
        ("Буквы, числа и комбинируемые знаки", "letters_numbers_marks", table[2]),
        ("Все кодовые точки без пробелов", "orthographic_codepoints_nonspace", table[3]),
    ]:
        if line != "| " + " | ".join([label] + [str(row[key]) for row in rows]) + " |":
            raise ValueError(f"Check {key} for {sid}")


def analyze_rows(rows_by_language: dict, lock: dict) -> dict:
    expected_count = lock["sentences_per_language"]
    language_info = {
        language["code"]: {"name": language["name"], "source_sha256": language["sha256"]}
        for language in lock["languages"]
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
        "schema_version": 2,
        "annotation_support": marker_counts(rows_by_language),
        "review_index_sha256": review_digest(rows_by_language),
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


def analyze(source_root: Path, lock: dict) -> dict:
    return analyze_rows(load_rows(source_root, lock), lock)


def review_rows(rows_by_language: dict):
    """Emit every ID in source order without copying any original sentence."""
    for group in zip(*rows_by_language.values(), strict=True):
        if len({row["sent_id"] for row in group}) != 1:
            raise ValueError("different sentence IDs at same position")
        yield {
            "sent_id": group[0]["sent_id"],
            "markers": {
                code: sorted(row["markers"])
                for code, row in zip(rows_by_language, group, strict=True)
            },
        }


def review_lines(rows_by_language: dict):
    for record in review_rows(rows_by_language):
        yield json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n"


def review_digest(rows_by_language: dict) -> str:
    return hashlib.sha256("".join(review_lines(rows_by_language)).encode("utf-8")).hexdigest()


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
    outputs.add_argument(
        "--review-index", action="store_true",
        help="print one JSON record per aligned ID with markers per language, without source text",
    )
    args = parser.parse_args()
    lock = json.loads(LOCK.read_text(encoding="utf-8"))
    rows = load_rows(args.source_root, lock)
    if args.review_index:
        for line in review_lines(rows):
            print(line, end="")
        return
    report = analyze_rows(rows, lock)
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
        try:
            notes = (ROOT / "Корпус" / "Бенчмарк PUD.md").read_text(encoding="utf-8")
            verify_pilot(rows, notes)
            verify_draft(rows, notes, 101, "n01041018")
        except ValueError as error:
            fail(str(error))
        print("PUD pilot matches 20 locked positions and 120 token counts.")
        print(f"PUD baseline matches snapshot: {args.check_snapshot}")
    else:
        print(render_markdown(report))
        print()
        print(render_markers(report))
        print("\nAggregate metrics only; no source sentences or pronunciation claims are included.")

    print(
        f"Verified {report['sentence_count_per_language']} aligned sentence pairs "
        f"across {len(report['languages'])} languages."
    )


if __name__ == "__main__":
    main()
