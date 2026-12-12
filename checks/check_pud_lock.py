"""Verify the pinned multilingual PUD files without changing the selection."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "Корпус" / "pud-r2.19.lock.json"


def fail(message: str) -> None:
    raise SystemExit(message)


def canonicalize_newlines(data: bytes) -> bytes:
    """Normalize checkout line endings before hashing a pinned UTF-8 source."""
    canonical = data.replace(b"\r\n", b"\n")
    if b"\r" in canonical:
        raise ValueError("unexpected bare carriage return in source file")
    return canonical


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Check PUD file hashes, sentence counts and cross-language IDs."
    )
    parser.add_argument(
        "source_root",
        type=Path,
        help="directory containing one UD_<Language>-PUD clone per language",
    )
    args = parser.parse_args()
    lock = json.loads(LOCK.read_text(encoding="utf-8"))
    expected_count = lock["sentences_per_language"]
    aligned_ids: list[str] | None = None

    for language in lock["languages"]:
        source = args.source_root / language["repository"] / language["file"]
        if not source.is_file():
            fail(f"Missing pinned source file: {source}")
        try:
            data = canonicalize_newlines(source.read_bytes())
        except ValueError as error:
            fail(f"{language['code']}: {error}")
        actual_hash = hashlib.sha256(data).hexdigest()
        if actual_hash != language["sha256"]:
            fail(f"SHA-256 mismatch for {language['code']}: {actual_hash}")

        text = data.decode("utf-8")
        ids = [
            line.removeprefix("# sent_id = ")
            for line in text.splitlines()
            if line.startswith("# sent_id = ")
        ]
        if len(ids) != expected_count:
            fail(f"{language['code']}: expected {expected_count} sentences, got {len(ids)}")
        if len(set(ids)) != expected_count:
            fail(f"{language['code']}: sentence IDs are not unique")
        if aligned_ids is None:
            aligned_ids = ids
        elif ids != aligned_ids:
            fail(f"{language['code']}: sentence IDs/order differ from English")

        print(f"{language['code']}: {len(ids)} aligned sentences; SHA-256 verified")

    print(f"PUD lock verified: {expected_count} fixed sentence IDs × {len(lock['languages'])} languages.")


if __name__ == "__main__":
    main()
