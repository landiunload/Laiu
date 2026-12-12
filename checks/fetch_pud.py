"""Fetch only the six files pinned by the PUD lock manifest."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
from urllib.request import urlopen

from check_pud_lock import canonicalize_newlines


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "Корпус" / "pud-r2.19.lock.json"
SAFE_COMPONENT = re.compile(r"[A-Za-z0-9_.-]+\Z")
HEX_40 = re.compile(r"[0-9a-f]{40}\Z")
HEX_64 = re.compile(r"[0-9a-f]{64}\Z")


def main() -> None:
    parser = argparse.ArgumentParser(description="Fetch the pinned PUD files into a local folder.")
    parser.add_argument("output_root", type=Path, help="directory for the temporary source files")
    args = parser.parse_args()
    output_root = args.output_root.expanduser().resolve()
    lock = json.loads(LOCK.read_text(encoding="utf-8"))

    for language in lock["languages"]:
        repository = language["repository"]
        filename = language["file"]
        commit = language["commit"]
        expected_hash = language["sha256"]
        if (not SAFE_COMPONENT.fullmatch(repository) or not SAFE_COMPONENT.fullmatch(filename)
                or not HEX_40.fullmatch(commit) or not HEX_64.fullmatch(expected_hash)):
            raise SystemExit(f"Invalid pinned PUD manifest entry: {language.get('code', '?')}")

        url = f"https://raw.githubusercontent.com/UniversalDependencies/{repository}/{commit}/{filename}"
        with urlopen(url, timeout=60) as response:
            raw = response.read()
        try:
            canonical = canonicalize_newlines(raw)
        except ValueError as error:
            raise SystemExit(f"{language['code']}: {error}") from error
        actual_hash = hashlib.sha256(canonical).hexdigest()
        if actual_hash != expected_hash:
            raise SystemExit(f"SHA-256 mismatch for {language['code']}: {actual_hash}")

        target = output_root / repository / filename
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        print(f"{language['code']}: fetched pinned file; SHA-256 verified")


if __name__ == "__main__":
    main()
