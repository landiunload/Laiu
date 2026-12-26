"""Fetch only the six files pinned by the PUD lock manifest."""

from __future__ import annotations

import argparse
import hashlib
from http.client import IncompleteRead
import json
from pathlib import Path
import re
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.request import urlopen

from check_pud_lock import canonicalize_newlines


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "Корпус" / "pud-r2.19.lock.json"
SAFE_COMPONENT = re.compile(r"[A-Za-z0-9_.-]+\Z")
HEX_40 = re.compile(r"[0-9a-f]{40}\Z")
HEX_64 = re.compile(r"[0-9a-f]{64}\Z")
# The largest pinned file is just under 7 MiB before newline conversion.
MAX_BYTES = 16 * 1024 * 1024
RETRY_DELAYS = (2, 5)
TRANSIENT = (TimeoutError, ConnectionResetError, IncompleteRead)


def download(url: str) -> bytes:
    for attempt in range(len(RETRY_DELAYS) + 1):
        try:
            with urlopen(url, timeout=60) as response:
                size = response.headers.get("Content-Length")
                raw = response.read(MAX_BYTES + 1)
                if len(raw) > MAX_BYTES:
                    raise SystemExit(f"PUD file too large: {url}")
                # With a bounded read, HTTPResponse can return a short body without raising.
                if size is not None and len(raw) < int(size):
                    raise IncompleteRead(raw, int(size) - len(raw))
                return raw
        except HTTPError as error:
            error.close()
            if error.code not in (502, 503, 504) or attempt == len(RETRY_DELAYS):
                raise
        except (URLError, *TRANSIENT) as error:
            reason = error.reason if isinstance(error, URLError) else error
            if not isinstance(reason, TRANSIENT) or attempt == len(RETRY_DELAYS):
                raise
        delay = RETRY_DELAYS[attempt]
        print(f"Temporary PUD download failure, retrying in {delay}s: {url}", file=sys.stderr)
        time.sleep(delay)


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
        raw = download(url)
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
