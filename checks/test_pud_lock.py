import json
from pathlib import Path
import re
from unittest import TestCase

from check_pud_lock import canonicalize_newlines


ROOT = Path(__file__).resolve().parents[1]


class PUDLockTests(TestCase):
    def test_hash_input_is_independent_of_checkout_line_endings(self):
        canonical = b"# sent_id = n01001\n1\tword\t_\n"
        windows = canonical.replace(b"\n", b"\r\n")
        self.assertEqual(canonicalize_newlines(canonical), canonical)
        self.assertEqual(canonicalize_newlines(windows), canonical)

    def test_bare_carriage_returns_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "bare carriage return"):
            canonicalize_newlines(b"# sent_id = n01001\r1\tword\t_\r")

    def test_documented_source_hashes_match_the_lock(self):
        lock = json.loads((ROOT / "Корпус" / "pud-r2.19.lock.json").read_text(encoding="utf-8"))
        documented = (ROOT / "Корпус" / "Бенчмарк PUD.md").read_text(encoding="utf-8")
        hashes = dict(re.findall(r"`([^`]+\.conllu)`\s*\|\s*`([0-9a-f]{64})`", documented))
        expected = {entry["file"]: entry["sha256"] for entry in lock["languages"]}
        self.assertEqual(hashes, expected)
