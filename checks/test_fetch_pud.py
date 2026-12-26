"""Exercise the pinned download path without contacting GitHub."""

from hashlib import sha256
from http.client import IncompleteRead
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import call, patch
from urllib.error import HTTPError, URLError

import fetch_pud


class Reply(BytesIO):
    def __init__(self, data, size=None):
        super().__init__(data)
        self.headers = {"Content-Length": str(len(data) if size is None else size)}


class FetchPud(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.raw = b"first\r\nsecond\r\n"
        self.entry = dict(code="en", repository="UD_English-PUD", file="test.conllu",
                          commit="b" * 40, sha256=sha256(self.raw.replace(b"\r\n", b"\n")).hexdigest())
        self.target = root / self.entry["repository"] / self.entry["file"]
        self.lock = root / "lock.json"
        self.write_lock(self.entry)
        self.enterContext(patch.object(fetch_pud, "LOCK", self.lock))
        self.enterContext(patch("sys.argv", ["fetch_pud.py", str(root)]))
        self.open = self.enterContext(patch.object(fetch_pud, "urlopen"))
        self.sleep = self.enterContext(patch("time.sleep"))
        self.enterContext(patch("builtins.print"))

    def write_lock(self, *entries):
        self.lock.write_text(json.dumps({"languages": entries}), encoding="utf-8")

    def test_backend_busy(self):
        error = HTTPError("https://example.invalid", 503, "Backend.max_conn reached", {}, BytesIO())
        success = Reply(self.raw)
        self.open.side_effect = [error, success]
        fetch_pud.main()
        url = f'https://raw.githubusercontent.com/UniversalDependencies/UD_English-PUD/{self.entry["commit"]}/test.conllu'
        self.assertEqual(self.open.call_args_list, [call(url, timeout=60)] * 2)
        self.sleep.assert_called_once_with(2)
        self.assertTrue(error.closed and success.closed)
        self.assertEqual(self.target.read_bytes(), self.raw)

    def test_limit_is_per_file(self):
        self.write_lock(self.entry, dict(self.entry, code="ru", file="other.conllu"))
        failures = [HTTPError("https://example.invalid", code, "", {}, BytesIO()) for code in (502, 504, 503)]
        self.open.side_effect = [Reply(self.raw), *failures]
        with self.assertRaises(HTTPError) as caught:
            fetch_pud.main()
        self.assertIs(caught.exception, failures[-1])
        self.assertTrue(all(error.closed for error in failures))
        self.assertEqual(self.open.call_count, 4)
        self.assertEqual(self.sleep.call_args_list, [call(2), call(5)])
        self.assertEqual(self.target.read_bytes(), self.raw)
        self.assertFalse(self.target.with_name("other.conllu").exists())

    def test_interrupted_read_starts_over(self):
        interrupted = Reply(b"first", size=len(self.raw))
        self.open.side_effect = [URLError(TimeoutError()), interrupted, Reply(self.raw)]
        fetch_pud.main()
        self.assertTrue(interrupted.closed)
        self.assertEqual(self.target.read_bytes(), self.raw)
        self.assertEqual(self.sleep.call_count, 2)

    def test_incomplete_chunked_transfer(self):
        self.open.side_effect = [IncompleteRead(b"first"), Reply(self.raw)]
        fetch_pud.main()
        self.sleep.assert_called_once_with(2)
        self.assertEqual(self.target.read_bytes(), self.raw)

    def test_no_retry_for_permanent_failures(self):
        for error in (HTTPError("https://example.invalid", 404, "", {}, BytesIO()), URLError("invalid URL")):
            with self.subTest(error=error):
                self.open.reset_mock()
                self.open.side_effect = error
                with self.assertRaises(type(error)):
                    fetch_pud.main()
                self.open.assert_called_once()
                self.sleep.assert_not_called()
                self.assertFalse(self.target.exists())

    def test_reject_bad_bytes_without_overwriting(self):
        self.target.parent.mkdir()
        self.target.write_bytes(b"existing")
        for raw, message in [(b"first\n", "SHA-256 mismatch"), (b"\r", "bare carriage return"),
                             (b"x" * (16 * 1024 * 1024 + 1), "too large")]:
            with self.subTest(message=message):
                self.open.reset_mock()
                self.open.return_value = Reply(raw)
                self.open.return_value.headers.clear()
                with self.assertRaisesRegex(SystemExit, message):
                    fetch_pud.main()
                self.open.assert_called_once()
                self.sleep.assert_not_called()
                self.assertEqual(self.target.read_bytes(), b"existing")

    def test_invalid_pin_is_not_fetched(self):
        self.write_lock(dict(self.entry, commit="main"))
        with self.assertRaisesRegex(SystemExit, "Invalid pinned PUD"):
            fetch_pud.main()
        self.open.assert_not_called()
