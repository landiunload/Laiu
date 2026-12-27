import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import book


def fixture():
    """Invented one-line parts with unmistakable ordering, no real book needed."""
    data = {
        "english": ["Heading", "one"], "russian": ["Заголовок", "один"],
        "variants": [["unused", "unused"], ["Title", "а пи и"], ["Title", "а пи"]],
        "other": "ignored",
    }
    for i, key in enumerate(("street", "home", "news"), 2):
        data[key] = {"versions": [["и ки ло"], ["и ки"]], "ru": ["текст"], "en": [str(i)]}
    return data


class Reader(unittest.TestCase):
    def export(self, value):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "sample.html"
            if isinstance(value, bytes):
                path.write_bytes(value)
            else:
                text = '<script>const d = ' + json.dumps(value) + ', unused = "ignored";</script>'
                path.write_text(text, encoding="utf-8-sig")
            script = book.private(path)
            self.assertTrue(script.startswith("window.laiuOpenBook("))
            self.assertTrue(script.endswith(");\n"))
            return script, json.loads(script.removeprefix("window.laiuOpenBook(").removesuffix(");\n"))

    def test_public_page_is_empty(self):
        page = book.render()
        self.assertIn('data-home="index.html"', page)
        self.assertIn('value="FlowNarrow" selected', page)
        self.assertIn('type="file"', page)
        self.assertIn("location.protocol === 'file:'", page)
        self.assertIn(book.LOCAL, page)
        for pattern in ("@@", "window.laiuOpenBook([", ".innerHTML", "eval(", "DOMParser", "new Function("):
            self.assertNotIn(pattern, page)

    def test_only_readings_in_numbered_order(self):
        script, rows = self.export(fixture())
        self.assertEqual(rows[0], ["а пи и", "а пи", "один", "one"])
        self.assertEqual([r[3] for r in rows], ["one", "2", "3", "4"])
        for word in ("Title", "Heading", "ignored", "unused"):
            self.assertNotIn(word, script)

    def test_strings_stay_text(self):
        data = fixture()
        example = '</script> "quoted" \\ { } \u2028 \u2029'
        data["english"][1] = example
        script, rows = self.export(data)
        self.assertNotIn("<", script)
        self.assertEqual(rows[0][3], example)

    def test_invalid_or_unaligned_input(self):
        invalid = [b"", b"\xff", b"const d = {partial", b"const d = {}",
                   b"const d = {unquoted:1}", b" " * (1 + book.MAX_BYTES)]
        data = fixture()
        data["street"]["ru"].append("extra")
        invalid.append(data)
        for item in [None, [], True, 12, " ", "a" * (book.MAX_LINE + 1), "\ud800"]:
            data = fixture()
            data["news"]["versions"][1][0] = item
            invalid.append(data)
        for i, case in enumerate(invalid):
            with self.subTest(case=i), self.assertRaises(ValueError):
                self.export(case)

    def test_count_bound(self):
        data = fixture()
        data["home"] = {key: ["x"] * book.MAX_ROWS for key in ("en", "ru")}
        data["home"]["versions"] = [["и"] * book.MAX_ROWS] * 2
        with self.assertRaises(ValueError):
            book._rows(data)


if __name__ == "__main__":
    unittest.main()
