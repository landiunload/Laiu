"""The two GitHub entrances lead to the same live lessons and real Laiu glyphs."""
import json
from pathlib import Path
import re
import struct
import unittest
from urllib.parse import unquote, urlsplit
from xml.etree import ElementTree

import check_docs
import week_story


ROOT = check_docs.ROOT
ART = ROOT / ".github" / "art"
SITE = "https://landiunload.github.io/Laiu/"
ISSUE = "https://github.com/landiunload/Laiu/issues/new?template="


class Welcome(unittest.TestCase):
    def test_published_destinations(self):
        manifest = json.loads((ROOT / "docs" / "manifest.json").read_bytes())
        targets = {}
        forms = {p.name for p in (ROOT / ".github/ISSUE_TEMPLATE").glob("*.yml")
                 if p.name != "config.yml"}
        self.assertTrue(forms)
        for name, lang in (("README.md", "ru"), ("README.en.md", "en")):
            source = ROOT / name
            text = source.read_text(encoding="utf-8")
            targets[lang] = set()
            feedback = set()
            links = check_docs.MARKDOWN_LINK.findall(text) + re.findall(r'href="([^"]+)"', text)
            for url in links:
                if url.startswith(ISSUE):
                    feedback.add(url.removeprefix(ISSUE))
                if not url.startswith(SITE):
                    self.assertFalse(check_docs.missing_target(source, url), url)
                    self.assertFalse(url.startswith("docs/") and ".html" in url, url)
                    continue
                addr = urlsplit(url.removeprefix(SITE))
                path = unquote(addr.path) or "index.html"
                self.assertIn(path, manifest["sha256"])
                if path == "index.html" and addr.query in ("lang=en", "lang=ru"):
                    continue  # The language switch links to the other edition too.
                self.assertEqual(addr.query, "lang=" + lang, url)
                targets[lang].add((path, addr.fragment))
            self.assertEqual(forms, feedback)
            self.assertIn(("Неделя.html", "story"), targets[lang])
            self.assertIn(("Лия.html", ""), targets[lang])
        self.assertEqual(targets["ru"], targets["en"])
        # Textbook tabs, playback options and story sections are created at runtime.
        for path, anchor in targets["ru"]:
            if anchor:
                html = (ROOT / "docs" / path).read_text(encoding="utf-8")
                self.assertTrue(any(pattern.format(anchor) in html for pattern in
                    ('id="{}"', ".id='{}'", 'value="{}"', "'#{}'")), (path, anchor))

    def test_artwork(self):
        from make_lesson_alphabet import HAND, Plate

        plate = Plate("Laiu", 1280, 640)
        for name, word, x, y, size, colour in (
                ("laiu.svg", "лаиу", 402, 451, 72, "#FFEDBA"),
                ("story.svg", week_story.LINES[3][0], 580, 116, 73, "#144A46")):
            svg = (ART / name).read_text(encoding="utf-8")
            ElementTree.fromstring(svg)
            plate.items = []
            plate.word(x, y, word, size, HAND, colour)
            self.assertIn("\n".join(plate.items), svg, name)
        image = (ART / "laiu.png").read_bytes()
        self.assertEqual(image[:8], b"\x89PNG\r\n\x1a\n")
        self.assertEqual(struct.unpack(">II", image[16:24]), (1280, 640))
        self.assertLess(len(image), 1_000_000)
        self.assertIn('main/.github/art/laiu.png"', (ROOT / "docs/index.html").read_text(encoding="utf-8"))
