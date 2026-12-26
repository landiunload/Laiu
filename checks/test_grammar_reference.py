"""Cross-check the static grammar reference, including its offline fragment links."""
from collections import Counter
import base64
from dataclasses import replace
from html.parser import HTMLParser
import re
import unittest
from unittest.mock import patch

import grammar_reference as guide


class Audit(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = []
        self.hrefs = []
        self.tags = Counter()
        self.statuses = Counter()
        self.other = []
        self.words = []
        self.reading = False

    def handle_starttag(self, tag, attrs):
        self.tags[tag] += 1
        data = dict(attrs)
        if tag == "article":
            self.statuses[data.get("data-status")] += 1
        if tag == "dt":
            self.reading = True
        for key, value in attrs:
            if key == "id":
                self.ids.append(value)
            elif tag == "a" and key == "href":
                self.hrefs.append(value)
            elif key in ("href", "src", "action", "poster", "srcset"):
                self.other.append((key, value))

    def handle_data(self, text):
        if self.reading:
            self.words.append(text)

    def handle_endtag(self, tag):
        if tag == "dt":
            self.reading = False


class GrammarReferenceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = guide.collect()
        cls.page = guide.render()
        cls.audit = Audit()
        cls.audit.feed(cls.page)
        cls.audit.close()

    def test_examples_are_real_inline_quotes_in_correct_sections(self):
        stock = guide.inventory()
        files = set()
        expected = []
        original = []
        course = guide.course.read_course(guide.course.BOOK.read_text(encoding="utf-8-sig"))
        for _, topics in guide.CHAPTERS:
            for topic in topics:
                files.add(topic.source)
                lines = (guide.ROOT / (topic.source + ".md")).read_text(encoding="utf-8-sig").splitlines()
                examples = self.data[topic.key]
                self.assertGreaterEqual(len(examples), 2)
                self.assertEqual(len(examples), len(topic.examples))
                for quote, translation, gloss in examples:
                    self.assertIn(quote.text, lines[quote.line-1].split("`")[1::2])
                    header = next(row for row in reversed(lines[:quote.line]) if row.startswith("#"))
                    self.assertEqual(quote.heading, header.lstrip("# ").replace("`", ""))
                    self.assertTrue(translation.strip())
                    words = re.findall("[а-яё]+", quote.text.lower())
                    if topic.key.startswith("short-"):
                        self.assertEqual(topic.source, guide.BOOK)
                        self.assertIn(quote.text, course.forms)
                    else:
                        self.assertTrue(all(w in stock for w in words))
                        original.extend(words)
                    self.assertEqual(gloss, [(w, stock[w]["d"].replace("`", "") if w in stock else
                                              "Краткая запись · " + guide.course.SHORT[w]) for w in words])
                    expected.extend(words)
        self.assertEqual(len(files), 15)
        self.assertEqual(expected, self.audit.words)
        self.assertEqual((len(original), len(set(original))), (560, 105))
        self.assertEqual((len(expected), len(set(expected))), (633, 117))
        self.assertEqual([w for w in expected if w not in stock], ["нонки","рунки","сул","мав","мав","ирман"])

    def test_reply_cites_the_question_it_answers(self):
        lines = (guide.ROOT / "Вопросительные слова.md").read_text(encoding="utf-8-sig").splitlines()
        for (quote, _, _), answer in zip(self.data["reply"][1:], ("ла", "ли"), strict=True):
            self.assertIn(f"`а ли ки эм?` | `{answer}`", lines[quote.line-1])

    def test_static_page_and_no_external_assets(self):
        self.assertEqual(guide.render(), self.page)
        self.assertNotIn("@@", self.page)
        # Only the three pinned data URIs may occur in CSS.
        embedded = re.findall(r'url\("data:font/ttf;base64,([A-Za-z0-9+/=]+)"\)', self.page)
        self.assertEqual([base64.b64decode(blob, validate=True) for blob in embedded],
                         [guide.lettering.content(f) for f in guide.lettering.FACES])
        static = re.sub(r'url\("data:font/ttf;base64,[A-Za-z0-9+/=]+"\)', "", self.page)
        self.assertNotRegex(static, r"(?i)https?:|@import|\burl\s*\(|\bfetch\s*\(")
        self.assertEqual(self.audit.other, [])
        self.assertEqual(self.audit.statuses, {"trial": 2, "rule": 43})
        self.assertEqual(self.audit.tags["q"], 138)
        self.assertEqual(self.audit.tags["dl"], 138)
        self.assertEqual(self.audit.tags["article"], 45)
        self.assertEqual(self.page.count('class="check"'), 45)
        for key in ("experiment-only", "experiment-feelings"):
            self.assertIn(f'id="{key}" data-status="trial"', self.page)

    def test_english_covers_every_example_gloss_and_topic(self):
        labels = guide.interface.english("grammar_reference")
        for chapter, topics in guide.CHAPTERS:
            for topic in topics:
                sources = [chapter, topic.title, topic.rule, topic.question, topic.answer,
                           topic.tags, "↑ " + topic.title, topic.source + " · цитаты"]
                for quote, translation, gloss in self.data[topic.key]:
                    sources.extend([translation, quote.heading + " · строка {0}"])
                    sources.extend(label for _, label in gloss)
                for source in sources:
                    self.assertRegex(labels[" ".join(source.split())], r"[A-Za-z]", topic.key)
        for source, translation in labels.items():
            self.assertEqual(sorted(re.findall(r"\{\d+\}", source)),
                             sorted(re.findall(r"\{\d+\}", translation)), source)

    def test_unique_fragments_and_in_page_paths(self):
        ids = set(self.audit.ids)
        self.assertEqual(len(ids), len(self.audit.ids))
        for href in self.audit.hrefs:
            self.assertTrue(href.startswith("#"))
            self.assertIn(href[1:], ids)
        for key in self.data:
            self.assertIn("#" + key, self.audit.hrefs)
            self.assertIn("#src-" + key, self.audit.hrefs)

    def test_incomplete_quotes_and_unmarked_text_do_not_count(self):
        self.assertEqual(guide.quotations("## Проба\nи ки.\n`и ки\n`и ки?`").keys(), {"и ки?"})
        with patch.object(guide, "quotations", return_value={}):
            with self.assertRaisesRegex(ValueError, "нет цитаты"):
                guide.render()

    def test_unknown_gloss_fails(self):
        stock = guide.inventory()
        del stock["лип"]
        with patch.object(guide, "inventory", return_value=stock):
            with self.assertRaisesRegex(ValueError, "Вне Атласа"):
                guide.render()

    def test_markup_in_editorial_fields_is_escaped(self):
        item = replace(guide.CHAPTERS[0][1][0], answer="<script>alert(1)</script>")
        with patch.object(guide, "CHAPTERS", (("Пример", (item,)),)):
            page = guide.render()
            self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", page)
            self.assertNotIn("<script>alert(1)", page)


if __name__ == "__main__":
    unittest.main()
