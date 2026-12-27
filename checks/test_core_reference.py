"""The study edition quotes only reviewed rules, with source and input links."""
import json
import re
import unittest
from dataclasses import replace
from unittest.mock import patch
from urllib.parse import unquote

import grammar_reference as guide
from test_grammar_reference import Audit


class CoreReferenceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = guide.collect(core=True)
        cls.page = guide.render(kit=True, core=True)
        cls.audit = Audit()
        cls.audit.feed(cls.page)
        cls.audit.close()
        cls.labels, _ = json.JSONDecoder().raw_decode(cls.page.split("window.laiuEnglish=", 1)[1])

    def test_only_reviewed_rules_with_complete_examples(self):
        full = guide.collect()
        self.assertEqual(full.keys() - self.data.keys(), {"experiment-only", "experiment-feelings"})
        self.assertEqual(self.data, {k: full[k] for k in self.data})
        self.assertEqual(self.audit.statuses, {"rule": 43})
        self.assertEqual(self.audit.tags["q"], 134)
        self.assertEqual(self.audit.tags["dl"], 134)
        self.assertEqual(self.page.count('class="check"'), 43)
        self.assertEqual(len(self.audit.words), 579)
        self.assertIn("43 темы · 134 примера", self.page)
        self.assertNotIn("mode", self.audit.ids)
        self.assertNotRegex(self.page, r"(?i)эксперимент|в этой пробе|проба с вложенной|мог построить дом|"
                                       r"experiment-|область ограничения|смешанные чувства|сулсии")
        self.assertIn("прямое дополнение", self.page)
        self.assertIn("личное местоимение", self.page)
        self.assertIn("о мил мон сул.", self.page)

    def test_unreviewed_additions_do_not_silently_enter_the_guide(self):
        chapter, topics = guide.CHAPTERS[0]
        unknown = replace(topics[0], key="another-rule")
        with patch.object(guide, "CHAPTERS", ((chapter, topics + (unknown,)), *guide.CHAPTERS[1:])):
            with self.assertRaisesRegex(ValueError, "another-rule"):
                guide.collect(core=True)

    def test_bilingual_coverage_in_published_dictionary(self):
        labels = self.labels
        for chapter, topics in guide.chapters(core=True):
            for topic in topics:
                sources = [chapter, "{0} · " + chapter, topic.title, topic.rule, topic.question,
                           topic.answer, topic.tags, "↑ " + topic.title, topic.source + " · цитаты",
                           "{0} · " + topic.source + ".md"]
                for quote, translation, gloss in self.data[topic.key]:
                    sources.extend([translation, quote.heading + " · строка {0}"])
                    sources.extend(label for _, label in gloss)
                for source in sources:
                    self.assertRegex(labels[" ".join(source.split())], r"[A-Za-z]", topic.key)
        for key in ("{0} из {1}", "Разобрать в новой вкладке «{0}»",
                    "После девяти уроков · {0} темы · {1} примера",
                    "Разобрать фразу ↗", "Рукописный сжатый · Flow Narrow", "Очистить поиск"):
            self.assertIn(key, labels)
        for source, translation in labels.items():
            self.assertEqual(sorted(re.findall(r"\{\d+\}", source)),
                             sorted(re.findall(r"\{\d+\}", translation)), source)
        for _, topics in guide.CHAPTERS:
            for topic in topics:
                if topic.key not in self.data:
                    for source in (topic.title, topic.rule, topic.question, topic.answer,
                                   topic.tags, *[t for _, t in topic.examples]):
                        self.assertNotIn(source, labels)

    def test_fragments_and_every_parse_target_match_the_quote(self):
        ids = set(self.audit.ids)
        self.assertEqual(len(ids), len(self.audit.ids))
        path = "Письмо/Проверка.html#example="
        links = []
        for href in self.audit.hrefs:
            if href.startswith("#"):
                self.assertIn(href[1:], ids)
            else:
                self.assertTrue(href.startswith(path), href)
                links.append(unquote(href[len(path):]))
        forms = [q.text.lower() for rows in self.data.values() for q, _, _ in rows]
        self.assertEqual(links, forms)
        self.assertEqual(re.findall(r'data-utterance="([^"]+)"', self.page), forms)
        self.assertEqual(self.page.count('target="_blank" rel="noopener"'), len(forms))
        self.assertNotIn(path, guide.render(core=True))
        self.assertEqual(self.audit.other, [("src", guide.interface.pronunciation.BANKS[k])
                                            for k in ("course", "words")] + [("src", "voice.js")])


if __name__ == "__main__":
    unittest.main()
