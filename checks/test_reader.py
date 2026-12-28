"""Independent reading sheet: data identity matters more than display order."""
from collections import Counter
from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest

import learning_kit
import precision
import pud_handout as handout
import pud_laiu as pud
import standard


def payload(page):
    return json.loads(page.split('<script id="data" type="application/json">', 1)[1].split('</script>', 1)[0])


class Reader(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cards = handout.current()
        cls.reader, cls.hints = precision.prepare()
        cls.page = handout.render(cls.cards, kit=True, core=True)
        cls.data = payload(cls.page)

    def test_same_messages_with_and_without_the_everyday_list(self):
        glossary = handout.meanings(self.reader)
        for extended, practical, friendly, company, moments, living, daily, scenes, together, discovery, kindness, expected in [
            (False, False, False, False, False, False, False, False, False, False, False, (6931, 3, 3)),
            (True, False, False, False, False, False, False, False, False, False, False, (4883, 62, 45)),
            (True, True, False, False, False, False, False, False, False, False, False, (4000, 89, 63)),
            (True, True, True, False, False, False, False, False, False, False, False, (3847, 90, 63)),
            (True, True, True, True, False, False, False, False, False, False, False, (3690, 91, 63)),
            (True, True, True, True, True, False, False, False, False, False, False, (3406, 124, 85)),
            (True, True, True, True, True, True, False, False, False, False, False, (2974, 166, 115)),
            (True, True, True, True, True, True, True, False, False, False, False, (2656, 171, 117)),
            (True, True, True, True, True, True, True, True, False, False, False, (2286, 195, 135)),
            (True, True, True, True, True, True, True, True, True, False, False, (2095, 205, 141)),
            (True, True, True, True, True, True, True, True, True, True, False, (1873, 217, 150)),
            (True, True, True, True, True, True, True, True, True, True, True, (1736, 236, 164)),
        ]:
            scope = standard.reading_scope(glossary, extended=extended, practical=practical, friendly=friendly, company=company, moments=moments, living=living, daily=daily, scenes=scenes, together=together, discovery=discovery, kindness=kindness)
            needs = {c.digest[:16]: {w for w in c.words if scope[w] != "standard"}
                     for c in self.reader}
            direct = {key for key, words in needs.items() if not words}
            self.assertEqual((sum(map(len, needs.values())), len(direct),
                              len(direct - self.hints.keys())), expected)

    def test_exact_pilot_and_remainder(self):
        items = self.data["items"]
        self.assertEqual(self.data["pilot"], 20)
        self.assertEqual(len(items), 1000)
        self.assertEqual(len({code for code, _ in items}), 1000)
        for group, chosen in ((items[:20], True), (items[20:], False)):
            expected = sorted((c.digest[:16], c.form) for c in self.reader
                              if (c.position in pud.PILOT_POSITIONS) == chosen)
            self.assertEqual(group, [list(row) for row in expected])
        self.assertEqual(handout.render(reversed(self.cards), kit=True, core=True), self.page)
        for bad in (self.cards[1:], self.cards[:-1] + self.cards[:1],
                    [replace(self.cards[0], form="и ки."), *self.cards[1:]],
                    [replace(self.cards[0], sid=self.cards[1].sid), *self.cards[1:]]):
            with self.assertRaises(ValueError):
                handout.render(bad, kit=True, core=True)
        with self.assertRaises(ValueError):
            handout.render(self.cards, hints=self.data["words"], kit=True, core=True)

    def test_scoped_glosses(self):
        self.assertEqual(set(self.data), {"items", "words", "scope", "pilot", "hints"})
        self.assertEqual(self.data["words"], handout.meanings(self.reader))
        self.assertEqual(self.data["hints"], self.hints)
        scope = self.data["scope"]
        self.assertEqual(scope, standard.reading_scope(self.data["words"]))
        original = standard.reading_scope(handout.meanings(self.cards), extended=False)
        self.assertEqual(Counter(original.values()), {"standard": 303, "context": 10, "local": 1453})
        prior = standard.reading_scope(self.data["words"], friendly=False)
        self.assertEqual(Counter(prior.values()), {"standard": 511, "context": 10, "local": 1252})
        with_friendly = standard.reading_scope(self.data["words"], company=False)
        self.assertEqual(Counter(with_friendly.values()), {"standard": 561, "context": 10, "local": 1202})
        with_company = standard.reading_scope(self.data["words"], moments=False)
        self.assertEqual(Counter(with_company.values()), {"standard": 610, "context": 10, "local": 1153})
        with_moments = standard.reading_scope(self.data["words"], living=False)
        self.assertEqual(Counter(with_moments.values()), {"standard": 683, "context": 10, "local": 1080})
        with_living = standard.reading_scope(self.data["words"], daily=False)
        self.assertEqual(Counter(with_living.values()), {"standard": 773, "context": 10, "local": 990})
        with_daily = standard.reading_scope(self.data["words"], scenes=False)
        self.assertEqual(Counter(with_daily.values()), {"standard": 854, "context": 10, "local": 909})
        with_scenes = standard.reading_scope(self.data["words"], together=False)
        self.assertEqual(Counter(with_scenes.values()), {"standard": 951, "context": 10, "local": 812})
        with_together = standard.reading_scope(self.data["words"], discovery=False)
        self.assertEqual(Counter(with_together.values()), {"standard": 1051, "context": 10, "local": 712})
        with_discovery = standard.reading_scope(self.data["words"], kindness=False)
        self.assertEqual(Counter(with_discovery.values()), {"standard": 1151, "context": 10, "local": 612})
        self.assertEqual(Counter(scope.values()), {"standard": 1215, "context": 10, "local": 548})
        self.assertEqual({(prior[w], scope[w]) for w in scope if prior[w] != scope[w]},
                         {("local", "standard")})
        self.assertEqual(set(scope), {word for c in self.reader for word in c.words})
        self.assertEqual((scope["мури"], scope["коасам"]), ("context", "context"))
        self.assertIn("слово этого текста", self.page.lower())
        self.assertIn("не расширяют стандарт", self.page)
        self.assertIn("for this reading only", self.page)

    def test_no_keys_audio_or_legacy_text(self):
        self.assertIn('<h1>Своими словами</h1>', self.page)
        self.assertIn('data-home="index.html"', self.page)
        for marker in (learning_kit.ORIGINAL, learning_kit.LICENSE):
            self.assertEqual(self.page.count(f'href="{marker}"'), 1)
        for marker in ("sent_id", "voice.js", "data-utterance", "Звучание/", "Письменная проба",
                       "Экспериментальные переводы", "Written trial", "Trial translations", "@@"):
            self.assertNotIn(marker, self.page)
        self.assertNotRegex(self.page, r'\b[nw][0-9]{8}\b')
        self.assertIn("connect-src 'none'", self.page)

    def test_answers_preserve_only_unchanged_bindings(self):
        original = handout.data(self.cards)
        legacy = payload(handout.render(self.cards, kit=True))
        self.assertEqual(legacy, original)
        current = dict(self.data["items"])
        self.assertEqual({key: value for key, value in original["items"] if key in current},
                         {code: form for code, form in current.items() if code not in self.hints})
        self.assertEqual(len(current.keys() & dict(original["items"]).keys()), 587)
        previous = handout.reader_data(self.cards)["previous"]
        self.assertEqual(len(previous), 415)
        self.assertEqual({new for _, _, new in previous}, self.hints.keys())
        self.assertEqual(len({old for old, _, _ in previous} | current.keys()), 1415)
        for old, form, new in previous[:413]:
            self.assertEqual(dict(original["items"])[old], form)
            self.assertIn(new, self.hints)
        transitions = {old: target for old, _, target in previous[:413]}
        self.assertEqual(previous[413:], [[old, form, transitions[latest]]
                                         for old, form, latest in handout.earlier(self.cards)])
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "answers.tsv"
            for count in (20, 1000):
                rows = [f"{code}\t{form}\tReading {i}." for i, (code, form)
                        in enumerate(self.data["items"][:count])]
                file.write_text("code\tform\treading\n" + "\n".join(rows) + "\n", encoding="utf-8-sig")
                restored = pud.collect(self.reader, file, partial=count < 1000)
                self.assertEqual(len(restored), count)
                with self.assertRaises(ValueError):
                    pud.collect(self.cards, file, partial=count < 1000)
                if count == 20:
                    self.assertEqual([c.position for c, _ in restored], list(pud.PILOT_POSITIONS))
                    with self.assertRaises(ValueError):
                        pud.collect(self.reader, file)
