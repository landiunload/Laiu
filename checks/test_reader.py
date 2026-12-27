"""Independent reading sheet: data identity matters more than display order."""
from collections import Counter
from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest

import learning_kit
import pud_handout as handout
import pud_laiu as pud
import standard


def payload(page):
    return json.loads(page.split('<script id="data" type="application/json">', 1)[1].split('</script>', 1)[0])


class Reader(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cards = handout.current()
        cls.page = handout.render(cls.cards, kit=True, core=True)
        cls.data = payload(cls.page)

    def test_exact_pilot_and_remainder(self):
        items = self.data["items"]
        self.assertEqual(self.data["pilot"], 20)
        self.assertEqual(len(items), 1000)
        self.assertEqual(len({code for code, _ in items}), 1000)
        for group, chosen in ((items[:20], True), (items[20:], False)):
            expected = sorted((c.digest[:16], c.form) for c in self.cards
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
        self.assertEqual(set(self.data), {"items", "words", "scope", "pilot"})
        self.assertEqual(self.data["words"], handout.meanings(self.cards))
        scope = self.data["scope"]
        self.assertEqual(scope, standard.reading_scope(self.data["words"]))
        self.assertEqual(Counter(scope.values()), {"standard": 303, "context": 10, "local": 1453})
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

    def test_tsv_binding_unchanged(self):
        original = handout.data(self.cards)
        self.assertEqual(dict(self.data["items"]), dict(original["items"]))
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "answers.tsv"
            for count in (20, 1000):
                rows = [f"{code}\t{form}\tReading {i}." for i, (code, form)
                        in enumerate(self.data["items"][:count])]
                file.write_text("code\tform\treading\n" + "\n".join(rows) + "\n", encoding="utf-8-sig")
                restored = pud.collect(self.cards, file, partial=count < 1000)
                self.assertEqual(len(restored), count)
                if count == 20:
                    self.assertEqual([c.position for c, _ in restored], list(pud.PILOT_POSITIONS))
                    with self.assertRaises(ValueError):
                        pud.collect(self.cards, file)
