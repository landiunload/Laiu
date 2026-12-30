"""Blind reading is an additional view. Keep the historical 1,000 prompts intact."""
from collections import Counter
import json
import unittest

import independent
import precision
import pud_handout
import standard


class ReadingAlone(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cards, cls.notes = precision.prepare()
        cls.words = pud_handout.meanings(cls.cards)
        cls.scope = standard.reading_scope(cls.words)
        cls.view = independent.assess(cls.words, cls.scope, cls.cards, cls.notes)

    def test_exact_unglossed_subset_including_numeric_prompts(self):
        expected = {c.digest[:16] for c in self.cards
                    if all(self.scope[w] == 'standard' for w in c.words)}
        self.assertEqual(len(expected), 298)
        self.assertEqual(self.view['solo'], sorted(expected.intersection(self.notes)))
        self.assertEqual(len(self.view['solo']), 97)
        self.assertEqual(len(expected.difference(self.notes)), 201)
        self.assertEqual(len(self.notes), 413)

    def test_local_is_not_a_different_description_of_a_course_word(self):
        known = json.loads(standard.atlas().decode().removeprefix('window.LAIU = ').strip().removesuffix(';'))['words']
        groups = Counter('outside' if any(w not in known for w in c.words)
                         else 'different' if any(known[w]['d'] != self.words[w] for w in c.words)
                         else 'same' for c in self.cards)
        self.assertEqual(groups, {'outside': 633, 'different': 69, 'same': 298})
        self.assertEqual(self.view['groups'], groups)
        self.assertEqual(Counter(self.scope.values()), {'standard': 1353, 'context': 10, 'local': 410})

    def test_context_is_preserved_when_a_cue_changes_the_meaning(self):
        normal = self.view['ordinary']
        self.assertEqual(normal, {'лэм': 'на тему', 'тумлэ': 'сегодня', 'пум': 'помогать кому-то',
                                  'тэпу': 'способ действия'})
        contextual = {w for w in self.scope if self.scope[w] == 'context'} - normal.keys()
        self.assertEqual(contextual, {'мури', 'рэв', 'лэром', 'мэс', 'тун', 'коасам'})
        self.assertIn('права', self.words['мури'])
        self.assertEqual(self.view['remaining'], 1287)
        self.assertEqual(self.view['glossary_free'], 341)
        self.assertEqual(self.view['note_free'], 226)
        self.assertEqual(sum(sum(self.scope[w] != 'standard' for w in set(c.words))
                             for c in self.cards), 1451)
        with self.assertRaisesRegex(ValueError, 'лэм'):
            independent.assess({**self.words, 'лэм': 'сегодня'}, self.scope, self.cards, self.notes)

    def test_core_only_and_unchanged_tsv_identity(self):
        cards = pud_handout.current()
        legacy = pud_handout.render(cards, kit=True)
        self.assertNotIn('id="checkAttempt"', legacy)
        page = pud_handout.render(cards, kit=True, core=True)
        self.assertIn('id="checkAttempt"', page)
        self.assertIn('value="solo"', page)
        self.assertIn('value="own"', page)
        raw = page.split('<script id="data" type="application/json">', 1)[1].split('</script>', 1)[0]
        payload = json.loads(raw)
        self.assertEqual(payload['words'], self.words)
        self.assertEqual(payload['scope'], self.scope)
        self.assertEqual(payload['hints'], self.notes)
        self.assertCountEqual(payload['items'], [[c.digest[:16], c.form] for c in self.cards])
