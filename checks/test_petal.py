"""An adjective describes the object. A vocative addresses the listener."""
import json
from itertools import product
import subprocess
import unittest

import course
import pud_sounds
import standard
import trial_lexicon
from test_company import EXTRA_SEAMS
from test_core_standard import LOCAL, cuts, heard
from test_cuddly import names_in
from test_everyday import family
from test_experience import run
from test_friendly import SEAMS
from test_strong_forms import variants
from test_together import inventory


class Petal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = inventory(petal=False)
        cls.after = inventory(stroll=False)
        cls.entries = standard.petal()

    def test_dictionary(self):
        self.assertEqual(len(self.entries), 28)
        self.assertEqual(standard.vocabulary(stroll=False), standard.vocabulary(petal=False) | self.entries)
        for key in ('words', 'en'):
            old, new = self.before[key], self.after[key]
            self.assertEqual(new.keys() - old.keys(), self.entries.keys())
            self.assertEqual({k: new[k] for k in old}, old)
        for w, (category, ru, en, base) in self.entries.items():
            entry = self.after['words'][w]
            self.assertEqual((category, base), ('Прилагательные', ''))
            self.assertEqual((entry['group'], entry['d'], self.after['en'][w]), (category, ru, en))
        self.assertEqual(names_in(self.before), names_in(self.after))

    def test_sound_and_boundaries(self):
        protected = set(LOCAL).union(course.SHORT, {'вэну'}, trial_lexicon.build()['entries'],
                                     names_in(self.before))
        for word, data in self.before['words'].items():
            protected.update(family(word, data['group']))
        new, owner = set(), {}
        for word, (category, *_) in self.entries.items():
            root, noun, plural, manner, top = family(word, category)
            self.assertEqual(heard(top), root)
            self.assertNotEqual(top, root)
            forms = [root, noun, plural, manner, top]
            new.update(forms)
            for form in forms:
                self.assertEqual(owner.setdefault(heard(form), root), root)
        self.assertEqual(len(new), 140)
        self.assertTrue(all(pud_sounds.spellable(w) for w in new))
        self.assertFalse(set(map(heard, new)) & pud_sounds.avoided())
        reduced = set(map(heard, new))
        self.assertEqual(len(reduced), 112)
        old = set(map(heard, protected))
        self.assertFalse(reduced & old)
        for w in reduced:
            # A regular manner adverb differs from its own root by -у.
            near = set(variants(w))
            self.assertFalse(near & old, w)
            self.assertEqual({owner[v] for v in near & reduced}, {owner[w]}, w)
        # Rejected: the adverb from the candidate мимос is too near music.
        self.assertIn('бимосу', old & set(variants('мимосу')))
        self.assertNotIn('мимос', self.entries)
        for loss in (False, True):
            full = protected | self.entries.keys()
            self.assertFalse(cuts(full, self.entries, loss=loss))
            self.assertEqual(cuts(full, protected, loss=loss), cuts(protected, protected, loss=loss))

    def test_spoken_joins(self):
        packet = json.dumps(dict(before=self.before['words'], after=self.after['words']), ensure_ascii=False)
        expected = dict(losses=[], accepted=1944615, phases=[], groups=[], degree=True)
        for script, want in ((SEAMS, expected), (EXTRA_SEAMS, [])):
            result = subprocess.check_output(['node', '-e', script], input=packet, encoding='utf-8',
                                             timeout=90, cwd=standard.ROOT)
            self.assertEqual(json.loads(result), want)

    def test_preserve_each_adjective_and_head(self):
        # A grammatical stress test, not a claim that every combination is common.
        cases, expected = [], []
        question = 'эмас а пи?\n'
        for prop, noun in product(self.entries, standard.nest()):
            short = prop + ' ' + noun + '.'
            full = 'и пи ' + short
            for line in (full, short):
                cases.append([question + line, '', True])
                expected.append((full, question + short))
        self.assertEqual(len(cases), 2240)
        for case, (rows, brief, *_), (answer, want) in zip(cases, run(cases), expected, strict=True):
            self.assertEqual(rows[-1][:2], ['ok', answer], case)
            self.assertEqual(brief, want, case)

    def test_keep_the_listener_separate(self):
        examples = [
            ('витупулун, павивэ булуку.', 'витупулун, и пи павивэ булуку.'),
            ('нумипул вэмуну, арилун.', 'и пи нумипул вэмуну, арилун.'),
            ('мэбини вупобо.', 'и пи мэбини вупобо.'),
        ]
        for (line, full), (rows, *_) in zip(examples, run([
                ['эмас а пи?\n' + line, '', True] for line, _ in examples]), strict=True):
            self.assertEqual(rows[-1][:2], ['ok', full], line)
        for rows, *_ in run([['эмас а пи?\n' + line, '', True] for line in
                             ('мэбини витупулун.', 'мэлуми.', 'нумипул вэмунулун.')]):
            self.assertNotEqual(rows[-1][0], 'ok', rows)
