"""Pet names are calls. A small animal is still the object of seeing."""
import json
from itertools import product
import re
import subprocess
import unittest

import concise
import course
import endearments
import pud_sounds
import standard
import trial_lexicon
from test_company import EXTRA_SEAMS
from test_core_standard import LOCAL, cuts, heard
from test_everyday import family
from test_experience import run
from test_friendly import SEAMS
from test_together import inventory


def tokens(line):
    return ' '.join(re.findall(r'[а-я]+|[,?.!]', line))


def names_in(scope):
    return {name: info for name, info in endearments.names().items() if info[0] in scope['words']}


class NounChecks:
    size = 16
    pattern = r'^(?:[пбтквсмнрл][иуаоэ]){2,3}[млнр]?$'
    attested = frozenset()

    def test_dictionary_and_production(self):
        self.assertEqual(len(self.entries), self.size)
        for key in ('words', 'en'):
            previous, current = self.before[key], self.after[key]
            self.assertEqual(current.keys() - previous.keys(), self.entries.keys())
            self.assertEqual({k: current[k] for k in previous}, previous)
        reserved = set(self.before['words']).union(LOCAL, course.SHORT, {'вэну'},
                                                    trial_lexicon.build()['entries'].keys() - self.attested)
        protected = reserved.copy()
        for w, info in self.before['words'].items():
            protected.update(family(w, info['group']))
        new = set()
        for w, (group, ru, en, base) in self.entries.items():
            entry = self.after['words'][w]
            self.assertEqual((entry['group'], entry['d'], self.after['en'][w], base),
                             ('Существительные', ru, en, ''))
            self.assertRegex(w, self.pattern)
            call = w + ('лун' if w[-1] in 'иуаоэ' else 'ун')
            self.assertEqual(self.names[call], (w, ru, en))
            self.assertIn(call, family(w, group))
            new.update(family(w, group))
        self.assertEqual(len(set(map(heard, new))), 3 * self.size)
        self.assertTrue(all(pud_sounds.spellable(w) for w in new))
        self.assertTrue(set(map(heard, new)).isdisjoint(map(heard, protected)))
        calls = {w for w, (stem, *_) in self.names.items() if stem in self.entries}
        old = protected.union(self.names.keys() - calls)
        active = set(self.entries) | calls
        for loss in (False, True):
            self.assertEqual(cuts(old | active, active, loss=loss), {})
            self.assertEqual(cuts(old | active, old, loss=loss), cuts(old, old, loss=loss))

    def test_keep_seams(self):
        data = json.dumps(dict(before=self.before['words'], after=self.after['words']), ensure_ascii=False)
        expected = dict(losses=[], accepted=self.accepted, phases=[], groups=[], degree=True)
        for script, want in ((SEAMS, expected), (EXTRA_SEAMS, [])):
            result = subprocess.check_output(['node', '-e', script], input=data, encoding='utf-8',
                                             timeout=90, cwd=standard.ROOT)
            self.assertEqual(json.loads(result), want)


class DistinctNouns(NounChecks):
    def test_not_a_single_sound_away(self):
        from test_strong_forms import variants
        words = self.after['words'].keys()
        for w in self.entries:
            self.assertEqual(set(variants(w)) & words, {w})


class Mochi(DistinctNouns, unittest.TestCase):
    size = 28

    @classmethod
    def setUpClass(cls):
        cls.before = inventory(mochi=False)
        cls.after = inventory(nest=False)
        cls.entries = standard.mochi()
        cls.accepted = 1762267
        cls.names = names_in(cls.after)


class Lantern(DistinctNouns, unittest.TestCase):
    size = 24

    @classmethod
    def setUpClass(cls):
        cls.before = inventory(lantern=False)
        cls.after = inventory(orchard=False)
        cls.entries = standard.lantern()
        cls.accepted = 1637084
        cls.names = names_in(cls.after)


class Ripple(DistinctNouns, unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = inventory(ripple=False)
        cls.after = inventory(bloom=False)
        cls.entries = standard.ripple()
        cls.accepted = 1535054
        cls.names = names_in(cls.after)

class Picnic(NounChecks, unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = inventory(picnic=False)
        cls.after = inventory(meadow=False)
        cls.entries = standard.picnic()
        cls.accepted = 1425279
        cls.names = names_in(cls.after)


class Cuddly(NounChecks, unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = inventory(cuddly=False)
        cls.after = inventory(nearby=False)
        cls.entries = standard.cuddly()
        cls.accepted = 1332249
        cls.names = names_in(cls.after)

    def test_onomatopoeia(self):
        # A tempting onomatopoeia breaks four existing noun boundaries.
        self.assertIn('мури', self.before['words'])
        self.assertNotIn('мурипу', self.after['words'])
        self.assertEqual(heard('мури' + 'пува'), heard('мурипу' + 'ва'))

    def test_roles_both_orders(self):
        question = 'эмас а пи?'
        nouns = set(self.entries) | {'пува', 'ари'}
        forms = {stem: name for name, (stem, *_) in self.names.items()}
        cases, expected, lean, back = [], [], [], []
        for stem, noun, first in product(sorted(nouns), sorted(nouns), (True, False)):
            name = forms[stem]
            obj = 'ви ' + noun
            full, short = [((name + ', ' + word) if first else (word + ', ' + name)) + '.'
                           for word in ('и пи ' + obj, obj)]
            for reply in (full, short):
                cases.append([question + '\n' + reply, '', True])
                expected.append(full)
                lean.append(tokens(question) + '\t' + tokens(reply))
                back.append('\t'.join([stem, noun, tokens(full), tokens(short)]))
        for q, reply in [(question,'ви ари, пува.'), (question,'пувалун, ви арилун.'),
                         (question,'ви ари пувалун.'), (question,'пувалун.'),
                         ('эмас а ми?', 'ви ари, пувалун.'), ('', 'ви ари, пувалун.')]:
            lean.append(tokens(q) + '\t' + tokens(reply))
            back.append('-')
        out = subprocess.check_output(['lake', 'env', 'lean', '-DwarningAsError=true', '--run',
                                       '../checks/cuddly.lean'], cwd=standard.ROOT / 'Lean',
                                      input=' '.join(sorted(forms)) + '\n' + '\n'.join(lean),
                                      encoding='utf-8', timeout=90)
        self.assertEqual(out.splitlines(), back)
        self.assertEqual(len(cases), 1296)
        for case, want, (rows, *_) in zip(cases, expected, run(cases), strict=True):
            self.assertEqual(rows[-1], ['ok', want, None], case[0])

    def test_topic_keeps_age_and_question(self):
        question = 'а мо мит мэра куа и.'
        cases = [[question + '\n' + answer, '', True] for answer in (
            'лэм вубан эм?', 'и мит мэра куа а лэм вубан эм?', 'лэм вумипо эм?')]
        self.assertEqual(heard('вубан' + 'эм'), heard('вубан' + 'нэм'))
        unclear, adult_or_young, kitten = run(cases)
        self.assertNotEqual(unclear[0][-1][0], 'ok')
        self.assertEqual(adult_or_young[0][-1], ['ok', 'и мит мэра куа а лэм вубан эм?', None])
        self.assertEqual(kitten[0][-1], ['ok', 'и мит мэра куа а лэм вумипо эм?', None])

    def test_blind_deck(self):
        recordings = {pair for deck in concise.little_audio() for pair in map(tuple, deck)}
        self.assertEqual(len(recordings), 8)
        directions = {}
        for call, word, *_ in concise.LITTLE:
            for first in (True, False):
                answer = call + ', ви ' + word if first else 'ви ' + word + ', ' + call
                directions['эмас а пи? ' + answer + '.'] = (call, word)
        self.assertEqual({short for _, short in recordings}, directions.keys())
        for full, short in recordings:
            self.assertEqual(full.replace('и пи ви ', 'ви '), short)


if __name__ == '__main__':
    unittest.main()
