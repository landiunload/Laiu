"""Short garden replies retain the object, the call and its exact position."""
import json
import subprocess
import unittest

import interface
import precision
import pud_handout
import standard
import study
import trial_lexicon
from test_cuddly import DistinctNouns, names_in
from test_experience import Q, S, group, run
from test_strong_forms import variants
from test_together import inventory


OBJECTS = {
    'пи': 'вакипо ваполо витипо вумусу вокуно ванапо вэбусо мотон болон вакуту бонапо бивипо сополу никипу нувупу',
    'бэкис': 'сувипу тиноку ламису кубум', 'пунар': 'токон тумуку', 'кунус': 'налопу кимаку', 'ро': 'вубэс',
}


class Orchard(DistinctNouns, unittest.TestCase):
    size = 24
    # The one attested word keeps its exact ending and sense. The other
    # roots follow the same selection rule as the earlier everyday sets.
    attested = frozenset({'вубэс'})
    pattern = rf'(?:{DistinctNouns.pattern}|^вубэс$)'

    @classmethod
    def setUpClass(cls):
        cls.before = inventory(orchard=False)
        cls.after = inventory(mochi=False)
        cls.entries = standard.orchard()
        cls.names = names_in(cls.after)
        cls.accepted = 1698573

    def test_senses_and_reader_scope(self):
        old = standard.vocabulary(orchard=False)
        self.assertEqual(standard.vocabulary(mochi=False), old | self.entries)
        self.assertEqual((len(self.before['words']), len(self.after['words'])), (2016, 2040))
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        trial = trial_lexicon.build()['entries']
        self.assertEqual(trial.keys() & self.entries.keys(), self.attested)
        for word, (category, ru, en, _) in self.entries.items():
            self.assertEqual(book['words'][word], [ru, category, '', ''])
            self.assertEqual(labels[ru], en)
            self.assertEqual(set(variants(word)) & trial.keys(), self.attested & {word})
        cards, phrases = precision.prepare()
        glossary = pud_handout.meanings(cards)
        before = standard.reading_scope(glossary, orchard=False)
        after = standard.reading_scope(glossary, mochi=False)
        self.assertEqual({w for w in glossary if before[w] != after[w]}, self.attested)
        word = 'вубэс'
        self.assertEqual((before[word], after[word]), ('local', 'standard'))
        self.assertEqual(self.entries[word], ('Существительные', 'неурожай', 'crop failure', ''))
        self.assertEqual(glossary[word], 'неурожай')
        self.assertEqual(interface.hints(glossary)[glossary[word]], 'crop failure')
        case = trial[word]
        self.assertEqual([(s['source'], s['status'], s['gloss']) for s in case['senses']],
                         [('PUD', 'проба', 'неурожай')])
        self.assertEqual(set(case['flags']), {'example', 'risk'})
        card, = (c for c in cards if word in c.words)
        self.assertEqual((card.position, card.words.count(word)), (459, 1))
        self.assertEqual({w for w in card.words if before[w] != 'standard'}, {word})
        self.assertEqual({after[w] for w in card.words}, {'standard'})
        self.assertEqual(phrases[card.digest[:16]]['anchor'], 'рури си вэболам')

    def check_replies(self, deck, totals):
        cases = [group('', S + q, Q + a) for q, full, brief in deck for a in (full, brief)]
        expected = [(full, brief, long) for _, full, brief in deck for long in (True, False)]
        total = saved = 0
        for (full, brief, long), (rows, short, beats, gain, fee) in zip(expected, run(cases), strict=True):
            self.assertEqual(rows[-1], ['ok', full, None])
            self.assertEqual(short.splitlines()[-1], Q + brief)
            self.assertEqual(fee, 0)
            if long:
                self.assertGreater(gain, 0)
                total += beats
                saved += gain
            else:
                self.assertEqual(gain, 0)
        self.assertEqual((total, total - saved), totals)

    def test_short_replies(self):
        deck = [(f'эмас а {verb}?', f'и {verb} {word}.', word + '.')
                for verb, words in OBJECTS.items() for word in words.split()]
        self.assertCountEqual([brief[:-1] for _, _, brief in deck], self.entries)
        self.check_replies(deck, (227, 171))

    def test_pause_and_roles(self):
        question = 'эмас а пи?'
        deck = []
        for call, word in [('вакиполун', 'бонапо'), ('бонаполун', 'вакипо'),
                           ('мотонун', 'ваполо'), ('болонун', 'бивипо')]:
            obj = 'ви ' + word
            deck.append((question, f'{call}, и пи {obj}.', f'{call}, {obj}.'))
            deck.append((question, f'и пи {obj}, {call}.', f'{obj}, {call}.'))
        self.check_replies(deck, (108, 92))
        invalid = ['вакипоун, ви бонапо.', 'мотонлун, ви бонапо.', 'вакиполун ви бонапо.',
                   'вакиполун, ви бонаполун.']
        for rows, _, _, gain, _ in run([group('', S + question, Q + reply) for reply in invalid]):
            self.assertEqual(rows[-1][0], 'outside')
            self.assertEqual(gain, 0)

    def test_lean_derives_the_same_addresses(self):
        probe = """import Laiu.Orchard
open Laiu
#eval Orchard.forms.map (fun w => [w, Morphology.affectionateForm w])
"""
        check = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
                               cwd=standard.ROOT / 'Lean', input=probe,
                               capture_output=True, encoding='utf-8', timeout=120)
        self.assertEqual(check.returncode, 0, check.stderr + check.stdout[-1100:])
        expected = {stem: call for call, (stem, *_) in self.names.items() if stem in self.entries}
        self.assertEqual(dict(json.loads(check.stdout)), expected)


if __name__ == '__main__':
    unittest.main()
