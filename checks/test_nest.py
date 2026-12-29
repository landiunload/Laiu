"""An address names the listener. Keep it separate from a toy, pet or sound."""
import json
import subprocess
import unittest

import interface
import precision
import pud_handout
import standard
import study
import trial_lexicon
from test_core_standard import heard
from test_cuddly import DistinctNouns, names_in, tokens
from test_everyday import family
from test_experience import Q, S, group, run
from test_strong_forms import variants
from test_together import inventory


OBJECTS = {
    'пи': ('намом лунопо панан лакан субану лобом моком тубопо толопо '
           'боном мапуно вэмуну витупу вэкупу бинопо вукубу вэбиво вупобо вэмипу савупу ванаку'),
    'пунар': 'нопосо номипо ликупу нусопо синупу сунуко тимусу лимом ланапу линан',
    'бэкис': 'мувэр кувоку кубимо булуку ласипо',
    'би': 'тунипу бэмусу бамуку',
    'кунус': 'тапобо',
}

# The same call may accompany different objects. A toy is not necessarily
# plush, and a tortoise and a sea turtle are different animals.
PAIRS = (
    ('витупулун', 'мувэр'), ('вубанун', 'лимом'), ('вупоболун', 'булуку'),
    ('витупулун', 'мунису'), ('витупулун', 'мибом'), ('бинополун', 'вукубу'),
    ('бинополун', 'вабику'), ('вэмипулун', 'ласипо'),
)


def with_address():
    for call, word in PAIRS:
        obj = 'ви ' + word
        yield 'эмас а пи?', f'{call}, и пи {obj}.', f'{call}, {obj}.'
        yield 'эмас а пи?', f'и пи {obj}, {call}.', f'{obj}, {call}.'


class Nest(DistinctNouns, unittest.TestCase):
    size = 40

    @classmethod
    def setUpClass(cls):
        cls.before = inventory(nest=False)
        cls.after = inventory(petal=False)
        cls.entries = standard.nest()
        cls.names = names_in(cls.after)
        cls.accepted = 1834703

    def test_existing_meanings_and_scope(self):
        old = standard.vocabulary(nest=False)
        self.assertEqual(standard.vocabulary(petal=False), old | self.entries)
        self.assertEqual((len(self.before['words']), len(self.after['words'])), (2068, 2108))
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        prior = {d['d'] for d in self.before['words'].values()}
        for w, (category, ru, en, _) in self.entries.items():
            self.assertNotIn(ru, prior)
            prior.add(ru)
            self.assertEqual(book['words'][w], [ru, category, '', ''])
            self.assertEqual(labels[ru], en)
        glossary = pud_handout.meanings(precision.prepare()[0])
        self.assertTrue(self.entries.keys().isdisjoint(glossary))
        self.assertEqual(standard.reading_scope(glossary, nest=False),
                         standard.reading_scope(glossary, petal=False))

    def test_even_the_regular_forms_are_distinct(self):
        previous = set(trial_lexicon.build()['entries']) | names_in(self.before).keys()
        for word, data in self.before['words'].items():
            previous.update(family(word, data['group']))
        new = {x for w, (category, *_) in self.entries.items() for x in family(w, category)}
        self.assertEqual(len(new), 120)
        self.assertEqual(set(map(heard, new)), new)
        profiles = previous | set(map(heard, previous)) | new
        for word in new:
            self.assertEqual(set(variants(word)) & profiles, {word}, word)
        # Rejected window stem. Even its plural matters after vowel loss.
        self.assertNotIn('полэм', self.entries)
        self.assertEqual(heard('полэваам'), 'полэвам')
        self.assertIn('полэвам', variants('полэмам'))
        self.assertNotIn('полэвам', variants('пананам'))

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

    def test_dialogues(self):
        deck = [(f'эмас а {verb}?', f'и {verb} {word}.', word + '.')
                for verb, words in OBJECTS.items() for word in words.split()]
        self.assertCountEqual([brief[:-1] for _, _, brief in deck], self.entries)
        self.check_replies(deck, (383, 287))
        self.check_replies(list(with_address()), (216, 184))

    def test_bad_pause_or_call(self):
        invalid = ('витупуун, ви мувэр.', 'мувэрлун, ви витупу.', 'витупулун ви мувэр.',
                   'ви мувэр витупулун.', 'витупулун, ви мувэрун.')
        cases = [group('', S + 'эмас а пи?', Q + answer) for answer in invalid]
        for rows, _, _, gain, _ in run(cases):
            self.assertEqual(rows[-1][0], 'outside')
            self.assertEqual(gain, 0)

    def test_lean_address_and_object(self):
        turns = []
        expected = []
        for _, full, brief in with_address():
            for answer in (full, brief):
                turns.append(tokens(answer).split())
                expected.append([tokens(full), tokens(brief)])
        probe = """import Laiu.Nest
open Laiu
def replies := (TURNS : List (List String)).filterMap fun turn => do
  let r ← Cuddly.answer Nest.noun ["эмас","а","пи","?"] turn
  return [String.intercalate " " (r.words false), String.intercalate " " (r.words true)]
#eval [Nest.forms.map (fun w => [w, Morphology.affectionateForm w]), replies]
""".replace('TURNS', json.dumps(turns, ensure_ascii=False))
        check = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
                               cwd=standard.ROOT / 'Lean', input=probe,
                               capture_output=True, encoding='utf-8', timeout=120)
        self.assertEqual(check.returncode, 0, check.stderr + check.stdout[-1100:])
        calls, replies = json.loads(check.stdout)
        self.assertEqual(dict(calls), {w: c for c, (w, *_) in self.names.items() if w in self.entries})
        self.assertEqual(replies, expected)


if __name__ == '__main__':
    unittest.main()
