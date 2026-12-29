"""On a walk, the person called Pompom may point to a little pompom."""
from itertools import product
import json
import subprocess
import unittest
from unittest.mock import patch

import precision
import pud_handout
import pud_sounds
import standard
import trial_lexicon
import test_input_reply as replies
from test_core_standard import cuts, heard
from test_cuddly import DistinctNouns, names_in, tokens
from test_everyday import family
from test_experience import Q, S, group, run
from test_strong_forms import variants
from test_together import inventory


OBJECTS = {
    'кэ': ['нупуну', 'понум', 'мэмор', 'бубун', 'рэнун', 'нутуво'],
    'пунар': ['пулипу', 'липипо', 'лутупу', 'лисису', 'литусу', 'ливипу', 'саран'],
    'мэтэл': ['повэм', 'понол', 'пэмом', 'сисопо', 'сибопу', 'савопо'],
    'бэкис': ['лонопу', 'папон', 'лонон', 'лувуку'],
    'пи': ['нэлопо', 'нубупо', 'бапуну', 'ророн', 'ролопу', 'бопулу', 'лубапо', 'сисуну'],
    'би': ['бимипу'],
}


def two_word_seams(old, added):
    # Reverse the search. Each newly ambiguous pair must share its reduced
    # sound with a pair containing at least one newly admitted word.
    before, extra = set(map(heard, old)), set(map(heard, added))

    def splits(s):
        for i in range(1, len(s)):
            if s[:i] in before:
                if s[i:] in before:
                    yield s[:i], s[i:]
                if i > 1 and s[i - 1:] in before:
                    yield s[:i], s[i - 1:]

    for w, x in product(extra, before | extra):
        for a, b in ((w, x), (x, w)):
            sound = heard(a + b)
            if sound in before:
                continue
            pairs = list(splits(sound))
            if len(pairs) == 1:
                c, d = pairs[0]
                if c + d == sound:
                    yield c, d, a, b


class Stroll(DistinctNouns, unittest.TestCase):
    size = 32

    @classmethod
    def setUpClass(cls):
        cls.before = inventory(stroll=False)
        cls.after = inventory()
        cls.entries = standard.stroll()
        cls.names = names_in(cls.after)
        cls.accepted = 1944615

    def test_inventory_and_reading(self):
        old = standard.vocabulary(stroll=False)
        self.assertEqual(standard.vocabulary(), old | self.entries)
        self.assertEqual((len(self.before['words']), len(self.after['words'])), (2136, 2168))
        russian = {d['d'] for d in self.before['words'].values()}
        for idx, previous in [(1, russian), (2, set(self.before['en'].values()))]:
            labels = {row[idx] for row in self.entries.values()}
            self.assertEqual(len(labels), self.size)
            self.assertFalse(labels & previous)
        glossary = pud_handout.meanings(precision.prepare()[0])
        self.assertTrue(self.entries.keys().isdisjoint(glossary))
        self.assertEqual(standard.reading_scope(glossary, stroll=False), standard.reading_scope(glossary))

    def test_stems_plurals_and_calls(self):
        previous = set(trial_lexicon.build()['entries']) | names_in(self.before).keys()
        for word, data in self.before['words'].items():
            previous.update(family(word, data['group']))
        new = {x for w, (category, *_) in self.entries.items() for x in family(w, category)}
        self.assertEqual(len(new), 96)
        self.assertEqual(set(map(heard, new)), new)
        self.assertFalse(new & pud_sounds.avoided())
        profiles = previous | set(map(heard, previous)) | new
        for word in new:
            self.assertEqual(set(variants(word)) & profiles, {word}, word)
        # Rejected snowman: even the existing affectionate form of window
        # would then admit the cut па + нанун, with or without length.
        self.assertNotIn('нанун', self.entries)
        self.assertIn('нэлопо', self.entries)
        self.assertEqual(self.names['пананун'][0], 'панан')
        for loss in (False, True):
            self.assertFalse(cuts(previous | new, {'пананун'}, loss=loss))
            self.assertIn(('па', 'нанун'), cuts(previous | {'нанун'}, {'пананун'}, loss=loss)['пананун'])

    def test_second_word_boundary(self):
        old = self.before['words']
        seams = sorted(set(two_word_seams(old, self.entries)))
        self.assertEqual(len(seams), 48)
        self.assertIn(('бипо', 'нум', 'би', 'понум'), seams)
        # Try the actual spellings, including multiple forms of a single
        # reduced sound. A phonetic match alone is not a second parse.
        spellings = {}
        for word in self.after['words']:
            spellings.setdefault(heard(word), []).append(word)
        cases = []
        frames = [('', '.'), ('и ', '.'), ('а ', ' эм?')]
        for c, d, a, b in seams:
            self.assertEqual(heard(a + b), heard(c + d))
            for start, end in frames:
                for x, y, z, w in product(spellings[c], spellings[d], spellings[a], spellings[b]):
                    for left, right in ((x, y), (z, w)):
                        cases.append([start + left + ' ' + right + end, '', True])
        rows = run(cases)
        self.assertEqual(len(rows), 480)
        for i in range(0, len(rows), 2):
            pair = [r[0][-1][0] for r in rows[i:i + 2]]
            self.assertNotEqual(pair, ['ok', 'ok'], cases[i:i + 2])

    def test_keep_old_topic_and_sight_replies(self):
        old = self.before['words']
        current = self.after['words']
        topics = [('а мо мит мэра куа и.', f'лэм {w} эм?', False)
                  for w, entry in old.items()
                  if entry['group'] == 'Существительные' and w not in replies.TOPICS]
        with patch.object(replies, 'stock', return_value=old):
            sight = list(replies.sight_inventory())
            prior = replies.formal(topics + sight)
        self.assertEqual((len(topics), len(sight)), (737, 930))
        self.assertEqual((sum(map(bool, prior[:737])), sum(map(bool, prior[737:]))), (539, 852))
        with patch.object(replies, 'stock', return_value=current):
            self.assertEqual(replies.formal(topics + sight), prior)
            self.assertEqual([x[0] for x in replies.surface(topics + sight)], prior)
        # «Ри потэм» would make the old question about рипот ambiguous.
        i = topics.index(('а мо мит мэра куа и.', 'лэм рипот эм?', False))
        self.assertEqual(heard('ри' + 'потэм'), heard('рипот' + 'эм'))
        self.assertEqual(prior[i], 'и мит мэра куа а лэм рипот эм?')
        rejected = current | {'потэм': current['повэм']}
        with patch.object(replies, 'stock', return_value=rejected):
            self.assertEqual(replies.formal([topics[i]]), [None])
            self.assertIsNone(replies.surface([topics[i]])[0][0])

    def check_dialogues(self, examples, totals):
        cases, targets = [], []
        for question, full, short in examples:
            for answer in (full, short):
                cases.append(group('', S + question, Q + answer))
                targets.append((full, short, answer == full))
        total = saved = 0
        for (full, short, long), (rows, brief, beats, gain, fee) in zip(targets, run(cases), strict=True):
            self.assertEqual(rows[-1], ['ok', full, None])
            self.assertEqual(brief.splitlines()[-1], Q + short)
            self.assertEqual(fee, 0)
            if long:
                self.assertGreater(gain, 0)
                total += beats
                saved += gain
            else:
                self.assertEqual(gain, 0)
        self.assertEqual((len(cases), total, total - saved), totals)

    def test_everyday_questions(self):
        self.assertCountEqual([w for nouns in OBJECTS.values() for w in nouns], self.entries)
        self.check_dialogues(((f'эмас а {verb}?', f'и {verb} {word}.', word + '.')
                              for verb, nouns in OBJECTS.items() for word in nouns), (64, 311, 230))

    def test_repeated_stem_in_both_roles(self):
        examples, turns, expected = [], [], []
        for word, first in product(self.entries, (True, False)):
            call = word + ('лун' if word[-1] in 'эаиоу' else 'ун')
            full, short = [f'{call}, {line}.' if first else f'{line}, {call}.'
                           for line in ('и пи ви ' + word, 'ви ' + word)]
            examples.append(('эмас а пи?', full, short))
            for line in (full, short):
                turns.append(tokens(line).split())
                expected.append([word, word, tokens(full), tokens(short)])
        self.check_dialogues(examples, (128, 852, 724))
        # Ask Lean to parse the actual words. Also compare the TSV with the
        # compiled inventory, since the TSV is consumed by include_str.
        probe = """import Laiu.Stroll
open Laiu
def replies := (TURNS : List (List String)).filterMap fun turn => do
  let r ← Cuddly.answer Stroll.noun ["эмас","а","пи","?"] turn
  return [r.nameStem, r.object, String.intercalate " " (r.words false), String.intercalate " " (r.words true)]
#eval [Stroll.forms.map (fun w => [w, Morphology.affectionateForm w]), replies]
""".replace('TURNS', json.dumps(turns, ensure_ascii=False))
        check = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
                               cwd=standard.ROOT / 'Lean', input=probe,
                               capture_output=True, encoding='utf-8', timeout=120)
        self.assertEqual(check.returncode, 0, check.stderr + check.stdout[-1100:])
        calls, replies = json.loads(check.stdout)
        self.assertEqual(dict(calls), {w: c for c, (w, *_) in self.names.items() if w in self.entries})
        self.assertEqual(sum(call == root + 'лун' for root, call in calls), 21)
        self.assertEqual(replies, expected)

    def test_ambiguous_role_or_incorrect_name(self):
        invalid = ('папонлун, ви папон.', 'папон, ви папонун.', 'ви папонун, папонун.',
                   'папонун ви папон.', 'ви папон папонун.', 'лубапоун, ви папон.', 'папонун, ви лубаполун.')
        cases = [group('', S + 'эмас а пи?', Q + line) for line in invalid]
        for rows, _, _, gain, _ in run(cases):
            self.assertEqual(rows[-1][0], 'outside')
            self.assertEqual(gain, 0)


if __name__ == '__main__':
    unittest.main()
