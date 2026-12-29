"""An adjacent speaker shares a predicate, never the first speaker's name or role."""
from itertools import product
import unittest

import concise
from test_experience import S, Q, group, run


class Share(unittest.TestCase):
    def test_each_recording(self):
        deck = list(concise.shore())
        self.assertEqual(len(set(concise.shore_audio())), 48)
        cases = [[s['ask']+'\n'+s[k], '', True] for s in deck for k in ('full', 'short')]
        for case, (rows, actual, *_), s in zip(cases, run(cases), (s for s in deck for _ in range(2)), strict=True):
            with self.subTest(case=case):
                self.assertEqual(rows[-1], ['ok', s['full'], None])
                self.assertEqual(actual, s['ask']+'\n'+s['short'])
                self.assertLess(s['costs'][1], s['costs'][0])

    def test_interchangeable_roles_and_no_leakage(self):
        replies = ('{}.', 'вимун, {}.', '{}, вумиполун.')
        cases, expected = [], []
        for prior, answer, tail in product(replies, replies, (
                'ми но', 'ми ки', 'пи вимуку', 'мил нувэ', 'бис биром',
                'ми мулом пува', 'ри вэн', 'ри мабан', 'ри мэнат')):
            question = S + prior.format('и ' + tail)
            short = answer.format('мэсо')
            full = answer.format('и мэсо ' + tail)
            for part in (full, short):
                cases.append(group('', question, Q + part))
                expected.append((full, short))
        for case, (rows, actual, *_), (full, brief) in zip(cases, run(cases), expected, strict=True):
            with self.subTest(case=case):
                self.assertEqual(rows[-1], ['ok', full, None])
                self.assertEqual(actual.splitlines()[-1], Q + brief)

    def test_never_choose_a_speaker_or_change_the_meaning(self):
        cases = [group('', S + first, Q + 'мэсо.') for first in (
            'и мил а.', 'а мил ну.', 'и мил о.', 'и мил сула.', 'и ли мил ну.', 'и пи лу ну.',
            'и пи ло ну.', 'и мил ну эм?', 'и мил ну!', 'и мил ну. и мил ар.',
            'и пи ну на ар.', 'и ми мэли вумипо.', 'и ми ир.', 'и мэсо мил ну.',
            'и ми нэпу, малэ.', 'и пи тэ а мил ну эт.', 'и мил ну, вумиполун, малу.')]
        base = S + 'и мил ну.'
        cases.extend([group('', base, '', Q+'мэсо.'), group('', base, S+'мэсо.'),
                      group('', base, 'Rin → Lia: мэсо.'), group('', base, 'Lia → Rin: мэсо.'),
                      group('', base, 'Rin → Dao: и мил ар.', Q+'мэсо.'),
                      group('', base, Q+'и мэсо.'), group('', base, Q+'мэс о.'),
                      group('', base, Q+'имэ со.'), group('', base, Q+'мэсо?'),
                      group('', base, Q+'мэсо, малэ.'), group('', base, Q+'вимун, мэсо, арун.'),
                      group('', base, Q+'мэсо.', S+'мэсо.')])
        for case, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertNotIn('и мэсо ', rows[-1][1], case)

    def test_keep_explicit_contrasts(self):
        cases = [group('', S+'и пи ви санису.', Q+'и мэсо '+tail+'.')
                 for tail in ('пи санису', 'пи ви вимуку', 'пи мулом санису', 'мил ви санису')]
        for case, (rows, short, *_) in zip(cases, run(cases), strict=True):
            self.assertEqual(rows[-1][0], 'ok', case)
            self.assertEqual(short, case[0])


if __name__ == '__main__':
    unittest.main()
