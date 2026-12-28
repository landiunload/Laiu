"""A courteous reply keeps the drink, addressee, tone and decision."""
from itertools import product
import unittest

import concise
from test_experience import S, Q, group, run


class Tea(unittest.TestCase):
    def test_every_serving(self):
        deck = list(concise.picnic())
        self.assertEqual(len({(s['name'], s['item'], s['intent']) for s in deck}), 54)
        self.assertEqual(len(set(concise.picnic_audio())), 108)
        cases = [[s['ask']+'\n'+s[key], '', True] for s in deck for key in ('full', 'short')]
        for case, (rows, actual, *_), s in zip(cases, run(cases), (s for s in deck for _ in range(2)), strict=True):
            with self.subTest(case=case):
                self.assertEqual(rows[-1], ['ok', s['full'], None])
                self.assertEqual(actual, s['ask']+'\n'+s['short'])
                self.assertLess(s['costs'][1], s['costs'][0])

    def test_choice_offer_and_refusal(self):
        cases, expected = [], []
        for what, name, call in product(('нэпу', 'ил', 'пува', 'мупу', 'ви пува', 'мулом пува'),
                                       ('', 'арун, '), ('', 'пипулун, ')):
            for ask, answer, brief in (
                ('эмас а ми?', f'и ми {what}, малэ.', f'{what}, малэ.'),
                (f'ми {what} эм?', f'и ми {what}, малэ.', 'ла, малэ.'),
                (f'ми {what} эм?', f'и ли ми {what}, малу.', 'ли, малу.'),
            ):
                full = name + ask + '\n' + call + answer
                short = name + ask + '\n' + call + brief
                cases.extend([[full, '', True], [short, '', True]])
                expected.extend([(short, call+answer)]*2)
        for case, (short, full), (rows, actual, *_) in zip(cases, expected, run(cases), strict=True):
            with self.subTest(case=case[0]):
                self.assertEqual(rows[-1], ['ok', full, None])
                self.assertEqual(actual, short)

    def test_address_and_courtesy_are_both_audible(self):
        cases, expected = [], []
        for (start, marker, explicit), last in product((
                ('ла', 'малэ', 'и ми нэпу'), ('ли', 'малу', 'и ли ми нэпу'),
                ('нэпу', 'малэ', 'и ми нэпу')), (True, False)):
            ask = 'эмас а ми?' if start == 'нэпу' else 'ми нэпу эм?'
            tail = (f', {marker}, пипулун.' if last else f', пипулун, {marker}.')
            for initial in (start, explicit):
                cases.append([ask + '\n' + initial + tail, '', True])
                expected.append((ask + '\n' + start + tail, explicit + tail))
        for case, (short, full), (rows, actual, *_) in zip(cases, expected, run(cases), strict=True):
            with self.subTest(case=case):
                self.assertEqual(rows[-1], ['ok', full, None])
                self.assertEqual(actual, short)
        for ending in ('малэ, малу', 'пипулун, арун', 'малэ, пипулун, малу'):
            question = group('', S+'ми нэпу эм?', Q+f'ла, {ending}.')
            self.assertNotIn('и ми нэпу', run([question])[0][0][-1][1])

    def test_no_invented_preference(self):
        unknown = [
            group('', S+'эмас а ми?', Q+'пипулун, малэ.'),
            group('', S+'эмас а ми?', Q+'мэли ир, малэ.'),
            group('', S+'эмас а ми?', Q+'мэли вумипо, малэ.'),
            group('', S+'эмас а ми?', Q+'ир, малэ.'),
            group('', S+'эмас а ми?', Q+'мэли ир, малу.'),
            group('', S+'эмас а ми?', Q+'ла, малэ.'),
            group('', S+'эмас а ми?', Q+'ли, малу.'),
            group('', S+'эмас а ми?', Q+'нэпу малэ.'),
            group('', S+'эмас а ми?', 'Lia → Rin: нэпу, малэ.'),
            group('', S+'эмас а ми?', Q+'нэпу, малэ?'),
            group('', S+'эмас а ми? эмас а пи?', Q+'нэпу, малэ.'),
            group('', S+'эмас а ми?', '', Q+'нэпу, малэ.'),
            group('', S+'ми нэпу эм?', Q+'мупу, малэ.'),
        ]
        for case, (rows, *_) in zip(unknown, run(unknown), strict=True):
            self.assertNotIn('и ми', rows[-1][1], case)
            self.assertNotIn('и ли ми', rows[-1][1], case)

    def test_never_replace_a_different_offer(self):
        forms = [
            ('ми нэпу эм?', 'и ми мупу, малэ.'),
            ('ми ви пува эм?', 'и ми пува, малэ.'),
            ('а ли ми нэпу эм?', 'и ми нэпу, малэ.'),
            ('ми нэпу эм?', 'и ми нэпу.'),
            ('ми нэпу эм?', 'и ми нэпу, малу.'),
            ('ми нэпу эм?', 'и ли ми нэпу, малэ.'),
            ('ми нэпу эм?', 'о ми нэпу, малэ.'),
            ('ми нэпу эм?', 'и ми лу нэпу, малэ.'),
        ]
        cases = [[q+'\n'+a, '', True] for q, a in forms]
        for case, (_, short, *_) in zip(cases, run(cases), strict=True):
            self.assertEqual(short.splitlines()[-1], case[0].splitlines()[-1], case)


if __name__ == '__main__':
    unittest.main()
