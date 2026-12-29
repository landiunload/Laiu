"""One answer, two different ways of asking the question back."""
from itertools import product
import unittest

from test_experience import S, Q, group, run
from test_input_reply import speech


class PassBack(unittest.TestCase):
    def test_change_only_the_subject_or_ask_for_a_new_choice(self):
        cases, expected = [], []
        for v, item, kind in product(
                'ми мил пи би бис мэло ро нэм ву нум'.split(), ('мупу', 'ви пува'), ('same', 'another')):
            polar = kind == 'same'
            opener = f'эмас а {v}?'
            question = f'а {v} {item} эм?' if polar else opener
            brief = 'а эм?' if polar else 'эмас а?'
            answer = 'ли.' if polar else 'нубон.'
            other = 'и ли ' + v + ' ' + item + '.' if polar else 'и ' + v + ' нубон.'
            report = f'и {v} {item}.'
            for phrase, follow in product((report, item + '.'), (question, brief)):
                cases.append(group('', S + opener, Q + phrase + ' ' + follow, S + answer))
                expected.append((report, question, other, Q + item + '. ' + brief))
        parsed = speech([(t, m) for t, _, m in cases])
        for case, (report, question, other, minimal), rows, (_, short, *_) in zip(
                cases, expected, parsed, run(cases), strict=True):
            with self.subTest(case=case[0]):
                self.assertEqual([r[0] for r in rows], ['ok'] * 4)
                self.assertEqual(rows[1][1] or report, report)
                self.assertEqual(rows[1][4], [1, 1])
                self.assertEqual(rows[2][1] or question, question)
                self.assertEqual(rows[3][1], other)
                self.assertEqual(short.splitlines()[1], minimal)

    def test_no_borrowing_after_a_break_or_from_another_pair(self):
        for phrase in ('пува. эмас а?', 'пува. а эм?'):
            opening = S + 'эмас а ми?'
            answer = Q + phrase
            cases = [group('', opening, what, answer) for what in (
                '', 'Rin → Lia: мали.', 'Rin → Mia: эмас а ми?', S + 'эмас а пи?', Q + 'мупу.')]
            cases.extend([group('', Q + 'эмас а пи?', S + '#1 эмас а ми?', answer),
                          group('', opening, 'Lia → Rin: ' + phrase),
                          group('', opening, S + phrase),
                          group('', 'Mia: эмас а ми?', 'Lia: ' + phrase),
                          group('', S + 'эмас а ми? эмас а пи?', answer),
                          group('', S + 'и мит «эмас а ми?».', answer),
                          group('', S + 'эмас а ми лу?', answer),
                          group('', S + 'эмас о ми?', answer),
                          group('', opening, Q + 'пува, малэ. ' + phrase.split('. ')[1]),
                          group('', opening, Q + 'пува. мали. ' + phrase.split('. ')[1])])
            for case, rows in zip(cases, speech([(t, m) for t, _, m in cases]), strict=True):
                self.assertIsNone(rows[-1][1], case)
                self.assertNotEqual(rows[-1][0], 'ok', case)

    def test_outside_the_sweet_shop(self):
        # The two older shortcuts were independently available. Use the
        # shorter applicable version as the comparison in each dialogue.
        deck = [
            ('ро', 'ви вуруку', 'пипу'), ('би', 'мулом мон', 'ла'),
            ('нэм', 'басун', 'вэкэм'), ('ми', 'мунису', 'ли'),
            ('бис', 'нумису', 'бэнупу'), ('пи', 'ви ари', 'ли'),
            ('мил', 'нувэ', 'тив'), ('мэло', 'муром', 'ла')]
        cases, expected = [], []
        for i, (v, item, answer) in enumerate(deck):
            polar = answer in ('ла', 'ли')
            first = 'эмас а ' + v + '?'
            verb = 'и ' + v + ' '
            name = 'арун, ' if i in (0, 3) else ''
            end = ', вимун?' if i in (2, 5) else '?'
            ask = ('а ' + v + ' ' + item + ' эм' if polar else first[:-1]) + end
            again = ('а эм' if polar else 'эмас а') + end
            full = name + verb + item + '. ' + ask
            prior = name + (verb if polar else '') + item + '. ' + (again if polar else ask)
            brief = name + item + '. ' + again
            for line in (full, prior, brief):
                cases.append(group('', S + first, Q + line, S + answer + '.'))
            last = ('и ли ' if answer == 'ли' else 'и ') + v + ' ' + (item if polar else answer) + '.'
            expected.append((name + verb + item + '.', ask, last, Q + brief))
        parsed = speech([(t, m) for t, _, m in cases])
        results = run(cases)
        for i, ((_, short, *_), rows) in enumerate(zip(results, parsed, strict=True)):
            claim, question, last, brief = expected[i // 3]
            self.assertEqual(short.splitlines()[1], brief)
            self.assertEqual(rows[1][1] or claim, claim)
            self.assertEqual(rows[2][1] or question, question)
            self.assertEqual(rows[3][1], last)
        self.assertEqual([sum(s[2] for s in results[i::3]) for i in range(3)], [132, 108, 95])

    def test_three_versions_of_each_recording(self):
        import concise

        cases = []
        for row in concise.mochi():
            claim, question = row['full'].split('. ')
            choice, brief = row['short'].split('. ')
            prior = claim + '. ' + brief if row['mode'] == 'polar' else choice + '. ' + question
            for middle in (row['full'], prior, row['short']):
                cases.append(['\n'.join((row['ask'], middle, row['answer'])), '', True])
        results = run(cases)
        self.assertEqual(len(results), 216)
        for i, (rows, short, *_) in enumerate(results):
            self.assertEqual(rows, results[i - i % 3][0])
            self.assertTrue(all(r[0] == 'ok' for r in rows))
            self.assertEqual(short, cases[i - i % 3 + 2][0])
        self.assertEqual([sum(s[2] for s in results[i::3]) for i in range(3)], [1347, 1092, 963])

    def test_decline_to_change_a_question(self):
        cases = [('эмас а ми?\nи ми ви пува. ' + question,) for question in (
            'а ми пува эм?', 'а ми ви вумипо эм?', 'а пи ви пува эм?', 'а ми лу ви пува эм?',
            'эмас а пи?', 'эмас а ми лу?', 'эмас о ми?')]
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertNotIn(rows[-1][2], ('эмас а?', 'а эм?'), case)

    def test_mismatched_response_stays_unresolved(self):
        cases = [('эмас а ми?\nмупу. ' + tail,) for tail in ('эмас а?\nла.', 'а эм?\nпува.')]
        for rows in speech(cases):
            self.assertEqual(rows[2][0], 'ok')
            self.assertEqual(rows[3][:2], ['context', None])
