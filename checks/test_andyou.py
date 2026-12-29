"""An invitation to share a feeling stays inside the first speaker's turn."""
import unittest
from itertools import product

import concise
from test_experience import S, Q, group, run
from test_input_reply import speech


class AskBack(unittest.TestCase):
    def test_previous_compact_question_and_full_exchange(self):
        cases, expected = [], []
        for scene in concise.rain():
            prompt, question = scene['full'].split('. ')
            predicate = prompt[2:]
            omitted = question.replace('а ' + predicate, predicate, 1)
            for form in (scene['full'], prompt + '. ' + omitted, scene['short']):
                cases.append([form + '\n' + scene['answer'], '', True])
                denial = 'ли ' if scene['answer'] == 'ли.' else ''
                expected.append((scene['short'] + '\n' + scene['answer'], 'и ' + denial + predicate + '.'))
        results = run(cases)
        self.assertEqual(len(results), 144)
        for (res, short, *_), (want, meaning) in zip(results, expected, strict=True):
            self.assertEqual(res[-1], ['ok', meaning, None])
            self.assertEqual(short, want)
        self.assertEqual([sum(r[2] for r in results[k::3]) for k in range(3)], [716, 668, 518])

    def test_polar_answers_belong_to_listener(self):
        cases, expected = [], []
        for tail, frame, answer in product(
                ('мил нувэ', 'пи ви вумипо', 'би нупан', 'ми но', 'бис муром', 'ри вэн'),
                ('{}?', 'арун, {}?', '{}, вумиполун?'), ('ла.', 'ли, вимун.')):
            lead = S + 'и ' + tail + '. '
            full = frame.format('а ' + tail + ' эм')
            short = frame.format('а эм')
            restored = 'и ' + tail + '.' if answer == 'ла.' else 'и ли ' + tail + ', вимун.'
            for question in (full, short):
                cases.append(group('', lead + question, Q + answer))
                expected.append((full, short, restored))
        traces = speech([(t, m) for t, _, m in cases])
        for case, (full, short, restored), rows, (result, brief, *_) in zip(
                cases, expected, traces, run(cases), strict=True):
            with self.subTest(case=case[0]):
                self.assertEqual(rows[1][3], 'question')
                self.assertEqual(rows[1][1] or full, full)
                self.assertTrue(brief.splitlines()[0].endswith('. ' + short), brief)
                self.assertEqual(result[-1], ['ok', restored, None])

    def test_no_guessing(self):
        cases = [(S + line + ' а эм?', 'group') for line in (
            'и мил а.', 'и мил о.', 'а мил ну.', 'и мил сула.', 'и ли мил ну.', 'и пи лу ну.',
            'и мил ну эм?', 'и мил ну!', 'и мил ну. и мил ар.', 'и пи ну на ар.',
            'и ми мэли вумипо.', 'и ми ир.', 'и мэсо мил ну.', 'и ми нэпу, малэ.',
            'и пи тэ а мил ну эт.', 'и мил ну, вумиполун, малу.', 'и мит «и мил ну».')]
        cases += [('и мил ну. а эм?', False), ('и мил ну.\nа эм?', True),
                  (S + 'и мил ну.\n' + S + 'а эм?', 'group'),
                  ('Mia: и мил ну. а эм?', 'group'), ('и мил ну. а?',),
                  ('и мил ну. а эм, малэ?',), ('и мил ну. а эм? и мил ар.',)]
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertFalse(any(r[1] and r[1].startswith('а ') and ' эм?' in r[1] for r in rows), case)

    def test_missed_break_does_not_create_a_reading(self):
        from test_core_standard import heard
        for line in ('а э эм', 'аа эм', 'ааа эм'):
            self.assertEqual(heard(line.replace(' ', '')), heard('аэм'))
        cases = [('и мил нувэ. ' + words + '?\nла.',)
                 for words in ('а э эм', 'аа эм', 'ааа эм', 'аэм', 'а эмас', 'и эм', 'эм')]
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertFalse(any(r[1] and 'мил нувэ' in r[1] for r in rows), case)

    def test_keep_the_changed_word(self):
        cases = [('и пи ви санису. а ' + tail + ' эм?',) for tail in
                 ('пи санису', 'пи ви вимуку', 'пи мулом санису', 'мил ви санису', 'пи лу ви санису')]
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertNotEqual(rows[-1][2], 'а эм?', case)


class TwoQuestions(unittest.TestCase):
    def test_do_not_guess_which_noun_slot(self):
        prefix = S + 'эмас а пи?\n' + S + 'эмас а ми?\n' + Q
        answers = ('нэпу.', 'нэпу, малэ.', 'арун, нэпу.', 'ви пува, арилун.')
        cases = [(prefix + reply, 'group') for reply in answers + (
            'и ми нэпу.', 'и ми нэпу, малэ.', '#1 нэпу.', '#2 нэпу.')]
        traces = speech(cases)
        for reply, rows in zip(answers, traces):
            self.assertEqual(rows[-1][:3], ['context', None, None], reply)
            self.assertIsNone(rows[-1][-1])
        for rows in traces[4:6]:
            self.assertEqual(rows[-1][:3], ['ok', None, None])
        for n, rows, answer in zip((1, 2), traces[6:], ('и пи нэпу.', 'и ми нэпу.'), strict=True):
            self.assertEqual(rows[-1][:2], ['ok', answer])
            self.assertEqual(rows[-1][-1], [n, 1])

    def test_questions_of_another_kind_do_not_answer_the_first(self):
        cases = []
        for first, middle, last, reply in (
                ('эмас а пи?', 'ми ки эм?', 'эмас а ми?', 'нэпу.'),
                ('ми но эм?', 'эмас а ми?', 'ми ки эм?', 'ла.')):
            cases.append(('\n'.join((S + first, S + middle, S + last, Q + reply)), 'group'))
        for rows in speech(cases):
            self.assertEqual(rows[-1][:3], ['context', None, None])

    def test_scene_and_partner_change(self):
        cases = [(S + 'эмас а пи?\n' + between + S + 'эмас а ми?\n' + Q + 'нэпу.', 'group')
                 for between in ('\n', Q+'ар.\n', 'Rin → Lia: эмас а пи?\n')]
        for rows in speech(cases):
            self.assertEqual(rows[-1][1], 'и ми нэпу.')
