"""Cross-check Lia's short answers with the independent course dialogue reader."""
import json
from pathlib import Path
import subprocess
import unittest

import test_input_talk

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = """
globalThis.window = {};
require('./checks/week_pal.js');
const pal = window.LaiuPal;
const input = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
console.log(JSON.stringify({clips:pal.clips,answers:input.map(([q,r]) => pal.reply(q,r))}));
"""


def evaluate(cases):
    output = subprocess.run(["node", "-e", SCRIPT], input=json.dumps(cases),
                            cwd=ROOT, timeout=15, encoding="utf-8", capture_output=True)
    if output.returncode:
        raise AssertionError(output.stderr)
    return json.loads(output.stdout)


class TestLia(unittest.TestCase):
    def test_complete_repertoire_with_course_parser(self):
        pairs = []
        for place in ('тив', 'там', 'или'):
            for lead in ('', 'куа ', 'и ки лу куа ', 'мали, ', 'мали, и ки лу куа '):
                pairs.append(('мали, эмкуа ки лу?', lead + place))
        for q, action in [('эмлу ила ки лу?', 'ила ки'), ('эмлу а роки лу?', 'и роки')]:
            for t in ('лулу', 'нуу'):
                pairs.extend((q, a) for a in (t, action + ' лу ' + t, t + ' ' + action + ' лу'))
            pairs.extend([(q, action + ' лулу'), (q, 'лулу ' + action)])
        for day in ('тумлэ', 'тумлу'):
            pairs.extend([('эмлу а роки лу?', day), ('эмлу а роки лу?', day + ' и роки лу')])
        for question, actor, verb in [('и тал ки лан а эм?', 'а', 'тал ки лан и'),
                                      ('а роки лу эм?', 'и', 'роки лу'),
                                      ('а ми ил эм?', 'и', 'ми ил')]:
            for sign, neg in [('ла', ''), ('ли', 'ли ')]:
                full = actor + ' ' + neg + verb
                pairs.append((question, sign + ', ' + full))
                for answer in (sign, full):
                    pairs.extend([(question, answer), (question, answer + ', малу')])
                    if sign == 'ла':
                        pairs.append((question, answer + ', малэ'))
        pairs.extend([('и тал ки лан а эм?', 'ила мо ки'), ('и тал ки лан а эм?', 'ла, ила мо ки'),
                      ('а ми ил эм?', 'малу, и ли ми ил')])
        results = evaluate(pairs)['answers']
        readings = test_input_talk.browser([[q + '\n' + a + '.'] for q, a in pairs])
        self.assertEqual(len(set(pairs)), 74)
        for pair, answer, (status, full, *_) in zip(pairs, results, readings, strict=True):
            self.assertIsNotNone(answer, pair)
            self.assertEqual(status, 'ok', pair)
            if full:
                self.assertEqual(answer['expanded'], full, pair)

    def test_expanded_turns(self):
        cases = {
            'мали, эмкуа ки лу?': ['тив', 'там', 'или', 'куа тив', 'мали, или'],
            'и тал ки лан а эм?': ['ла', 'ли', 'ла, малэ', 'ли, малу'],
            'а роки лу эм?': ['ла', 'ли'],
            'эмлу ила ки лу?': ['нуу', 'лулу'],
            'эмлу а роки лу?': ['нуу', 'лулу', 'тумлэ', 'тумлу'],
            'а ми ил эм?': ['ла', 'ли', 'ла, малэ', 'ли, малу', 'ла, малу'],
        }
        pairs = [(q, answer) for q, answers in cases.items() for answer in answers]
        expected = test_input_talk.browser([[q + '\n' + a + '.'] for q, a in pairs])
        actual = evaluate(pairs)
        self.assertEqual(set(actual['clips']), set(cases) | {
            'и му лу ил куа а.', 'малу.', 'малэ, мо ролу мит то.'})
        for case, (status, full, *_), result in zip(pairs, expected, actual['answers'], strict=True):
            self.assertEqual(status, 'ok', case)
            self.assertTrue(full, case)
            self.assertEqual(result['expanded'], full, case)
        long_forms = [(q, row[1]) for (q, _), row in zip(pairs, expected)]
        self.assertEqual(evaluate(long_forms)['answers'], actual['answers'])

    def test_no_guessing_or_silent_switch_of_roles(self):
        cases = {
            'мали, эмкуа ки лу?': ['ин тив', 'эн тив', 'и ки ло куа тив', 'ли', 'тив или', 'тив?',
                                   'мали, куа тив', 'мали, куа там', 'мали, куа или'],
            'и тал ки лан а эм?': ['и тал ки лан а', 'ли, ила мо ки', 'ла, а ли тал ки лан и'],
            'а роки лу эм?': ['и роки ло', 'а роки лу', 'лаа', 'ла ли', 'ла?', 'ила роки лу'],
            'эмлу ила ки лу?': ['ну', 'и роки лу нуу', 'ила ки ло нуу', 'ла', 'тумлу'],
            'эмлу а роки лу?': ['ну', 'ии роки лу нуу', 'ила ки лу нуу', 'лул', 'тумло'],
            'а ми ил эм?': ['ила ми ил', 'ли, и ми ил', 'ла, и ли ми ил', 'и ми нар ил',
                           'и ми нэпу', 'ли,', 'ла. ли.', 'ла' + ' ' * 128],
        }
        pairs = [(q, r) for q, replies in cases.items() for r in replies]
        self.assertEqual(evaluate(pairs)['answers'], [None] * len(pairs))
