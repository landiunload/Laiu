"""Nominal comparison is opt-in. The old fragment keeps its previous readings."""
from collections import Counter
import re
import unittest

from expression_persons import _profile
from sense_frequency import inventory
from test_input_relations import BUILT, ROOT, run

JS = """
global.window = {};
for (const name of ['Атлас/data','Письмо/input_check','Письмо/input_syntax'])
  require('./'+name+'.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock), base = window.inputSyntax.prepare(stock);
const parse = window.inputSyntax.prepareNominalDegree(stock);
for (const line of require('node:fs').readFileSync(0,'utf8').trimEnd().split(/\\r?\\n/)) {
  const tokens = check(line), r = parse(tokens);
  if (!r) {console.log('reject');continue;}
  if (base(tokens).status !== 'outside') throw Error('base overlap ' + line);
  const end = tokens.length - Number(['.','?'].includes(tokens.at(-1).raw));
  let next = 0;
  for (const [label,i,j] of r.parts) {
    if (!label || i !== next || i>j || j>=end) throw Error(line);
    next = j+1;
  }
  if (next !== end || !r.notes.length ||
      r.kind !== (r.reading.at(-1) ? 'question' : 'statement')) throw Error(line);
  console.log(r.reading.join('|'));
}
"""


def matrix():
    stock = inventory()
    roots = [w for w, v in stock.items() if v['group'] == 'Существительные'
             or w in ('савак', 'тусар', 'пэкат')]
    nouns = roots + [w + 'ам' for w in roots]
    adjectives = [w for w, v in stock.items() if v['group'] == 'Прилагательные']
    refs = nouns + [w for w, v in stock.items() if v['theme'] == 'Местоимения'
                    and v['group'] in ('Местоимения', 'Ясные формы')]
    assert (len(nouns), len(adjectives), len(refs)) == (66, 12, 85)
    rows = {}
    for j, a in enumerate(adjectives):
        high = re.sub('[аэиоу]', lambda m: m[0] * 2, a, count=1)
        for k, (prefix, degree) in enumerate([(f'ув {a} эн', 'ув'), (f'ов {a} эн', 'ов'),
                                               (f'нал {a}', 'нал'), (f'{high} ин', 'max')]):
            # Each degree/adjective has all 85 orientations and all 66 subjects.
            for i, ref in enumerate(refs):
                who = nouns[(i + 13 + j) % len(nouns)]
                q = ['', 'эм', 'лам', 'лим'][(i + j + k) % 4]
                text = f'{who} ри {prefix} {ref} {q}'.strip()
                rows[text] = '|'.join([who, degree, a, stock[ref].get('alias', ref), q])
        for i, who in enumerate(nouns):
            for k, site in enumerate(['ти', 'тив', 'там']):
                q = ['', 'эм', 'лам', 'лим'][(i + j + k) % 4]
                rows[f'{who} ри {a} ин {site} {q}'.strip()] = f'{who}|place|{a}|{site}|{q}'
        for tail in [a, high, f'{high} ин', f'{high} ин тив ин там', f'{high} ин сим тив',
                     f'{a} ин ну', f'{a} эн тив', f'{a} ари ин тив', f'ув {a}', f'ов {a} эн',
                     f'ув {a} ин тив', f'ув {high} эн и', f'нал {a} эн и', f'нал {a}',
                     f'нал {a} а эт', f'ув {a} эн тив эм эм', f'{high} ин тив сули']:
            rows['там ри ' + tail] = 'reject'
    for w in stock:
        if w not in nouns:
            rows[f'{w} ри ув пар эн ну'] = 'reject'
        if w not in refs:
            rows[f'ар ри нал пар {w}'] = 'reject'
    return rows


class NominalDegree(unittest.TestCase):
    def test_transfer(self):
        import expr_transfer
        forms = [c.form.removesuffix(".") for c in expr_transfer.cards() if c.sid.startswith("b")]
        expected = ["ти|place|ол|тив|", "ти|max|ол|тив|", "ти|ув|ол|там|", "ти|нал|ол|там|"]
        self.compare_readers(dict(zip(forms, expected, strict=True)))

    def compare_readers(self, rows):
        self.assertEqual(run(['node', '-e', JS], rows, ROOT), list(rows.values()))
        if (BUILT / 'NominalDegreeTrial.olean').is_file():
            observed = run(['lake', 'env', 'lean', '-DwarningAsError=true', '--run',
                            '../checks/input_syntax.lean'], ('% ' + r for r in rows), ROOT / 'Lean')
            for (text, expected), found in zip(rows.items(), observed, strict=True):
                self.assertEqual(found, expected, text)

    def test_loss_of_length_can_change_the_role(self):
        long_form = {e['base']: w for w, e in inventory().items() if e.get('op') == 'долгота'}
        contrasts = {}
        for plain, reading in matrix().items():
            if '|place|' not in reading:
                continue
            who, _, adj, place, q = reading.split('|')
            high = f'{who} ри {long_form[adj]} ин {place} {q}'.strip()
            self.assertNotEqual(plain.replace(' ', ''), high.replace(' ', ''))
            self.assertEqual(_profile(plain), _profile(high))
            contrasts[high] = f'{who}|max|{adj}|{place}|{q}'
        self.assertEqual(len(contrasts), 2376)
        self.compare_readers(contrasts)

    def test_examples(self):
        rows = {
            'Тив ри ув ва эн там.': 'тив|ув|ва|там|',
            'Там ри ов ва эн тив.': 'там|ов|ва|тив|',
            'Там ри нал ва тив.': 'там|нал|ва|тив|',
            'Ну ри сиим ин имэ эм?': 'ну|max|сим|ии|эм',
            'там ри сим ин тив': 'там|place|сим|тив|',
            'там ри сиим ин тив': 'там|max|сим|тив|',
            'там ри сиим ин тив?': 'reject',
            'там ри сиим ин тив эм.': 'reject',
            'там ри сим ин тив. ну ри сим': 'reject',
            'там ри сим ин, тив': 'reject',
            'там ри ув ва эн нумум': 'reject',
            'и ри сим ин тив': 'reject',
        }
        self.assertEqual(run(['node', '-e', JS], rows, ROOT), list(rows.values()))

    def test_crosscheck(self):
        rows = matrix()
        self.assertEqual(Counter(v == 'reject' for v in rows.values()), {False: 6456, True: 1713})
        self.compare_readers(rows)
