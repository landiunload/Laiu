"""013 и 038. Сравнение самих разборов, до разрешения предмета в сцене."""
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from expression_persons import CLEAR, PEOPLE, _profile, person_word
from sense_frequency import inventory
from test_input_relations import BUILT, ROOT, run


VERBS = ("пи", "би", "бис", "ко", "мил", "та")
STOCK = inventory()
PLURALS = {w: v["base"] for w, v in STOCK.items() if v.get("op") == "-ам"}
QUALITIES = [w for w, v in STOCK.items() if v["group"] == "Прилагательные"]


def selections(forms):
    for (plural, noun), (who, spoken), verb in product(PLURALS.items(), forms.items(), VERBS):
        yield f"эмас эн {plural} {spoken} {verb}", f"selection {noun} {who} {verb}"


def choices():
    for first, second in permutations(QUALITIES, 2):
        yield f"эмас эн {first} эла {second}", f"choice {first} {second}"


def matrix():
    # The same surface text can occur under several policies. Parse it once.
    rows = dict(choices())
    for forms in (dict(zip(PEOPLE, PEOPLE)), CLEAR):
        rows.update(selections(forms))
    for bad in ("эн пар эла пар", "эн пар эу нар", "эн пар на нар", "эн паар эла нар",
                "эн пар эла авэ", "эн ари а пи", "эн ариам пи", "эн ариам амэ",
                "эн ариам суломэ пи", "эн ариам а авэ", "эн авэ а пи",
                "эн ариам а пи эм", "ариам а пи", "мэн ариам а пи"):
        rows["эмас " + bad] = "-"
    return rows


# Call the two parsers directly. checks/input_syntax.lean normalizes the entire
# question before dispatch, hiding any missing support in selectFrom itself.
LEAN = """
import Laiu.DialogueTrial
open Laiu.DialogueTrial
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let ws := row.trimAscii.toString.splitOn " "
    match choices ws, selectFrom ws with
    | some (a,b), none => IO.println s!"choice {a} {b}"
    | none, some (n,p,v) => IO.println s!"selection {n} {p.word} {v.word}"
    | none, none => IO.println "-"
    | _, _ => throw (IO.userError row)
"""

JS = r"""
global.window = {};
for (const name of ['Атлас/data','Письмо/input_check','Письмо/input_syntax'])
  require('./'+name+'.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock), parse = window.inputSyntax.prepare(stock);
for (const text of require('node:fs').readFileSync(0,'utf8').trimEnd().split(/\r?\n/)) {
  const r = parse(check(text+'?'));
  if (r.status !== 'ok') { console.log('-'); continue; }
  if (r.kind !== 'open' || r.ask.word !== 'эмас') throw Error(text);
  const {restrictor,who,verb} = r.main;
  const [marker,a,link,b] = restrictor.words.map(w => w.word);
  if (marker !== 'эн') throw Error(text);
  if (r.gap === 'selection')
    console.log(r.gap, stock[a].base, stock[who.word].alias ?? who.word, verb.word);
  else if (r.gap === 'choice' && link === 'эла') console.log(r.gap,a,b);
  else throw Error(text);
}
"""


class SelectionWords(unittest.TestCase):
    def test_loss(self):
        self.assertEqual((len(PLURALS), len(PEOPLE), len(VERBS)), (234, 13, 6))
        self.assertEqual(len({_profile(s) for s, _ in choices()}), 132)
        adaptive = {p: person_word(p, loss=True) for p in PEOPLE}
        self.assertEqual(adaptive, CLEAR)
        # A mutually known narrower domain. Only the three second-person
        # readings collide. Keep all other plural pronouns in ordinary form.
        peers = ("ии", "а", "аа", "ааа", "уу", "оо", "ээ", "ила", "инэ")
        mixed = {p: person_word(p, loss=True, alternatives=peers) for p in peers}
        self.assertEqual({p: w for p, w in mixed.items() if p != w}, {"аа": "амэ", "ааа": "авэ"})
        for forms, distinct in ((dict(zip(PEOPLE, PEOPLE)), 9828), (adaptive, 18252), (mixed, 12636)):
            rows = dict(selections(forms))
            self.assertEqual(len(rows), 234 * len(forms) * 6)
            self.assertEqual(len({_profile(s) for s in rows}), distinct)

    def verify(self, cmd, cwd):
        rows = matrix()
        self.assertEqual(len(rows), 26822)
        results = run(cmd, rows, cwd)
        for (text, expected), found in zip(rows.items(), results, strict=True):
            self.assertEqual(found, expected, text)

    def test_js(self):
        self.verify(["node", "-e", JS], ROOT)

    @unittest.skipUnless((BUILT / "DialogueTrial.olean").is_file(), "Сначала lake build Laiu.DialogueTrial")
    def test_direct_lean(self):
        with TemporaryDirectory() as work:
            source = Path(work) / "SelectionWords.lean"
            source.write_text(LEAN, encoding="utf-8")
            self.verify(["lake", "env", "lean", "--run", str(source)], ROOT / "Lean")
