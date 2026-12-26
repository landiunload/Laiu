"""Contrast personal degrees, route choice and five roles in a relative clause."""
from collections import Counter
from itertools import product
import subprocess
import unittest

from sense_frequency import inventory
from preference_grammar import ROOT

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu"
JS = """
global.window = {};
for (const name of ['Атлас/data','Письмо/input_check','Письмо/input_relations']) require('./'+name+'.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const parse = window.inputRelations.prepare(stock);
const lines = require('node:fs').readFileSync(0,'utf8').trimEnd().split(/\\r?\\n/);
for (const line of lines) {
  const tokens = check(line), r = parse(tokens);
  if (!r) {console.log('reject');continue;}
  if (!r.notes.length || !r.parts.length || r.parts.some(([tag,i,j]) =>
    !tag || i<0 || j<i || !tokens[j]?.word)) throw Error(line);
  console.log([r.kind,...r.reading].join('|'));
}
"""


def pairs():
    stock = inventory()
    persons = [w for w, v in stock.items() if v.get("theme") == "Местоимения"
               and v["group"] in ("Местоимения", "Ясные формы")]
    assert len(persons) == 19
    for a, b, d in product(persons, persons, ["ув", "ов", "нал"]):
        yield f"{a} ри {d} лик " + ("" if d == "нал" else "эн ") + b
    for w in stock:
        yield f"а ри ов {w} эн имэ."
        yield f"ир тэ тэр би лу {w} эт ру лэ"
        yield f"ор тэ авэ му {w} куа тэр эт"
        yield f"ур тэ {w} мил лэ тэр эт ки"
    for p, q, r, link in product(
            ["там", "ти", "тив"], ["там", "ти", "тив"], ["", "ти", "там", "тив"], ["эу", "эла", "на"]):
        yield f"куа {p} {link} куа {q}" + (f" {link} куа {r}." if r else "")
    for who, tense, prep, main in product(persons, ["", " ло", " лэ", " лу"],
                                         ["ин", "куа", "эн"], ["", " роки лу"]):
        yield f"ир тэ {who} ки{tense} {prep} тэр эт{main}"


def run(cmd, rows, cwd):
    result = subprocess.run(cmd, input="\n".join(rows) + "\n", capture_output=True,
                            encoding="utf-8", timeout=120, cwd=cwd)
    if result.returncode:
        raise AssertionError((result.stdout + result.stderr)[:1200])
    return result.stdout.splitlines()


class Relations(unittest.TestCase):
    def test_contrasts(self):
        rows = {
            "куа тив эу куа там": "group|эу|тив|там|0111",
            "куа тив эла куа там.": "group|эла|тив|там|0110",
            "куа тив эла куа там эла куа ти": "group|эла|тив|там|ти|01101000",
            "И ри ув лик эн а.": "statement|и|ув|лик|а",
            "И ри нал лик авэ": "statement|и|нал|лик|ааа",
            "ир тэ тэр пи ло ну эт ки лу": "statement|subject|ир тэ тэр пи ло ну эт ки лу",
            "ир тэ а пи ло тэр эт ки лу": "statement|object|ир тэ а пи ло тэр эт ки лу",
            "ир тэ и му ил куа тэр эт": "group|recipient|ир тэ и му ил куа тэр эт",
            "там тэ  омэ ру ин тэр эт": "group|location|там тэ оо ру ин тэр эт",
            "ир тэ омэ ру куа тэр эт": "group|direction|ир тэ оо ру куа тэр эт",
        }
        for bad in ["куа тив эла там", "куа тив эла куа тив", "куа тив эу куа там эла куа ти",
                    "и ри ув лик а", "и ри ов лик эн", "и ри нал лик эн а", "и ри ов лик эн а?",
                    "тэр пи ну", "ир тэ а пи ну эт", "ир тэ а пи тэр ки лу",
                    "ир тэ и му ил тэр эт", "ир тэ а му ил ин тэр эт", "ир тэ тэр пи тэр эт",
                    "ир тэ тэр пи ну эт эт", "ир тэ и ки ин тэр эт ки. лу", "ир тэ и пи тэр эт ки лу?"]:
            rows[bad] = "reject"
        self.assertEqual(run(["node", "-e", JS], rows, ROOT), list(rows.values()))

    @unittest.skipUnless((BUILT / "ReferenceReview.olean").is_file(), "Build Lean first")
    def test_crosscheck(self):
        rows = list(pairs())
        expected = run(["lake", "env", "lean", "--run", "../checks/input_relations.lean"],
                       rows, ROOT / "Lean")
        actual = run(["node", "-e", JS], rows, ROOT)
        for text, found, lean in zip(rows, actual, expected, strict=True):
            self.assertEqual(found, lean, text)
        self.assertEqual(Counter(a.split("|")[0] for a in actual),
                         {"reject": 3459, "statement": 1299, "group": 209})


if __name__ == "__main__":
    unittest.main()
