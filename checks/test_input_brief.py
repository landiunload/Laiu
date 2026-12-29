"""Recognise closed short forms on the actual tokens produced by inputCheck."""
from itertools import product
import json
from pathlib import Path
import subprocess
import unittest

from expression_persons import CLEAR

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu"
SCRIPT = """
globalThis.window = {};
for (const path of ['Атлас/data','Письмо/short_seams','Письмо/input_check','Письмо/input_brief'])
  require('./'+path+'.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const brief = window.inputBrief.prepare(stock);
const labels = window.inputBrief.labels;
const cases = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
const results = cases.map(([text, single, same]) => {
  const tokens = check(text);
  const old = JSON.stringify(tokens);
  const parsed = brief(tokens, single);
  if (parsed) {
    for (const [label,i,j] of parsed.parts)
      if (!labels[label] || i < 0 || j < i || j >= tokens.length) throw Error(text);
    if (!parsed.notes.every(n => labels[n])) throw Error('Untranslated note ' + text);
    if (JSON.stringify(parsed.grammar) !== JSON.stringify(tokens.flatMap((t,i) => t.error ? [i] : [])))
      throw Error('Unverified unknown words in ' + text);
  }
  const choices = brief.suggestions(tokens, same);
  if (JSON.stringify(tokens) !== old) throw Error('Changed input ' + text);
  return [parsed,choices];
});
process.stdout.write(JSON.stringify(results));
"""


def run(cases):
    out = subprocess.run(["node", "-e", SCRIPT], cwd=ROOT, timeout=30, check=True,
                         input=json.dumps(cases, ensure_ascii=False),
                         stdout=subprocess.PIPE, encoding="utf-8")
    return json.loads(out.stdout)


def lean_readings(forms):
    # Pass a single string to the elaborator rather than a large term of
    # list constructors. The compiled readers parse each short form afresh.
    source = r"""
import Laiu.GoalQuestions
import Laiu.SerialObject
import Laiu.InsidePlace
import Laiu.MutualActions
open Laiu
def restore (words : List String) : Option (List String) :=
  if words.getLast? |>.any (fun w => ["эм","лим","лам"].contains w) then
    (GoalQuestions.ask (some .one) words).map (·.render)
  else if words.contains "," then (ClauseLink.parse true words).map (·.render false)
  else if words.length == 2 then (InsidePlace.read true words).map (·.words)
  else
    let candidates := [(ActionPair.read words).map (Coordination.renderIndependent .all),
      (SerialObject.read words).map (·.render false), (MutualActions.read words).map (·.full)]
    match candidates.filterMap id with
    | [reading] => some reading
    | _ => none
#eval do
  for line in (__INPUT__ : String).splitOn "\n" do
    IO.println (String.intercalate " " ((restore (line.splitOn " ")).getD ["-"]))
"""
    encoded = json.dumps("\n".join(s.replace(",", " ,") for s in forms), ensure_ascii=False)
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=LEAN,
                          input=source.replace("__INPUT__", encoded), encoding="utf-8",
                          capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError(proc.stdout + proc.stderr)
    return [line.replace(" ,", ",") if line != "-" else None for line in proc.stdout.splitlines()]


class Brief(unittest.TestCase):
    def test_read(self):
        forms = [
            ("Ир нонив", "ир ин ноив", "group", [1]),
            ("ил вунив.", "ил ин вуив.", "group", [1]),
            ("ир конив", "ир ин коив", "group", [1]),
            ("и ли нум ил, ран ли сум ил.", "и ли нум ил, риа и ли сум ил.", "statement", [5]),
            ("и ки, нат у ли ки.", "и ки, эна у ли ки.", "statement", [3]),
            ("ила ки роки.", "ила ки на роки.", "statement", []),
            ("и ки ло ка роки лу", "и ки ло ка на роки лу", "statement", []),
            ("и кэ ло ил ки лу.", "и кэ ло ил на и ки лу.", "statement", []),
            ("и кэ ил нум ил", "и кэ ил на и нум ил", "statement", []),
            ("ки ло ка тив эм?", "а ки ло ка куа тив эм?", "question", []),
        ]
        for (text, full, kind, unknown), (read, _) in zip(forms, run([
                [row[0], row[2] == "question"] for row in forms]), strict=True):
            self.assertIsNotNone(read, text)
            self.assertEqual((read["restored"], read["kind"], read["grammar"]), (full, kind, unknown))

    def test_refusals(self):
        bad = ["ир пинив", "ир ноив", "ир кэнив", "ир нонивам", "ир нонив эм?", "ир нонив ну",
               "со конив", "ти вунив", "иру нонив", "мон нонив", "мэли нонив", "и нонив",
               "и ки, нат о ли ки", "и ки, ран но", "и ки, нат ли ки", "и ки ран ли ки",
               "и ки, ран у пи ну", "и ки, ран ли ки эм?", "ии ки, ран ли ки",
               "и ки, нат у ли ки, нат у ки.", "и ки, ран ли абба", "и ки, ран ли ки?",
               "и ки ру", "и ру ки", "и ки ки", "и ки ли роки", "и ли ки роки",
               "и ки роки ру", "и ми ки", "и кэ ил ли ки", "и пи ир ки", "и кэ ил кэ ну",
               "и ки ло ка роки лу эм?", "и кэ ир ин там ки", "и кэ ил эу ки",
               "ки ти эм?", "ки ло ка тив?", "ки ло ка тив эм.", "ки ин там тив эм?"]
        results = run([[text, True] for text in bad] + [["ки ло ка тив эм?", False]])
        for text, (read, _) in zip(bad + ["No addressee"], results, strict=True):
            self.assertIsNone(read, text)

    def test_core_matrices(self):
        people = list(CLEAR.values())
        cases = []
        # The four source families are those of LaiyaAudit. Each generated
        # contraction must restore its own exact input.
        for p, q, first, second in product(people, people,
                ("кэ ил", "нум ло ил", "ву ну", "ко ло там", "пи ир", "ли кэ ил"),
                ("ки", "роки лу", "нум ил", "кэ ил", "ли пи ну")):
            cases.append([f"{p} {first} на {q} {second}", False, True])
        for p, q, link, first, second in product(people, people, ("риа", "эна"),
                ("ки лу", "ли пи ло ну"), ("ли ки", "пи ло ну", "но лу")):
            cases.append([f"{p} {first}, {link} {q} {second}", False, True])
        moves = ("ки", "ру", "роки")
        times = ("", "ло", "лэ", "лу")
        for a, b, t, u, phase, left, right, result in product(
                moves, moves, times, times, ("", "тиа", "нэо"), ("", "ли"), ("", "ли"), ("", "ка")):
            text = " ".join(filter(None, ("и", left, a, t, result, "на", right, phase, b, u)))
            cases.append([text, False, False])
        from sense_frequency import inventory
        stock = inventory()
        roots = {item["base"] for item in stock.values() if item.get("op") == "-ун"}
        for noun, verb in product(sorted(roots), (w for w in stock if stock[w]["group"] == "Глаголы")):
            cases.extend([[f"{noun}{ending} ин {verb}ив", False, False] for ending in ("", "ам")])
        counts = {}
        shorts = {}
        for (text, *_), (_, choices) in zip(cases, run(cases), strict=True):
            for choice in choices:
                self.assertGreater(choice["saved"], 0)
                family = choice["family"]
                counts[family] = counts.get(family, 0) + 1
                short = " ".join(choice["short"]).replace(" ,", ",")
                self.assertNotIn(short, shorts)
                shorts[short] = text
        self.assertEqual(counts, {"serial": 156, "cause": 52, "contrast": 234,
                                  "motion": 372, "place": 178})
        for (text, full), (read, _) in zip(shorts.items(), run([[s] for s in shorts]), strict=True):
            self.assertEqual(read["restored"], full, text)
        self.assertEqual(run([["и кэ ил на и нум ил", False, False]])[0][1], [])

    @unittest.skipUnless(all((BUILT / f"{m}.olean").exists() for m in
                             ("InsidePlace", "SerialObject", "GoalQuestions", "MutualActions")), "Build Lean first")
    def test_lean_readers(self):
        samples = ["ир нонив", "ил вунив", "ир конив", "со конив", "ти вунив", "иру нонив",
                   "и ли нум ил, ран ли сум ил", "и ки, ран но", "и ки, нат о ли ки",
                   "и ки, нат у ли ки", "и ки, нат ли ки", "и ки, ран у пи ну",
                   "и кэ ил нум ил", "и пи ир ки", "и кэ ил ли ки", "и кэ ло ил ки лу"]
        for v, time, place, marker in product(("ки", "ру", "роки"), ("", "ло ка", "лу"),
                                              ("ти", "тив", "там"), ("эм", "лам", "лим")):
            samples.append(" ".join(filter(None, (v, time, place, marker))))
        for a, b, t, u in product(("ки", "ру", "роки"), ("ки", "ру", "роки"),
                                  ("", "ло", "лэ", "лу"), ("", "ло", "лэ", "лу")):
            samples.append(" ".join(filter(None, ("и", a, t, b, u))))
        rows = run([[s, True] for s in samples])
        for text, expected, (read, _) in zip(samples, lean_readings(samples), rows, strict=True):
            self.assertEqual(read and read["restored"], expected, text)


if __name__ == "__main__":
    unittest.main()
