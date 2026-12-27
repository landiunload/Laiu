"""Read the printed examples and new combinations through the public tokenizer."""
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
TIMES = {"Действие в прошлом": "ло", "Действие в настоящем": "лэ", "Действие в будущем": "лу"}
SCRIPT = """
globalThis.window = {};
for (const path of ['Атлас/data','Письмо/input_check','Письмо/input_condition'])
  require('./'+path+'.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const read = window.inputCondition.prepare(stock);
const labels = window.inputCondition.labels;
const cases = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
const results = cases.map(text => {
  const tokens = check(text);
  const old = JSON.stringify(tokens);
  const result = read(tokens);
  if (old !== JSON.stringify(tokens)) throw Error('Changed input ' + text);
  if (result) {
    const seen = new Set();
    for (const [label,i,j] of result.parts) {
      if (!labels[label] || i < 0 || j < i || j >= tokens.length) throw Error(text);
      for (let k=i; k<=j; ++k) {
        if (seen.has(k)) throw Error('Overlapping parts ' + text);
        seen.add(k);
      }
    }
    if (tokens.some((t,k) => t.word && !seen.has(k))) throw Error('Missing part ' + text);
    if (!result.notes.every(n => labels[n])) throw Error('Untranslated note ' + text);
  }
  return result;
});
process.stdout.write(JSON.stringify(results));
"""


def run(forms):
    result = subprocess.run(["node", "-e", SCRIPT], cwd=ROOT, timeout=30, check=True,
                            input=json.dumps(forms, ensure_ascii=False),
                            stdout=subprocess.PIPE, encoding="utf-8")
    return json.loads(result.stdout)


def chapter():
    text = (ROOT / "Модальность.md").read_text(encoding="utf-8")
    return sorted({s for s in re.findall(r"\x60([^\x60\n]+)\x60", text)
                   if re.search(r"\bим \w+ ми\b", s.lower())})


def actions(text, result):
    words = text.split()
    return [(words[i], TIMES[label]) for label, i, _ in result["parts"] if label in TIMES]


class Condition(unittest.TestCase):
    def test_chapter(self):
        forms = chapter()
        self.assertGreaterEqual(len(forms), 110)
        for text, parsed in zip(forms, run(forms), strict=True):
            with self.subTest(text=text):
                self.assertIsNotNone(parsed)
                kind = ("answer" if text.startswith(("ла,", "ли,")) else
                        "statement" if "," in text else "group")
                self.assertEqual(parsed["kind"], kind)
                if kind == "group":
                    self.assertTrue(any("главн" in s for s in parsed["notes"]))
                if kind == "answer":
                    self.assertTrue(any("вопрос" in s for s in parsed["notes"]))

    def test_time_and_scope(self):
        forms = {
            "им а ми тэ ву лу на нум эт": "лу лэ",
            "им амэ ми тэ тэ ву эла нум эт лу на ки эт": "лу лу лэ",
            "им а ми тэ ки на тэ ву лэ эу нум ил эт лу эт": "лэ лэ лу",
            "им а ми тэ тэ ву на тэ о но эт на ки эт ло эт": "ло лэ ло",
            "им авэ ми тэ тэ тэ нум эт лэ эу но эт лу на ки эт": "лэ лу лэ",
            "им а ми тэ тэ нум ил эт ло эт": "ло",
            "им а ми ки лу ки": "лу",
            "им а ми тэ ки на тэ мил эт лэ эт": "лэ лэ",
            "и мэру ло тэ и ки эт": "лэ",
            "и мэру ло ка тэ ки эт": "ло",
            "и мэру ло тэ а ролу ки лу эт": "лу",
            "и ми ло тэ ву на нум лэ эт": "ло лэ",
            "и ми ло тэ и нум эт": "лэ",
            "и ми тэ а ли лип ки эт": "лэ",
            "и ми тэ ми эт": "лэ",
            "им а ми ки ин тив, ила ки лу ин тив.": "лэ лу",
            "ила ролу мэру лу ки ин тив, им а ми.": "лу",
            "ила ки луви лулу, им а ми.": "лу",
        }
        for text, parsed in zip(forms, run(list(forms)), strict=True):
            with self.subTest(text=text):
                self.assertIsNotNone(parsed)
                self.assertEqual([time for _, time in actions(text, parsed)], forms[text].split())

    def test_inheritance(self):
        # A subject written inside the inner frame resets its own clock,
        # even if it is the same pronoun as in the main clause.
        times = ("", "лэ", "лу", "ло")
        cases = {}
        for shared, local, outer, actor, link in product(
                times, times, times, ("", "а", "о"), ("на", "эу", "эла")):
            text = " ".join(filter(None, ("им а ми тэ тэ тэ", actor, "ву", local, link,
                                         "нум эт", shared, "на ки эт", outer, "эт")))
            default = outer or "лэ"
            group = shared or ("лэ" if actor else default)
            cases[text] = [("ву", local or group), ("нум", group), ("ки", default)]
        for text, parsed in zip(cases, run(list(cases)), strict=True):
            self.assertIsNotNone(parsed, text)
            self.assertEqual(actions(text, parsed), cases[text], text)
            self.assertEqual([text.split()[i] for label, i, _ in parsed["parts"]
                              if label in ("Все действия", "Хотя бы один вариант", "Ровно один вариант")],
                             [w for w in text.split() if w in ("на", "эу", "эла")])

    @unittest.skipUnless((LEAN / ".lake/build/lib/lean/Laiu/Preference.olean").exists(),
                         "Build Lean first")
    def test_lean_normalization(self):
        # Compare independent readings of the printed form and Lean's fully
        # framed form. The surface forms need not share the same boundaries.
        forms = sorted({part for text in chapter() for part in text.lower().rstrip(".").split(", ")
                        if part.startswith("им ")})
        source = r"""
import Laiu.Preference
open Laiu
#eval do
  for line in (__INPUT__ : String).splitOn "\n" do
    match Preference.parseAt .present none (String.splitOn line " ") with
    | some (listener, action) => IO.println (String.intercalate " " (Preference.full listener action))
    | none => IO.println "-"
"""
        encoded = json.dumps("\n".join(forms), ensure_ascii=False)
        proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=LEAN,
                              input=source.replace("__INPUT__", encoded), encoding="utf-8",
                              capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        explicit = proc.stdout.splitlines()
        for text, left, full, right in zip(forms, run(forms), explicit, run(explicit), strict=True):
            self.assertIsNotNone(left, text)
            if len(text.split()) == 3:
                self.assertEqual(full, "-", text)
                self.assertEqual(actions(text, left), [], text)
            else:
                self.assertIsNotNone(right, (text, full))
                self.assertTrue(actions(text, left), text)
                self.assertEqual(actions(text, left), actions(full, right), (text, full))

    def test_references(self):
        texts = ["им а ми", "ла, им а ми", "ли, малу, им авэ ми нум.",
                 "и му лу ил куа а, им а ми.", "и му лу ил куа а, им а ми нум.",
                 "им аа ми тэ мил наа на ки эт", "и ми ми.", "им а ми тэ о мил а эт"]
        results = run(texts)
        for text, result in zip(texts, results, strict=True):
            self.assertIsNotNone(result, text)
        self.assertNotEqual(results[3]["notes"], results[4]["notes"])
        self.assertEqual([r["kind"] for r in results],
                         ["group", "answer", "answer", "statement", "statement", "group",
                          "statement", "group"])

    def test_sound_boundary(self):
        continuing, framed, again = run(["им а ми ро лу ро", "им а ми тэ ро лу ро эт", "им а ми ролу ро"])
        self.assertTrue(any("ролу ро" in n for n in continuing["notes"]))
        self.assertFalse(any("ролу ро" in n for n in framed["notes"] + again["notes"]))
        self.assertIn("Продолжение того же действия", [p[0] for p in continuing["parts"]])
        self.assertIn("Повторный случай", [p[0] for p in again["parts"]])

    def test_refusals(self):
        forms = [
            "", "им", "им а", "им и ми", "им о ми но", "ним а ми", "им а лип ки",
            "им а ми ми", "им а ми ли ми", "им а ми тэ эт", "им а ми тэ а эт",
            "им а ми тэ ву", "им а ми тэ ву эт эт", "им а ми тэ тэ ву эт",
            "им а ми о нум", "им а ми нум на ву", "им а ми тэ ки эу ву на нум эт",
            "им а ми тэ ву на эт", "им а ми тэ на нум эт", "им а ми тэ ву на эла но эт",
            "им а ми тэ о нум на у ки эт", "им а ми тэ ки тэ ву эт эт", "им а ми тэ ву эт лу",
            "им а ми тэ ки на тэ ву эт лу ло эт", "им а ми пи пи ка ар", "им а ми ки лу лэ",
            "им а ми нум ил лу", "им а ми ки ло лулу", "им а ми ли", "им а ми ролу",
            "им а ми ки ил", "им а ми но куа тив", "им а ми мил ас", "им а ми мил а",
            "им а ми мил наа", "им а ми тэ о мил наа эт", "им а ми нум ил вус",
            "им а ми му куа и", "им а ми му ил куа", "им а ми тэ о му эт", "им а ми тэ лип эт",
            "им а ми тэ о кэ эт", "им а ми тэ нум абба эт", "им а ми нум?", "им а ми нум эм?",
            "им а ми, ила ки лу.", "им а ми нум,", ", им а ми", "ла им а ми",
            "ли,, им а ми", "ла малу, им а ми", "малу, им а ми", "ла, им а ми, малу",
            "и ки лу им а ми", "и, им а ми", "и му, им а ми", "и ки лу, им а ми, им а ми",
            "им а ми нум, и му лу ил куа", "и ки. им а ми", "и ми", "и мэру тэ а эт",
            "и мэру ло тэ ки", "и ми тэ ми эт эм?", "и лип тэ о ки эт", "и ми тэ лип эт",
            "и мэру ло ка ка ки", "и ми тэ ки эу но эла ву эт", "им а ми " + "тэ " * 200 + "но",
        ]
        for text, result in zip(forms, run(forms), strict=True):
            self.assertIsNone(result, text)


if __name__ == "__main__":
    unittest.main()
