"""Context-gated speech, measured on the public course and new combinations."""
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import unittest

import core_dialogues

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu"
SCRIPT = """
globalThis.window = {};
for (const name of ['Атлас/data','Письмо/short_seams','Письмо/input_check','Письмо/input_numbers',
                    'Письмо/input_nominal','Письмо/input_composition','Письмо/input_spoken'])
  require('./'+name+'.js');
const {cases,extra} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
const stock = {...window.LAIU.words,...extra};
const check = window.inputCheck.prepare(stock);
const spoken = window.inputSpoken.prepare(stock);
const results = cases.map(([text,single]) => {
  const tokens = check(text), before = JSON.stringify(tokens);
  const read = spoken.read(tokens,single);
  const choices = spoken.suggestions(tokens,single);
  if (before !== JSON.stringify(tokens)) throw Error('Input changed: ' + text);
  if (read) {
    for (const [label,i,j] of read.parts)
      if (!label || i<0 || j<i || j>=tokens.length) throw Error('Bad span: ' + text);
    if (!read.notes.every(n => window.inputSpoken.labels[n])) throw Error('Untranslated: ' + text);
  }
  for (const {short,saved,kind,family} of choices) {
    if (family==='listener' && single!==true) throw Error('Missing context: ' + text);
    const end = text.match(/[.?!]$/u)?.[0] || '';
    const line = short.join(' ').replace(' ,',',') + end;
    const back = spoken.read(check(line),single);
    const cost = s => s.toLowerCase().replace(/[^аиоуэ]/gu,'').length;
    if (!back || back.kind!==kind || back.restored!==text.toLowerCase() ||
        saved!==cost(text)-cost(line) || saved<=0) throw Error('Bad expansion: '+text+' via '+line);
  }
  return [read,choices];
});
process.stdout.write(JSON.stringify(results));
"""


def run(cases, extra=None):
    output = subprocess.run(["node", "-e", SCRIPT], cwd=ROOT, timeout=30, check=True,
                            input=json.dumps({"cases": cases, "extra": extra}, ensure_ascii=False),
                            stdout=subprocess.PIPE, encoding="utf-8")
    return json.loads(output.stdout)


def course(split):
    for i, pair in enumerate(core_dialogues.build()[0][:100], 1):
        for letter, (text, *_) in zip("AB", pair, strict=True):
            for sentence in re.split(r"(?<=[.!?]) ", text) if split else [text]:
                yield f"{i:03d}{letter}", sentence


def lean_checks(pairs):
    source = r"""
import Laiu.YesNoQuestions
import Laiu.TransferAnswers
import Laiu.SpatialAnswers
open Laiu
abbrev Words := List String

def same {α : Type} [DecidableEq α] (left right : Option α) : Bool :=
  left.isSome && left == right

-- Directives.parse covers motion. The imperative of saying something
-- needs the wider action grammar, preserving the repeat marker in particular.
def order (address : Option Directives.Addressee) (words : Words) :
    Option Modality.SimpleAction := do
  let (who,body) ← match words with
    | "мо" :: rest => address.map (fun x => (x.person,rest))
    | subject :: "мо" :: rest => (Syntax.readPerson subject).map (fun x => (x,rest))
    | _ => none
  let .simple action ← Modality.readAction who body | none
  return action

def verified (family : String) (full short : Words) : Bool :=
  if family == "nearTime" then
    match TemporalAdverbs.parse full, TemporalAdverbs.parse short with
    | some a, some b => a.withoutTimeParticle == b.withoutTimeParticle &&
      same (a.resolvedTime .present) (b.resolvedTime .present)
    | _, _ => false
  else if short.head? == some "мо" then
    same (Directives.parse none full) (Directives.parse (some .one) short) ||
      same (order none full) (order (some .one) short)
  else
    same (YesNoQuestions.parse full) (YesNoQuestions.parseAddressed (some .one) short) ||
    same (SpatialAnswers.readQuestion full) (SpatialAnswers.readQuestion short (some .one)) ||
    same (TransferAnswers.readQuestion full) (TransferAnswers.readQuestion short (some .one))

#eval do
  for line in (__DATA__ : String).splitOn "\n" do
    let [family, full, short] := String.splitOn line "|" | throw (IO.userError "bad case")
    if !verified family (full.splitOn " ") (short.splitOn " ") then IO.println line
"""
    encoded = json.dumps("\n".join(pairs), ensure_ascii=False)
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=LEAN,
                          input=source.replace("__DATA__", encoded), encoding="utf-8",
                          capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError(proc.stdout + proc.stderr)
    return proc.stdout.splitlines()


class Spoken(unittest.TestCase):
    def test_public_dialogues(self):
        for split in (False, True):
            rows = list(course(split))
            self.assertEqual(sum(len(re.findall("[аиоуэ]", s)) for _, s in rows), 912)
            results = run([(s, mode) for _, s in rows for mode in (False, True)])
            saved, listeners, independent = {}, {}, {}
            for (key, text), (plain, none), (reading, choices) in zip(
                    rows, results[::2], results[1::2], strict=True):
                self.assertEqual(none, [], text)
                if plain:
                    independent[key] = plain["restored"]
                    self.assertEqual(plain, reading, text)
                elif reading:
                    listeners[key] = reading["restored"]
                    self.assertEqual(reading["restored"].split().count("а"), text.split().count("а") + 1)
                for choice in choices:
                    self.assertNotIn(key, saved)
                    saved[key] = choice["saved"]
            expected = {"010A", "018A", "047A"} | ({"027A", "094A"} if split else set())
            self.assertEqual(set(saved), expected)
            self.assertEqual(sum(saved.values()), len(expected))
            if split:
                self.assertEqual(len(listeners), 45)
                self.assertEqual(listeners["001A"], "мали, эмбо а ри?")
                self.assertEqual(listeners["072A"], "лэлэ а ки эм?")
                self.assertEqual(listeners["080A"], "а та тэ эмбо у ри эт эм?")
                self.assertEqual(independent, {"067B": "лулу и роки лу."})

    def test_restoration(self):
        examples = [
            ("Ми нум эм?", "а ми нум эм?", "question"),
            ("ли ми ки эм?", "а ли ми ки эм?", "question"),
            ("ми ли ки эм?", "а ми ли ки эм?", "question"),
            ("ки лам?", "а ки лам?", "question"),
            ("ки лим?", "а ки лим?", "question"),
            ("рэл и лам?", "а рэл и лам?", "question"),
            ("арилун, ми ил эм?", "арилун, а ми ил эм?", "question"),
            ("мали, эмбо ри?", "мали, эмбо а ри?", "open"),
            ("эмэн кэ ло ка ил?", "эмэн а кэ ло ка ил?", "open"),
            ("эмкуа бу му лу ил?", "эмкуа бу а му лу ил?", "open"),
            ("эмкуа ки лу?", "эмкуа а ки лу?", "open"),
            ("мо ли ки!", "а мо ли ки!", "directive"),
            ("нулун, мо но.", "нулун, а мо но.", "directive"),
            ("мо ролу мит.", "а мо ролу мит.", "directive"),
            ("мо ми но!", "а мо ми но!", "directive"),
        ]
        for single in (True, False, 1):
            results = run([(short, single) for short, *_ in examples])
            for (short, full, kind), (reading, choices) in zip(examples, results, strict=True):
                self.assertEqual(choices, [], short)
                if single is True:
                    self.assertIsNotNone(reading, short)
                    self.assertEqual((reading["restored"], reading["kind"]), (full, kind))
                else:
                    self.assertIsNone(reading, short)

    def test_suggestions(self):
        listener = ["а ки эм?", "а ки лам?", "а ки лим?", "а ли ки эм?", "а ми ки эм?",
                    "а ли ми ки эм?", "а ми ли ки эм?", "а ми нум эм?", "а сум ил эм?",
                    "эмкуа а ки лу?", "эмэн а кэ ло ка ил?", "эмкуа бу а му лу ил?",
                    "а мо ки.", "а мо ли ки!", "а мо кэ ил.", "арун, а ки лам?", "мали, а ми ки эм?"]
        timed = ["ила ки ло лоло.", "лулу ила ки лу.", "ила ки ло лоло эм?",
                 "ила ки ло ка лоло.", "ила ки лу куа тив лулу."]
        for single in (False, True):
            texts = listener + timed
            for text, (_, choices) in zip(texts, run([(s, single) for s in texts]), strict=True):
                self.assertEqual(len(choices), int(single or text in timed), text)
                if choices:
                    self.assertEqual(choices[0]["family"], "nearTime" if text in timed else "listener")

    def test_competing_readings(self):
        # Both texts are legitimate written questions. Losing boundaries
        # and length can make the distinction disappear from the sound.
        pairs = [("мил и эм?", "ми или эм?"), ("ми нар ил эм?", "ми наар ил эм?"),
                 ("пи ас и эм?", "пи ас ии эм?"), ("мо му ил куа и.", "мо му ил куа ии."),
                 ("мил ну эм?", "ми ил нуу эм?")]
        def sound(s):
            return re.sub(r"(.)\1+", r"\1", s.replace(" ", ""))

        for left, right in pairs:
            self.assertEqual(sound(left), sound(right))
        texts = [s for pair in pairs for s in pair]
        for short, (reading, _), (_, choices) in zip(texts, run([(s, True) for s in texts]),
                run([("а " + s, True) for s in texts]), strict=True):
            self.assertIsNotNone(reading, short)
            self.assertIn("долготу", " ".join(reading["notes"]))
            self.assertEqual(choices, [], short)
        # Rebuild from a changed vocabulary. A newly occupied seam blocks an
        # otherwise clear request and a whole competing verb blocks a question.
        cases = [["эмэн а ки?", True], ["а ми ки эм?", True]]
        self.assertTrue(all(opts for _, opts in run(cases)))
        changed = {"эмэнки": {"group": "Существительные"}, "мики": {"group": "Глаголы"}}
        self.assertFalse(any(opts for _, opts in run(cases, changed)))

    def test_limit_is_not_a_certificate(self):
        # Too many possible segmentations. The text is readable, but no
        # automatic shortening may rely on a partially inspected sound.
        short = "ли " * 9 + "ки эм?"
        (reading, _), (_, choices) = run([(short, True), ("а " + short, True)])
        self.assertEqual(reading["restored"], "а " + short)
        self.assertIn("не подтверждена", " ".join(reading["notes"]))
        self.assertEqual(choices, [])
        # Restoring tense on an already explicit question supplies no person.
        (timed, _), = run([("лэлэ а ки эм?", False)])
        self.assertEqual(timed["restored"], "лэлэ а ки лэ эм?")

    @unittest.skipUnless(all((BUILT / f"{m}.olean").exists() for m in
                             ("YesNoQuestions", "TransferAnswers", "SpatialAnswers")), "Build Lean first")
    def test_typed_readings(self):
        samples = [s for _, s in course(True)]
        samples.extend(["а ли ми ки эм?", "а ми ли ки эм?", "эмкуа бу а му лу ил?",
                        "эмэн а кэ ло ка ил?", "а сум ил эм?", "а мо кэ ил."])
        moves = ("ки", "ру", "роки")
        for move, neg, tense, marker in product(moves, ("", "ли"), ("", "ло", "лэ", "лу"),
                                                ("эм", "лам", "лим")):
            samples.append(" ".join(filter(None, ("а", neg, move, tense, marker))) + "?")
        for move, tense, head in product(moves, ("", "лэ", "лу"), ("эмбо", "эмкуа", "эмэн", "а мо")):
            end = "." if head == "а мо" else "?"
            samples.append(" ".join(filter(None, (head, "" if end == "." else "а", move, tense))) + end)
        for move, tense, end in product(moves, ("ло", "лэ", "лу"), (".", " эм?")):
            samples.extend([f"ила {move} {tense} {tense * 2}{end}", f"{tense * 2} ила {move} {tense}{end}"])
        pairs = set()
        for text, (_, choices) in zip(samples, run([(s, True) for s in samples]), strict=True):
            for ch in choices:
                pairs.add("|".join((ch["family"], text.rstrip(".?!"), " ".join(ch["short"]))))
        self.assertGreater(len(pairs), 60)
        self.assertEqual(lean_checks(sorted(pairs)), [])

    def test_refusals(self):
        bad = ["", "а", "а ки", "ки?", "ки.", "ки эм.", "мо ки?", "мо ки эм?", "мо ки ло.",
               "а мо лу ки.", "мо му куа и.", "мо абба.", "ми тэ о нум эм?", "эмбо ки ин тив?",
               "эмкуа му ил куа и?", "эмас пи?", "эмлу ки лу?", "эмир ко?", "эмки ти пи?",
               "а ми ки.", "а бу ки эм?", "аа ки эм?", "ааа мо но.", "амэ ки эм?", "авэ ки эм?",
               "ила мо ки.", "и тим а эм?", "эли а ки эм?", "эли ки эм?", "ли эли а ки эм?",
               "эмкуа а бу му лу ил?", "эмас а пи?", "эмлу а ки лу?", "эмки ари а пи?",
               "мо ли ли.", "а ри.", "а ки эм? а ки эм?", "ли, а ки эм?", "а мо пи эм?",
               "ила ки лу лоло.", "ила ки лу нуу.", "и ки лу аруу.", "ила ки лу ин тив лулу.",
               "а " + "ли " * 300 + "ки эм?"]
        for text, (read, choices) in zip(bad, run([(t, True) for t in bad]), strict=True):
            self.assertIsNone(read, text)
            self.assertEqual(choices, [], text)


if __name__ == "__main__":
    unittest.main()
