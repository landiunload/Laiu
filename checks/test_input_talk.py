"""Compare live turn-taking with independently parsed Lean questions and replies."""
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
import unittest

import core_input

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu"
READERS = ("SpatialAnswers", "TransferAnswers", "ConditionalReplies", "ModalReplies")
SCRIPT = """
globalThis.window = {};
require('./Атлас/data.js');
const {sources,cases} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
for (const [filename,source] of Object.entries(sources))
  require('node:vm').runInThisContext(source,{filename});
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const syntax = window.inputDialogue.prepare(stock,window.inputSyntax.prepare(stock));
const readers = ['Numbers','Relations','Roles','Links','Turns'].map(n=>window['input'+n].prepare(stock));
const complete = window.inputComplete.prepare(stock);
const compact = window.inputShort.prepare(stock);
let samePlace = false;
const talk = window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact,sharedPlace:()=>samePlace});
const results = cases.map(([text,two=true,offer=false,shared=false]) => {
  samePlace = shared;
  const result = talk.read(text,two,false,offer);
  if (result.error) throw Error(text+' '+result.error);
  const last = result.turns.at(-1).rows.at(-1);
  const after = offer ? talk.read(result.shorter,two,false,false).turns.at(-1).rows.at(-1) : {};
  return [last.reading,last.expanded||null,last.short||null,after.expanded||null];
});
process.stdout.write(JSON.stringify(results));
"""


@lru_cache(maxsize=1)
def sources():
    # Project the actual source readers in memory, without writing or
    # importing a previously generated website or a DOM.
    files = core_input.files()
    return {name: files[f"Письмо/{name}.js"].decode("utf-8")
            for name in (*core_input.READERS, *core_input.MODULES) if name != "input_page"}


def browser(cases):
    data = json.dumps({"sources": sources(), "cases": cases}, ensure_ascii=False)
    output = subprocess.run(["node", "-e", SCRIPT], input=data, encoding="utf-8",
                            cwd=ROOT, timeout=60, stdout=subprocess.PIPE, check=True)
    return json.loads(output.stdout)


def typed(cases):
    records = [f"{family}|{';'.join(questions)}|{reply.replace(',', '')}"
               for family, questions, reply, _ in cases]
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                           "../checks/talk_answers.lean"], cwd=LEAN, timeout=90, encoding="utf-8",
                          capture_output=True, input="\n".join(records))
    if proc.returncode:
        raise AssertionError(proc.stdout + proc.stderr)
    return [() if s == "-" else tuple(form.replace(" ,", ",") + "." for form in s.split("|"))
            for s in proc.stdout.splitlines()]


def words(*items):
    return " ".join(filter(None, items))


def spatial():
    # Location, goal and origin cannot be substituted for each other.
    for (q, role), actor, verb, time, place, marker in product(
            (("эмбо", "ин"), ("эмкуа", "куа"), ("эмэн", "эн")), ("а", ""),
            ("ки", "ру", "роки"), ("", "ло", "лэ", "лу"), ("тив", "там", "ти"),
            ("", "ин", "куа", "эн")):
        yield "spatial", [words(q, actor, verb, time)], words(marker, place), marker in ("", role)
    for actor, time, answer in product(("а", "", "у", "о"), ("", "ло", "лэ", "лу"), ("тив", "ин там")):
        yield "spatial", [words("эмбо", actor, "ри", time)], answer, True
    for first, second, answer, accepted in [
            ("эмбо а ри", "эмкуа ки лу", "тив", False),
            ("эмбо а ри", "эмкуа ки лу", "куа тив", True),
            ("эмбо а ри", "эмкуа ки лу", "ин тив", True),
            ("эмкуа а ки лу", "эмкуа ки лу", "тив", True),
            ("эмкуа а ки лу", "эмкуа ки ло", "куа тив", False),
            ("эмбо а ри", "эмбо о ри", "тив", False)]:
        yield "spatial", [first, second], answer, accepted


def transfers():
    # Only the role carried over from the question changes perspective.
    # A new pronoun is already in the respondent's frame of reference.
    for (head, other), actor, known, focus, reply in product(
            (("эмкуа", "эн"), ("эмэн", "куа")), ("а", ""), ("и", "а", "о", "ила", "ии", "аа", "инэ", "ааа"),
            ("", "бу"), ("и", "а", "у")):
        question = words(head, actor, "ролу му лу ил", other, known, focus)
        yield "transfer", [question], reply, known in ("и", "а", "о", "ила")
    for (head, expected, other), verb, body, person, marker in product(
            (("эмкуа", "куа", "эн"), ("эмэн", "эн", "куа")), ("кэ", "му"),
            ("а VERB лу ил", "VERB ло ка вус", "а ролу VERB лу ил OTHER о",
             "бу а VERB лу ил", "а бу VERB лу ил", "а VERB лу ил бу"),
            ("а", "у"), ("", "куа", "эн")):
        question = words(head, body.replace("VERB", verb).replace("OTHER", other))
        yield "transfer", [question], words(marker, person), marker in ("", expected)


def polarity():
    for actor, negative, action, particle, reply in product(
            ("и", "а", "ила", "о", "у", "ии", "аа", "инэ", "ааа"), ("", "ли"),
            ("ки", "ру лу куа тив", "роки ло ка ин там", "тиа ки лэ эн ти"),
            ("эм", "лам", "лим"), ("ла", "ли")):
        yield "polar", [words(actor, negative, action, particle)], reply, actor not in ("ии", "аа", "инэ", "ааа")
    for actor, question, correction in product(
            ("а", "и", "ила", "аа"), ("ки лу куа тив эм", "ли роки ло ка ин там лам", "ру лим"),
            ("ру", "ли ру", "ру лу", "роки куа ти", "ли ки ло ка ин там", "ки ин тив", "ки ка",
             "тиа ки", "ли нэо ру куа там", "тиа ки лу")):
        yield "correction", [words(actor, question)], correction, actor != "аа"
    for question, reply in product(
            ("ли ки эм", "ки лу куа тив лим", "ила ролу ки лу эм", "а ки ки эм",
             "а му лу ил куа и эм", "и ли му лу вус куа а лам", "и му лу ил бу куа а эм"),
            ("ла", "ли", "ла, малу", "ли, малу")):
        yield "agreement", [question], reply, not (" бу " in question and reply.startswith("ли"))
    for actor, outer, modal, inner, particle, reply in product(
            ("а", "", "и"), ("", "ли"), ("ми", "лип", "тал", "тил", "мэру"), ("ки", "ли ки", "нум лэ"),
            ("эм", "лам", "лим"), ("ла", "ли")):
        yield "modal", [words(actor, outer, modal, inner, particle)], reply, True
    for q, reply in product(("а ми бис и эм", "а лип лу ки эм", "и ми ло нум лэ эм",
                             "а тил ли ки эм", "а тал кэ ил лам"), ("ла", "ли")):
        yield "modal", [q], reply, True
    for shared, actor, place, reply in product((False, True), ("а", ""), ("тоу", "воу"), ("ла", "ли")):
        yield "modalShared" if shared else "modal", [words(actor, "ми ри", place, "эм")], reply, shared
    for family, reply in (("polar", "ла"), ("modal", "ли"), ("transfer", "а"), ("spatial", "тив")):
        yield family, [], reply, False


class TalkAnswers(unittest.TestCase):
    @unittest.skipUnless(all((BUILT / f"{m}.olean").exists() for m in READERS), "Build Lean first")
    def test_typed_replies(self):
        cases = [*spatial(), *transfers(), *polarity()]
        texts = [words(*(q+"?" for q in questions)) + ("\n" if questions else "") + reply + "."
                 for _, questions, reply, _ in cases]
        expected = typed(cases)
        actual = browser([[text, True, False, family == "modalShared"]
                          for text, (family, *_) in zip(texts, cases, strict=True)])
        for case, want, (status, full, *_) in zip(cases, expected, actual, strict=True):
            with self.subTest(case=case):
                # Whether a reading is required is independent of either reader.
                # Two unrecognised answers can never count as a positive match.
                self.assertEqual(bool(want), case[-1])
                if want:
                    self.assertIn(full, want)
                else:
                    self.assertIsNone(full)
                self.assertEqual(status, "ok" if want else "context")

    def test_context_boundaries(self):
        cases = [
            ("а ки эм?\nла.", False), ("эмбо а ри?\nтив.", False),
            ("а ки эм?\n\nла.", True), ("эмкуа ки лу?\n\nкуа тив.", True),
            ("эмбо а ри?\nмалу.\nтив.", True), ("а ки эм? и ки.\nла.", True),
            ("а ки эм? а ру эм?\nла.", True), ("а ки эм? а ли ки эм?\nли.", True),
            ("эмбо а ри? эмбо аа ри?\nтив.", True), ("эмбо а ри? эмкуа аа ки лу?\nтив.", True),
            ("а ки лу эм? аа ки лу эм?\nроки.", True),
            ("а ки лу эм? а ки ло эм?\nроки.", True),
            ("эмкуа а му лу ил? эмэн а кэ ло ил?\nа.", True),
            ("эмбо а ри?\nли.", True), ("а ми ки эм?\nтив.", True), ("ла, малу.", True),
            ("а ки эм?\nмалу.\nла.", True), ("а ки эм?\n\nла, малу.", True),
            ("«а ки эм?»\nла.", True), ("а ки эм?\nла.\nли.", True),
        ]
        for case, (status, full, short, _) in zip(cases, browser(cases), strict=True):
            with self.subTest(case=case):
                self.assertEqual((status, full, short), ("context", None, None))

    def test_speaker_and_known_roles(self):
        cases = {
            "эмэн а му лу ил куа и?\nу.": "и му лу ил эн у куа а.",
            "эмкуа а му лу ил эн и?\nу.": "и му лу ил эн а куа у.",
            "эмкуа а му лу ил? эмэн а кэ ло ил?\nкуа а.": "и му лу ил куа а.",
            "эмкуа а му лу ил? эмэн а кэ ло ил?\nэн а.": "и кэ ло ил эн а.",
            "ми ли ки эм?\nли.": "и ли ми ли ки.",
            "ли ми ки эм?\nли.": "и ми ки.",
            "а ли ки лу лам?\nла.": "и ли ки лу.",
        }
        for text, (status, full, *_) in zip(cases, browser([[s] for s in cases]), strict=True):
            self.assertEqual((status, full), ("ok", cases[text]), text)

    def test_suggest_replay(self):
        pairs = [
            ("эмкуа а ки лу?", "и ки лу куа тив.", "тив."),
            ("эмбо а ри? эмкуа а ки лу?", "и ки лу куа тив.", "куа тив."),
            ("эмбо а ри?", "и ри ин тив.", "тив."),
            ("эмкуа а му лу ил?", "и му лу ил куа а.", "а."),
            ("эмэн а му лу ил куа о?", "и му лу ил эн у куа о.", "у."),
            ("эмкуа а му лу ил эн о?", "и му лу ил эн о куа у.", "у."),
            ("а ки лу куа тив эм?", "и нэо ру лу куа там.", "нэо ру куа там."),
            ("а ки лу эм?", "и ли тиа ру лу куа там.", "ли тиа ру куа там."),
            ("эмбо а ри?", "арун, и ри ин тив.", "арун, тив."),
        ]
        texts = [[q+"\n"+full, True, True] for q, full, _ in pairs]
        for pair, (status, _, short, back) in zip(pairs, browser(texts), strict=True):
            self.assertEqual((status, short, back), ("ok", pair[2], pair[1]), pair)

    def test_suggestions_keep_corrections(self):
        # A local grammatical contraction may still be safe, but stripping
        # the answer down to a slot would silently accept the wrong premise.
        pairs = [
            ("эмкуа а ки лу?", "и ки ло куа тив."),
            ("эмкуа а ки лу?", "о ки лу куа тив."),
            ("эмкуа а ки лу? эмкуа а ки ло?", "и ки ло куа тив."),
            ("эмбо а ри? эмбо о ри?", "и ри ин тив."),
            ("эмэн а му лу ил куа о?", "и му лу ил эн у куа и."),
            ("эмкуа а му лу ил?", "и му ло ка ил куа а."),
            ("эмкуа а му лу ил?", "и му лу вус куа а."),
            ("а ми ли ки эм?", "и ми ки."),
            ("а мил и эм?", "и мил а."),
        ]
        texts = [[q+"\n"+full, True, True] for q, full in pairs]
        for pair, (status, _, short, back) in zip(pairs, browser(texts), strict=True):
            self.assertEqual(status, "ok", pair)
            if short:
                self.assertEqual(back, pair[1], pair)
                self.assertIn(short.split()[0], ("и", "о"), pair)


if __name__ == "__main__":
    unittest.main()
