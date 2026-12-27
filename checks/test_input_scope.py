"""Verify surface scope against Lean, and its reading against finite situations."""
from itertools import product
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest

import standard


ROOT = standard.ROOT
DRIVER = """
import Laiu.Quantifiers
open Laiu.Quantifiers

def describe (ws : List String) : String := Id.run do
  let some c := parse ws | return "-"
  if let .named _ := c.agent then
    if let .named _ := c.patient then return "-"
  return String.intercalate " " (c.render (ws.contains "ас")) ++ "|" ++
    ((c.coverage.map Coverage.word).getD "")

def checkLine (line : String) : String := describe (line.splitOn " ")
"""

QUESTIONS = """
import Laiu.PolarityAnswers
open Laiu Laiu.PolarityAnswers

def checkLine (line : String) : String := Id.run do
  let [source, question, answer, expanded, reply] := line.splitOn "|" | return "input"
  let contexts := if source.isEmpty then [] else (Dialogue.Clause.parse (source.splitOn " ")).toList
  let some q := readQuestionedAction contexts (question.splitOn " ") | return "question"
  if !source.isEmpty && readQuestionedAction [] (expanded.splitOn " ") != some q then return "expansion"
  let some polarity := readAnswer [answer] | return "polarity"
  let some (full, _) := (Agreement.mk q polarity false).quantifiedReply | return "perspective"
  let some declared := readQuestionedAction [] (reply.splitOn " " ++ ["эм"]) | return "reply"
  if declared.clause != .quantified full || declared.aspect != q.aspect then return "scope or aspect"
  return "ok"
"""

CONTEXT = """
import Laiu.PolarityAnswers
open Laiu Laiu.PolarityAnswers

def checkLine (line : String) : String := Id.run do
  let [source, question, expanded] := line.splitOn "|" | return "input"
  let some previous := (source.splitOn ". ").mapM (fun s => Dialogue.Clause.parse (s.splitOn " "))
    | return "context"
  let some q := readQuestionedAction previous (question.splitOn " ")
    | return if expanded == "-" then "ok" else "unexpected recovery"
  if readQuestionedAction [] (expanded.splitOn " ") != some q then return "wrong or missing recovery"
  return "ok"
"""

MAIN = """
def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    IO.println (checkLine line.trimAscii.toString)
"""

NODE = """
const assert = require('node:assert/strict');
const {stock,texts} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
globalThis.window = {};
require('./Письмо/input_check.js');
require('./Письмо/input_scope.js');
const check = window.inputCheck.prepare(stock,{});
const parse = window.inputScope.prepare(stock);
const labels = window.inputScope.labels;
const out = texts.map(text => {
  const tokens = Object.freeze(check(text).map(Object.freeze));
  const row = parse(tokens);
  if (!row) return null;
  assert.ok(['statement','question','sequence'].includes(row.kind),text);
  let i=0;
  for(const [label,start,end] of row.parts) {
    assert.ok(labels[label],label);
    assert.equal(start,i,text);
    assert.ok(Number.isInteger(end) && end>=i && end<tokens.length,text);
    i=end+1;
  }
  assert.equal(i,tokens.length-Number(['.','?'].includes(tokens.at(-1)?.raw)),text);
  assert.ok(row.notes.length && row.notes.every(n=>labels[n]),text);
  const {kind,marker,aspect,time,expanded,reply} = row;
  return [row.canonical+'|'+(row.coverage||''),row.scope,row.notes,{kind,marker,aspect,time,expanded,reply}];
});
process.stdout.write(JSON.stringify(out));
"""


def browser(lines):
    texts = list(lines)
    atlas = standard.atlas().decode().removeprefix("window.LAIU = ").strip().removesuffix(";")
    packet = {"stock": json.loads(atlas)["words"], "texts": texts}
    run = subprocess.run(["node", "-e", NODE], cwd=ROOT, timeout=60, encoding="utf-8",
                         input=json.dumps(packet, ensure_ascii=False), stdout=subprocess.PIPE, check=True)
    return dict(zip(texts, json.loads(run.stdout), strict=True))


def phrase(*parts):
    return " ".join(x for x in parts if x)


def neg(n):
    return " ".join(["ли"] * n)


def binary():
    for passive, agent, patient, left, middle, right, jointly in product(
            (False, True), ("ам", "мэви", "иам", "нэ"), ("ам", "иам", "нэ"),
            ("", "ли"), ("", "ли"), ("", "ли"), (False, True)):
        if jointly and agent != "ам":
            continue
        a, b = (patient + " там", agent + " ир") if passive else (agent + " ир", patient + " там")
        text = phrase(left, a, middle, "сэ" if passive else "", "ко", "рэн" if passive else "",
                      right, b, "наау" if jointly else "")
        yield text, (passive, agent, patient, bool(left), bool(middle), bool(right), jointly)


def holds(spec, actors, items, event):
    """Directly nest the source operators. No transformation of negations."""
    passive, agent, patient, left, middle, right, jointly = spec
    quant = {"ам": all, "мэви": all, "иам": any, "нэ": lambda g: not any(g)}

    def bind_agent(scope):
        if jointly:
            return scope(lambda x: event(actors, x))
        def participates(person, x):
            if agent == "мэви":
                return event(1 << person, x)
            return any(event(group, x) for group in range(4)
                       if group & actors == group and group & (1 << person))
        return quant[agent](scope(lambda x: participates(person, x)) for person in range(2)
                            if actors & (1 << person))

    def bind_patient(scope):
        return quant[patient](scope(x) for x in items)

    if passive:
        return left != bind_patient(lambda x: middle != (right != bind_agent(lambda act: act(x))))
    return left != bind_agent(lambda act: middle != (right != bind_patient(act)))


def read_scope(scope, actors, items, event):
    """Evaluate the recovered prefix over all subgroups, including the empty set."""
    def evaluate(i, a=None, p=None):
        if i == 2:
            if scope["mode"] == "joint":
                value = event(actors, p)
            elif scope["mode"] == "alone":
                value = event(a, p)
            else:
                value = any(event(group, p) for group in range(4) if group & actors == group and group & a)
            return scope["negative"] != value
        role, _, q = scope["order"][i]
        if q == "whole":
            return evaluate(i+1, actors, p)
        bind = {"all": all, "some": any}[q]
        if role == "agent":
            return bind(evaluate(i+1, who, p) for who in (1, 2) if who & actors)
        return bind(evaluate(i+1, a, item) for item in items)
    return evaluate(0)


class Scope(unittest.TestCase):
    def lean(self, driver, rows):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "Probe.lean"
            path.write_text(driver + MAIN, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", str(path)],
                                 cwd=ROOT / "Lean", encoding="utf-8", capture_output=True,
                                 timeout=120, input="\n".join(rows)+"\n")
        self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:800])
        return run.stdout.splitlines()

    def test_examples_from_the_grammar(self):
        source = (ROOT / "Грамматика.md").read_text(encoding="utf-8")
        snippets = set()
        for heading in ("## Отрицание", "### Кванторы"):
            section = source.split("\n" + heading + "\n", 1)[1].split("\n## ", 1)[0]
            for text in re.findall(r"`([а-яА-Я ]+)`", section):
                words = text.lower().split()
                if len(words) >= 3 and {"ам", "мэви", "иам", "нэ"}.intersection(words):
                    snippets.add(text.lower())
        self.assertGreaterEqual(len(snippets), 32)
        for line, row in browser(sorted(snippets)).items():
            self.assertIsNotNone(row, line)

    def test_sleep_negations_on_both_sides(self):
        nouns = {"ам": all, "иам": any, "нэ": lambda g: not any(g)}
        lines = {phrase(neg(a), q, "ир", neg(b), "но"): (a, q, b)
                 for a, q, b in product(range(4), nouns, range(4))}
        groups = [g for n in range(4) for g in product((False, True), repeat=n)]
        for text, row in browser(lines).items():
            outer, q, inner = lines[text]
            _, reading, *_ = row
            test = {"all": all, "some": any}[reading["order"][0][2]]
            self.assertEqual([test(x != reading["negative"] for x in group) for group in groups],
                             [bool(outer % 2) != nouns[q](x != bool(inner % 2) for x in group)
                              for group in groups], text)

    def test_examples(self):
        examples = ("ли ам ир ли пи иам ир", "ли ам ир пи иам ир", "ам ир ли пи иам ир",
                    "иам ир ли сэ пи рэн нэ ир", "иам ир сэ пи рэн иам ир", "а ли сэ пи рэн иам ир",
                    "нэ ир пи а", "и пи ам туми", "и ли пи иам ир", "и пи ли ам ир", "и пи ас иам ир",
                    "и ли ли пи ли ли нэ ир", "ам ир ко там", "мэви ир ко там", "ам ир ко там наау",
                    "иам там сэ ко рэн ам ир наау", "ли ам ир но", "ам ир ли но", "И пи ам киур.",
                    "и пи ам тэпоум", "и пи ам савак", "и пи ам кам", "и пи ам там")
        readings = browser(examples)
        for line, row in readings.items():
            self.assertIsNotNone(row, line)
        self.assertEqual(readings[examples[3]][1], readings[examples[4]][1])
        self.assertNotEqual(readings[examples[1]][1], readings[examples[2]][1])
        self.assertIn("хотя бы один", readings[examples[0]][2][-1].lower())
        self.assertEqual([readings[t][1]["mode"] for t in examples[12:15]], ["participant","alone","joint"])
        self.assertEqual([readings[t][0].split("|")[1] for t in examples[7:12]],
                         ["all", "none", "notAll", "some", "none"])
        self.assertEqual([readings[t][0].split("|")[1] for t in examples[16:18]], ["notAll","none"])

    def test_refusals(self):
        for line, row in browser(("и пи ам ирам", "и пи ам мэмиам", "и пи ам ирун", "и пи ам тумлу",
                                  "ам ир мил мэви там", "мэви ир ко там наау", "иам ир ко там наау",
                                  "иам ир сэ ко ас ам там", "ам ир сэ ко и", "ам ир ли пи ли и",
                                  "ам ир пи ам", "ли и пи ам ир", "ам ир ко там наау ин тив",
                                  "и пи ам ир?", "ам ир но но но", "ли ам ир ли", "и пи ам ир ир",
                                  "и пи ам ам ир", "и пи ам ки", "ам а пи и", "и пи ‹X›")).items():
            self.assertIsNone(row, line)

    def test_questions_and_full_replies(self):
        examples = {
            "ам ир пи ас иам там эм? ли.": "ли ам ир пи ас иам там",
            "а пи ас иам ти лам? ли.": "и пи нэ ти",
            "иам там сэ пи рэн ам ир эм? ли.": "нэ там сэ пи рэн ам ир",
            "ам ир ко там наау эм? ли.": "ли ам ир ко там наау",
            "ли ам ир пи ти эм? ла.": "ли ам ир пи ти",
            "ам ир ролу пи лу ти эм? ли.": "ли ам ир ролу пи лу ти",
            "ам ир ли ролу пи лу ти лим? ла": "ам ир ли ролу пи лу ти",
            "ам ир пи лу пи ти эм? ли.": "ли ам ир пи лу пи ти",
            "и пи ам туми эм? ли.": "а ли пи ам туми",
            "ли ам ир но но лим? ли.": "ам ир но но",
            "ам ир мил а лам? ла.": "ам ир мил и",
            "иам там сэ пи пи рэн ам ир эм? ла.": "иам там сэ пи пи рэн ам ир",
            "ам там сэ пи рэн и эм? ли.": "ли ам там сэ пи рэн а",
            "иам там ролу сэ пи лу рэн ам ир эм? ли.": "нэ там ролу сэ пи лу рэн ам ир",
            "а ли ли би иам ти лим? ли.": "и би нэ ти",
        }
        questions = {line.partition("?")[0] for line in examples}
        readings = browser(questions | {q+"?" for q in questions} | set(examples) | set(examples.values()))
        replies = browser([readings[line][3]["reply"]["full"] for line in examples if readings[line]])
        for line, full in examples.items():
            self.assertIsNotNone(readings[line], line)
            q = line.partition("?")[0]
            row = readings[line][3]
            self.assertEqual(readings[q], readings[q+"?"], q)
            self.assertEqual(readings[q][3]["kind"], "question")
            self.assertNotIn("expanded", readings[q][3])
            self.assertEqual(row["kind"], "sequence")
            self.assertEqual(row["marker"], q.split()[-1])
            self.assertEqual(readings[q][1], readings[line][1])
            reply = row["reply"]
            self.assertEqual(reply["scope"], readings[full][1], line)
            self.assertEqual(replies[reply["full"]][1], reply["scope"], line)
            self.assertEqual(replies[reply["full"]][3]["aspect"], row["aspect"])
            self.assertEqual(replies[reply["full"]][3]["time"], row["time"])
            self.assertEqual(readings[line][2][-1], readings[full][2][-1])
        self.assertIn("«ла»", " ".join(readings["а пи ас иам ти лам"][2]))
        self.assertIn("«ли»", " ".join(readings["ли ам ир но но лим"][2]))

    def test_follow_up_questions(self):
        pairs = {
            "ам ир пи ло ти. лу ролу эм?": "ам ир ролу пи лу ти эм",
            "ли ам ир пи ло ти. лу ролу эм?": "ли ам ир ролу пи лу ти эм",
            "ам ир пи ло ти. лу ли ролу эм?": "ам ир ли ролу пи лу ти эм",
            "иам там сэ пи ло рэн ам ир. лу ролу эм?": "иам там ролу сэ пи лу рэн ам ир эм",
            "ам ир ко ло там наау. ролу эм?": "ам ир ролу ко ло там наау эм",
            "ам ир пи ти. пи лу пи эм?": "ам ир пи лу пи ти эм",
            "иам там сэ пи рэн ам ир. пи пи эм?": "иам там сэ пи пи рэн ам ир эм",
            "ам ир ли пи лу ти. пи пи ти лим?": "ам ир пи лу пи ти лим",
            "ам ир пи ас иам там. пи пи ас иам там эм?": "ам ир пи пи ас иам там эм",
            "ам ир ко ло там ин тив наау. ли ко ко лам?": "ам ир ли ко ло ко там ин тив наау лам",
        }
        readings = browser(list(pairs) + list(pairs.values()) + [p+" ли." for p in pairs])
        for line, full in pairs.items():
            self.assertIsNotNone(readings[line], line)
            details = readings[line][3]
            self.assertEqual(details["kind"], "sequence")
            self.assertEqual(details["expanded"], full)
            self.assertEqual(details["aspect"], "again" if "ролу" in full else "continuing")
            self.assertEqual(details["time"], readings[full][3]["time"])
            self.assertEqual(readings[line][1], readings[full][1])
            self.assertEqual(readings[line+" ли."][1], readings[full][1])
            self.assertNotEqual(readings[line+" ли."][3]["reply"]["scope"], readings[full][1])

    def test_question_refusals(self):
        for line, row in browser((
                "ам ир пи ас иам там?", "ам ир пи ти эм эм?", "ам ир пи ти эм.",
                "ам ир пи ти? ла.", "ам ир пи ти эм? ла ли.", "ам ир пи ти эм? ла?",
                "ам ир пи ти эм ла.", "ам ир пи ти эм? а.", "ам ир пи ли пи ти эм?",
                "ам ир ролу ли пи ти эм?", "ам ир сэ ролу пи рэн иам там эм?",
                "ам ир ролу пи пи ти эм?", "ам ир пи лу би ти эм?", "ам ир пи пи лу ти эм?",
                "ам ир пи пи пи ти эм?", "и пи ам ирам лам?", "ам ир ко мэви там эм?",
                "иам ир ко там наау эм?", "ам ир пи ти. би би эм?", "ам ир пи ти. пи пи там эм?",
                "ам ир пи ти. ролу лу эм?", "ам ир пи ти. ли лу ролу эм?", "лу ролу эм?",
                "пи пи эм?", "ам ир пи ти. ам ир пи там. пи пи эм?", "и пи там эм?",
                "аа пи ам там эм? ла.", "инэ пи ам там эм? ли.", "авэ пи ам там эм? ла.")).items():
            self.assertIsNone(row, line)

    def test_motion_and_transfer_questions_from_chapter(self):
        source = (ROOT / "Вопросительные слова.md").read_text(encoding="utf-8")
        chapter = source.split("### Ещё раз", 1)[1].split("### Поправка в ответе", 1)[0]
        examples = {}
        for line in chapter.splitlines():
            parts = re.findall(r"`([а-яА-Я .]+)`", line)
            if line.startswith("| ") and len(parts) == 3:
                context, short, full = parts
                examples[f"{context.rstrip('.')}. {short}?"] = full
        self.assertGreaterEqual(len(examples), 23)
        examples["и му ло ил куа а. лу ролу эм? ла, малу."] = "и ролу му лу ил куа а эм"
        examples["а кэ ло ил эн у куа и. кэ кэ ил эн у куа и эм?"] = "а кэ ло кэ ил эн у куа и эм"
        examples["о му ло ил куа а. о му ил куа а. му лэ му эм?"] = "о му лэ му ил куа а эм"
        examples["а ки ин тив. у ки ин тив. у му ил. му му эм?"] = "у му му ил эм"
        examples["а ки ин тив. ам ир пи ти. пи пи эм?"] = "ам ир пи пи ти эм"
        for line, row in browser(examples).items():
            self.assertIsNotNone(row, line)
            self.assertEqual(row[3]["expanded"], examples[line], line)
            self.assertEqual(row[3]["kind"], "sequence")

    def test_ordinary_focus_and_replies(self):
        groups = [("actor", "о бу му ло ка ил эн а куа и"), ("action", "о му ло ка бу ил эн а куа и"),
                  ("item", "о му ло ка ил бу эн а куа и"), ("source", "о му ло ка ил эн а бу куа и"),
                  ("recipient", "о му ло ка ил эн а куа и бу")]
        examples = {f"{body}. лу ли ролу эм? ли.": (focus, body) for focus, body in groups}
        for line, row in browser(examples).items():
            focus, body = examples[line]
            self.assertIsNotNone(row, line)
            scope = row[1]
            self.assertEqual(scope["focus"], focus)
            self.assertEqual([scope[k] for k in ("actor", "item", "source", "recipient")], ["о", "ил", "а", "и"])
            self.assertTrue(scope["negative"])
            self.assertEqual(row[3]["expanded"], body.replace("му ло", "ли ролу му лу")+" эм")
            self.assertNotIn("full", row[3]["reply"])
            self.assertIn("«бу»", " ".join(row[2]))
        replies = {"и му ло ил куа а. лу ролу эм? ла, малу.": "а ролу му лу ил куа и",
                   "а кэ ил эн и куа о. кэ кэ эм? ли.": "и ли кэ кэ ил эн а куа о",
                   "а ки ло куа тив. ли ки ки эм? ли.": "и ки ло ки куа тив"}
        for line, row in browser(replies).items():
            self.assertEqual(row[3]["reply"]["full"], replies[line])

    def test_ambiguous_or_incomplete_contexts(self):
        for line, row in browser((
                "му лэ му эм?", "лу ролу эм?", "а ки ин тив. у ки ин тив. ки ки эм?",
                "о му ил куа а. о му ло ил куа а. му му эм?", "а ки ло. а ки лу. ролу эм?",
                "а ки ин тив. а ки ин там. лу ролу эм?", "а ки. а ки ка. лу ролу эм?",
                "а кэ ил. а кэ вус. кэ кэ эм?", "а му ил куа и. а му ил куа у. му лэ му эм?",
                "а му ил куа и. му му ил куа о эм?", "а му ил эн у куа и. му му ил куа и эм?",
                "а му ил бу куа и. му му ил куа и бу эм?", "а бу му ил бу. му му эм?",
                "а бу му ил. а му бу ил. лу ролу эм?", "а му ил. а му ил бу. му му эм?",
                "а му ил куа и эн у. ролу эм?", "а му ил куа. ролу эм?", "а му. лу ролу эм?",
                "а му ил. лу ролу ил эм?", "а ки ин тив. ки лэ ру эм?", "а му ил. лу му му эм?",
                "а ки. и му ил. ролу эм?", "а ки. и му ил. ко ко эм?", "а ки. и му ил. ки ки ил эм?",
                "а ки. . ки ки эм?", "ки. ки ки эм?", "а ки. ки ки эм? малу.", "а ки. ки ки эм? ла, ли.",
                "а ки. у ки. ки ки эм? ла.", "а ки ролу эм?", "а ки. о му. ки ки эм?")).items():
            self.assertIsNone(row, line)

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu/PolarityAnswers.olean").is_file(),
                         "Requires lake build Laiu.PolarityAnswers")
    def test_lean_motion_and_transfer(self):
        examples = set()

        def add(source, *queries):
            for query in queries:
                examples.add(f"{source}. {query}?")

        for actor, phase, verb, place, time in product(
                ("и", "о", "ила", "амэ"), ("", "тиа", "нэо"), ("ки", "роки", "ру"),
                ("", "куа тив", "ин там", "эн ти"), ("", "лу", "ло")):
            context = phrase(actor, "ли", phase, verb, time, place)
            add(context, "ролу эм", "лэ ли ролу лам", phrase(verb, verb, place, "эм"),
                phrase("ли", verb, "лу", verb, "лим"))
        for actor, phase, verb, item, result, focus in product(
                ("а", "у"), ("", "тиа", "нэо"), ("му", "кэ"), ("ил", "вус"), ("", "ка"), range(6)):
            slots = [actor, phrase(phase, verb, "ло", result), item, "эн о", "куа и"]
            if focus:
                slots[focus-1] += " бу"
            tail = phrase(result, "бу" if focus==2 else "", *slots[2:])
            context = phrase(*slots)
            add(context, "лу ролу эм", "ли ролу эм", phrase(verb, "лэ", verb, "эм"),
                phrase(verb, verb, tail, "эм"), phrase(verb, verb, tail, "бу эм"))
        for one, other in (
                ("а ки ло ин тив", "а ки ин тив"), ("а ки ин тив", "у ки ин тив"),
                ("а ки ин тив", "а ки ин там"), ("а ки ин тив", "у му ил куа о"),
                ("а ки ин тив", "ам ир пи ти"), ("а ки ин тив", "а ки ка ин тив"),
                ("а кэ ил", "а кэ вус"), ("о му ил куа а", "о му ло ил куа а"),
                ("о му ил куа а", "о му ил куа и"), ("о му ил куа а", "о му ил бу куа а"),
                ("о му ил куа а", "о му ил куа а бу"), ("о му ил куа а", "о ли му ил куа а"),
                ("о му ил куа а", "о му ил эн у куа а"), ("о бу му ил куа а", "о му бу ил куа а")):
            for source in (f"{one}. {other}", f"{other}. {one}"):
                add(source, "лу ролу эм", "ролу эм", "кэ кэ ил эм", "му му эм", "му лэ му эм",
                    "му му ил куа а эм", "ки ки эм", "ки ки ин тив эм", "пи пи эм")
        rows = []
        for line, result in browser(sorted(examples)).items():
            source, _, question = line.removesuffix("?").rpartition(". ")
            rows.append("|".join((source, question, result[3]["expanded"] if result else "-")))
        for text, check in zip(rows, self.lean(CONTEXT, rows), strict=True):
            self.assertEqual(check, "ok", text)
        refused = sum(text.endswith("|-") for text in rows)
        print(f"Scope · {len(rows)} context questions checked against Lean, including {refused} refusals")

    def test_meaning_in_small_worlds(self):
        cases = dict(binary())
        # A truth vector includes acting alone, in a pair and jointly with
        # everyone, and cases where two agents act on different objects.
        worlds = [(actors, range(n), lambda group, item, mask=mask: bool(mask & (1 << (group*2+item))))
                  for actors, n in product((0,1,3), range(3))
                  for mask in (range(256) if actors==3 and n==2 else (0,4,8,24,36,64,128,192,255))]
        denied = browser(text+" эм? ли." for text in cases)
        for line, row in browser(cases).items():
            self.assertIsNotNone(row, line)
            spec = cases[line]
            expected = [holds(spec, *w) for w in worlds]
            self.assertEqual([read_scope(row[1], *w) for w in worlds], expected, line)
            answer = denied[line+" эм? ли."][3]["reply"]
            self.assertEqual([read_scope(answer["scope"], *w) for w in worlds],
                             [not value for value in expected], line)

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu/PolarityAnswers.olean").is_file(),
                         "Requires lake build Laiu.PolarityAnswers")
    def test_lean_dialogues(self):
        lines = set()
        for text, spec in binary():
            verb = "сэ ко" if spec[0] else "ко"
            again = text.replace(verb, "ролу "+verb+" лу")
            continuing = text.replace(verb, verb+" ло ко")
            for body, marker, answer in product((text, again, continuing), ("эм", "лам", "лим"), ("ла", "ли")):
                lines.add(f"{body} {marker}? {answer}.")
            for short in ("лу ли ролу эм", "ко ло ко лам", "ли ко ко лим", "ролу эм"):
                lines.add(f"{text}. {short}? ли.")
        for person, answer in product(("и", "а", "ила", "о", "у", "ээ"), ("ла", "ли")):
            lines.add(f"{person} пи ас иам ти лам? {answer}.")
            lines.add(f"иам там сэ пи пи рэн {person} эм? {answer}.")
        rows = []
        for line, result in browser(sorted(lines)).items():
            self.assertIsNotNone(result, line)
            source, _, turn = line.rpartition(". ")
            question, _, word = turn.removesuffix(".").partition("? ")
            detail = result[3]
            rows.append("|".join((source, question, word, detail.get("expanded", ""), detail["reply"]["full"])))
        for text, check in zip(rows, self.lean(QUESTIONS, rows), strict=True):
            self.assertEqual(check, "ok", text)
        print(f"Scope · {len(rows)} dialogues checked against Lean")

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu/Quantifiers.olean").is_file(),
                         "Requires lake build Laiu.Quantifiers")
    def test_lean_parser(self):
        rows = set(dict(binary()))
        for a,b,v in product(range(4),range(4),range(4)):
            rows.add(phrase(neg(a),"ам ир",neg(v),"пи ас",neg(b),"иам ир"))
            rows.add(phrase(neg(a),"иам ир",neg(v),"сэ пи рэн",neg(b),"нэ ир"))
        for verb, time, phase, result, spatial in product(
                ("пи","би","бис","мил","ко","та"), ("","ло","лэ","лу"), ("","тиа","нэо"),
                ("","ка"), ("","ин там","эн тив","куа ти")):
            rows.add(phrase("авэ ли",phase,verb,time,result,"иам кам",spatial))
            rows.add(phrase("ам там сэ",phase,verb,time,result,"рэн мэви ир",spatial))
        rows.update(("и пи ам ирам", "мэви ир ко там наау", "и пи мэви ир", "ам ир ко там наау ин тив",
                     "иам ир сэ пи рэн и", "и пи ам савак", "и пи ам киур", "ам ир ли сэ ко рэн и",
                     "ам ир сэ пи рэн мэви ир наау", "ам ир пи ир ли", "и пи ам там", "том пи нэ ир"))
        # Audit every Atlas token, distinguishing extensions to the course
        # vocabulary from nouns validated by Morphology.readNounForm itself.
        atlas = standard.atlas().decode().removeprefix("window.LAIU = ").strip().removesuffix(";")
        rows.update("и пи ам " + word for word in json.loads(atlas)["words"])
        extra = {"и пи ам " + word for word, (group, _, _, base) in standard.vocabulary().items()
                 if group == "Существительные" or (group == "Производные" and base and
                     word[len(base):] in ("ри", "ур", "ас", "ив", "ум", "эвэ", "ал"))}
        rows = sorted(rows)
        readings = browser(rows)
        for (line, row), expected in zip(readings.items(), self.lean(DRIVER, rows), strict=True):
            if line in extra and expected == "-":
                self.assertEqual(row[0], line + "|all", line)
                continue
            self.assertEqual(row[0] if row else "-", expected, line)
        print(f"Scope · {len(rows)} inputs · {len(extra)} additional course nouns")
