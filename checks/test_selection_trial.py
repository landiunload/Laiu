"""TALK 013/038. Восстановление признака и предмета в общей сцене."""
from itertools import permutations, product
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest

import dialogue_release
import selection_lesson
from test_input_relations import BUILT, ROOT, run
from test_selection_words import QUALITIES


PROBE = """
import Laiu.SelectionTrial
open Laiu Laiu.SelectionTrial Laiu.QuestionContextReview

private def numbers (s : String) := (s.splitOn " ").filterMap String.toNat?

def main : IO Unit := do
  let input ← IO.getStdin
  let asked : Scene := ⟨⟨1,2,7⟩,8⟩
  let answer := asked.reverse
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let ctx :: question :: reply :: rest := row.trimAscii.toString.splitOn "|"
      | throw (IO.userError row)
    let [count,x,y,t,id] := numbers ctx | throw (IO.userError ctx)
    let now : Scene := ⟨⟨x,y,t⟩,id⟩
    let live : Pending := match count with
      | 0 => .zero
      | 1 => .one asked (question.splitOn " ")
      | _ => .many asked
    let ws := reply.splitOn " "
    match rest with
    | [request,n] =>
      let prior := List.replicate n.toNat! (answer, request.splitOn " ")
      let result := answerOffer prior live now ws
      IO.println ((result.map fun (item,w) => item.word ++ " " ++ w).getD "?")
    | [noun,distance,group,gesture,visible,whereAt] =>
      let scene := if whereAt == "here" then answer else asked
      let i : Indication := ⟨scene,noun,numbers group,
        if distance == "far" then .far else .near,numbers gesture⟩
      let truth := check live now i ws fun claim => (numbers visible).contains claim.object
      match resolve live now i ws, truth with
      | none, none => IO.println "?"
      | some c, some b =>
        if c.asked != asked then throw (IO.userError row)
        IO.println s!"{c.subject.word} {c.verb.word} {c.object} {b}"
      | _,_ => throw (IO.userError row)
    | _ => throw (IO.userError row)
"""

ACTIVE = "1 2 1 7 8"


def quality(request, question):
    for (x, y), item in product(permutations(QUALITIES, 2), ("ил", "вус")):
        q = f"эмас эн {x} эла {y}"
        for reply in (x, y, "ла", x + " на " + y):
            answer = f"{item} {reply}" if reply in {x, y} else "?"
            yield (ACTIVE, q, reply, request.replace("ил", item), "1"), answer
    for bad in ("мо му ил", "мо му ил куа а", "мо кэ ил куа и", "му ил куа и",
                "мо му ил бу куа и", "мо ли му ил куа и", "мо му лу ил куа и"):
        yield (ACTIVE, question, "пар", bad, "1"), "?"
    for bad in ("эмас эн пар эу нар", "эмас эн пар эла пар", "эмас а ми"):
        yield (ACTIVE, bad, "пар", request, "1"), "?"
    for reply in ("ли", "ал", "пар эла нар", "то"):
        yield (ACTIVE, question, reply, request, "1"), "?"
    for n in ("0", "2"):
        yield (ACTIVE, question, "нар", request, n), "?"


def subsets(size):
    for mask in range(2**size):
        yield " ".join(str(i + 1) for i in range(size) if mask & (1 << i)) or "-"


def pointing(question, reply, count_question):
    groups = [*subsets(3), "1 1", "3 2 3"]
    targets = [*subsets(4), "2 2", "2 3 2"]
    for group, gesture, visible in product(groups, targets, subsets(3)):
        members = set(group.split()) - {"-"}
        hit = members.intersection(gesture.split())
        expected = "?"
        if len(members) >= 2 and len(hit) == 1:
            obj, = hit
            expected = f"а пи {obj} " + str(obj in visible.split()).lower()
        yield (ACTIVE, question, reply, "ари", "far", group, gesture, visible, "here"), expected
    baseline = ("ари", "far", "1 2", "2", "1 2", "here")
    for bad in (count_question, "эмас а пи", "эмас эн ари а пи", "эмас эн тамам а пи"):
        yield (ACTIVE, bad, reply, *baseline), "?"
    for bad in ("воу", "вом", "то", "во во", "кити", "ла"):
        yield (ACTIVE, question, bad, *baseline), "?"
    yield (ACTIVE, question, reply, *baseline[:-1], "stale"), "?"
    yield (ACTIVE, "эмас эн тамам и ко", "то", "там", "near", *baseline[2:]), "и ко 2 true"
    yield (ACTIVE, "эмас эн ариам амэ пи", reply, *baseline), "аа пи 2 true"


def matrix(deck):
    request, question = deck[13]
    group, reply = deck[38]
    yield from quality(request, question)
    yield from pointing(group, reply, deck[39][0])
    for ctx in product((0, 1, 2), (2, 3), (1, 3), (7, 9), (8, 9)):
        state = " ".join(map(str, ctx))
        if state != ACTIVE:
            yield (state, question, "нар", request, "1"), "?"
            yield (state, group, reply, "ари", "far", "1 2", "2", "1 2", "here"), "?"


class SelectionTrials(unittest.TestCase):
    def test_blind_assignment(self):
        lesson = selection_lesson
        plain, taught = lesson.prompt(), lesson.prompt(taught=True)
        self.assertEqual(taught, plain.replace("\nСловарь\n", "\n" + lesson.NOTE + "\nСловарь\n"))
        self.assertEqual((len(plain), len(lesson.NOTE), len(taught)), (1728, 264, 1993))
        hashes = ("94449e41bb13b251d252006a7a1ae294837328d9e55a41ff9bab69b50b31e4f6",
                  "8c2ad0d8410b31049759e755219fed177cf186d63510c0788ea6bab2a7479786",
                  "3c89c6d6fa8c15a956b806fc8d83075e87c36de8c4998ed238cba659043e3628")
        archive = lesson.ARCHIVE.read_text(encoding="utf-8")
        for value, expected in zip((plain, taught, archive), hashes, strict=True):
            self.assertEqual(sha256(value.encode()).hexdigest(), expected)
        lines = archive.splitlines()[1:]
        self.assertEqual(len(lines), 12)
        for index, row in enumerate(lines, 1):
            key, text, first, second = row.split("\t")
            self.assertEqual(key, f"{index:02d}")
            self.assertIn(key + " " + text, plain)
            for answer in (first, second):
                self.assertTrue(answer)
                self.assertNotIn(answer, taught)

    def test_examples_follow_the_deck(self):
        practice = (ROOT / "Корпус/Практика разговоров.md").read_text(encoding="utf-8")
        study = practice.split("## Что именно выбирают в 013, 038 и 078\n")[1].split("### Как проверяется")[0]
        deck = {p.number: (p.a, p.b) for p in dialogue_release.build()}
        blocks = re.findall(r"^\*\*(\d{3}) · [^\n]+?\*\* · (\d+) долей, (\d+) букв\n"
                            r"\n— `([^`]+)` [^\n]+\n\n— `([^`]+)`", study, re.M)
        self.assertEqual([int(row[0]) for row in blocks], [13, 38, 78])
        for n, beats, letters, a, b in blocks:
            self.assertEqual((a, b), deck[int(n)])
            self.assertEqual(int(beats), sum(c in dialogue_release.VOWELS for c in a + b))
            self.assertEqual(int(letters), sum(c.isalpha() for c in a + b))

    @unittest.skipUnless((BUILT / "SelectionTrial.olean").is_file(), "Сначала lake build Laiu.SelectionTrial")
    def test_selection(self):
        deck = {p.number: (p.a[:-1], p.b[:-1]) for p in dialogue_release.build()}
        self.assertEqual(deck[13], ("мо му ил куа и", "эмас эн пар эла нар"))
        self.assertEqual(deck[38], ("эмас эн ариам а пи", "во"))
        rows = {"|".join(row): expected for row, expected in matrix(deck)}
        self.assertEqual(len(rows), 1056 + 16 + 1440 + 13 + 94)
        with TemporaryDirectory() as work:
            source = Path(work) / "SelectionProbe.lean"
            source.write_text(PROBE, encoding="utf-8")
            turns = [selection_lesson.utterances(card) for card in selection_lesson.cards()]
            request, choice = turns[2]
            cold = (ACTIVE, choice, "нар", request, "1")
            self.assertEqual(rows["|".join(cold)], "вус нар")
            # The probe adds a hypothetical third turn only in the two
            # quality cases. An absent request cannot fix a referent.
            rows["|".join((ACTIVE, *turns[6], "ул", "-", "0"))] = "?"
            for index, stem, distance, group, targets, visible, result in (
                    (4, "там", "far", "1 2 3", "2", "1 2", "а пи 2 true"),
                    (8, "тив", "near", "4 5", "4 5", "4 5", "?"),
                    (11, "тив", "far", "6 7", "-", "6", "?")):
                row = (ACTIVE, *turns[index-1], stem, distance, group, targets, visible, "here")
                rows["|".join(row)] = result
            results = run(["lake", "env", "lean", "--run", str(source)], rows, ROOT / "Lean")
        for (text, expected), found in zip(rows.items(), results, strict=True):
            self.assertEqual(found, expected, text)
