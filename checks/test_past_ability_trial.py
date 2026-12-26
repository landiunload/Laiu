"""PUD 751. Способность в прошлом, возможный результат и фактический исход."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import ability_lesson as lesson
from expression_persons import CLEAR, PEOPLE, normalize_word


LEAN = Path(__file__).resolve().parents[1] / "Lean"
MODULE = LEAN / ".lake/build/lib/lean/Laiu/PastAbilityTrial.olean"
PROBE = """
import Laiu.PudAbilityTrial
open Laiu.PastAbilityTrial
open Laiu.PudAbilityTrial (Event)

def scenarios : List (List Stage) :=
  [[], [.absent], [.unfinished], [.finished], [.absent,.unfinished],
   [.absent,.finished], [.unfinished,.finished], [.absent,.unfinished,.finished]]

def describe (ws : Words) : String := Id.run do
  let some r := read ws | return "-"
  let mut verdicts := ""
  for alternatives in scenarios do
    for actual in [Stage.absent,.unfinished,.finished] do
      verdicts := verdicts ++ if r.evaluate alternatives actual then "1" else "0"
  return String.intercalate " " ([r.task.who.word, r.task.verb.word] ++
    r.task.item.words ++ [verdicts])

def pilot (ws : Words) : String := Id.run do
  let some r := Laiu.PudAbilityTrial.parse ws | return "-"
  let e := r.event
  let mut verdicts := ""
  for alternatives in scenarios do
    for actual in [Stage.absent,.unfinished,.finished] do
      let options := fun x : Event => if x == e then alternatives else []
      let outcome := fun x : Event => if x == e then actual else Stage.absent
      let some result := Laiu.PudAbilityTrial.check ws options outcome | return "no result"
      verdicts := verdicts ++ if result then "1" else "0"
  return s!"{e.sundayMorning} {e.officers} {e.years} {e.duringAct} {verdicts}"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let words := row.trimAscii.toString.splitOn " "
    if let "@" :: ws := words then IO.println (pilot ws) else IO.println (describe words)
"""


def truth(mode, negative, completed):
    # A query denotes a set of histories. Negate inside by complementing
    # that set, and outside by testing disjointness instead of intersection.
    histories = range(3)
    goal = {2} if completed else {1, 2}
    if negative:
        goal = set(histories) - goal
    bits = []
    for count in range(4):
        for choices in combinations(histories, count):
            for actual in histories:
                if mode == "fact":
                    value = actual in goal
                else:
                    value = goal.isdisjoint(choices) == (mode == "unable")
                bits.append(str(int(value)))
    return "".join(bits)


def cases():
    persons = sorted(set(PEOPLE) | set(CLEAR.values()))
    tasks = (("ко", "там"), ("кэ", "ил"))
    for actor, (verb, item), mode, negative, result, mark in product(
            persons, tasks, ("fact", "able", "unable"), (False, True), (False, True), ("", "ас ")):
        head = {"fact": "", "able": "лип ло ", "unable": "ли лип ло "}[mode]
        action = ("ли " if negative else "") + verb
        tail = ("ка " if result else "") + mark + item
        expected = f"{normalize_word(actor)} {verb} {item} {truth(mode, negative, result)}"
        for time in (("ло ",) if mode == "fact" else ("", "ло ")):
            yield f"{actor} {head}{action} {time}{tail}", expected


# Outside this projection, including valid clauses in other tenses and moods.
OUTSIDE = (
    "и лип ло ка ко там", "и лип ло ка ко ка там", "и лип ло ко лу ка там",
    "и лип ко там", "и лип лу ко ка там", "и ко ка там", "и ко лэ ка там",
    "и лип ло ко ка", "и ко ло ка", "и лип ло ко ка там эм", "и лип ло ко там ка",
    "и лип ло ко ка ка там", "и лип ло ко ка там ин тив", "и лип ло ко ко там",
    "и лип ло тиа ко там", "и лип ло ролу ко там", "и лип ло тэ а ко ка там эт",
    "и тал ло ко ка там", "и ми ло ко ка там", "и тил ло ко ка там", "и мэру ло ко ка там",
)


def pilot():
    years = {"кати": 1, "кити": 2, "отом": 50, "отом коти": 53, "оким оти": 84}
    for morning, plural, amount, act, mode, neg, result in product(
            (False, True), (False, True), years, (False, True),
            ("fact", "able", "unable"), (False, True), (False, True)):
        actor = "пэкуам" if plural else "пэку"
        head = {"fact": "", "able": "лип ло ", "unable": "ли лип ло "}[mode]
        verb = ("ли " if neg else "") + ("косу ло" if mode == "fact" else "косу")
        patient = f"ир тэ тэр вэри ло {amount} тумо эт"
        text = ("ин пур си туно " if morning else "") + actor + " " + head + verb
        text += (" ка " if result else " ") + patient + (" ин копу" if act else "")
        frame = f"{morning} {plural} {years[amount]} {act}".lower()
        yield "@ " + text, frame + " " + truth(mode, neg, result)


class PastAbilityTrial(unittest.TestCase):
    def verify(self, matrix):
        with TemporaryDirectory() as work:
            source = Path(work) / "Probe.lean"
            source.write_text(PROBE, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=LEAN,
                                 input="\n".join(matrix) + "\n", capture_output=True,
                                 timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (row, expected), result in zip(matrix.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(result, expected, row)

    def test_materials(self):
        readings = lesson.pud.latest_reviews(lesson.pud.build(), through=lesson.pud.REPEAT)
        item, = (c for c, *_ in readings if c.position == 751)
        self.assertEqual(item.sid, "n02002007")
        rows = lesson.cards()
        self.assertEqual(rows["01"], item.form)
        self.assertEqual(rows["06"], item.form.replace("лип ло косу", "косу ло ка"))
        self.assertEqual(rows["10"], item.form.replace("косу", "косу ка"))
        for key, costs in (("01", (28, 59)), ("06", (28, 58)), ("10", (29, 61))):
            self.assertEqual((sum(c in lesson.pud.VOWELS for c in rows[key]),
                              sum(c.isalpha() for c in rows[key])), costs)
        plain, taught = lesson.prompt(), lesson.prompt(taught=True)
        self.assertEqual((len(plain), len(lesson.NOTE), len(taught)), (1401, 164, 1566))
        hashes = ("79b4e50464a6ecffe7d9fab156d715769fc03c876a9c2589d1d050fe7e3759b9",
                  "42732aca0659946313721c2942fcd5bef7a1d72a7613c4816673b606d6f633b3",
                  "44f625829b2eb9193d0a87fcfb6d277040389b653d28296af5906419e31f9aff")
        for text, expected in zip((plain, taught, lesson.ARCHIVE.read_text(encoding="utf-8")), hashes, strict=True):
            self.assertEqual(sha256(text.encode()).hexdigest(), expected)

    @unittest.skipUnless(MODULE.with_name("PudAbilityTrial.olean").is_file(), "Сначала lake build Laiu.PudAbilityTrial")
    def test_past_ability_and_outcome(self):
        matrix = dict(cases())
        self.assertEqual(len(matrix), 1520)
        self.assertEqual(len(set(matrix.values())), 13 * 2 * 12)
        matrix.update(dict.fromkeys(OUTSIDE, "-"))
        self.assertEqual(len(matrix), 1541)
        self.verify(matrix)

    @unittest.skipUnless(MODULE.with_name("PudAbilityTrial.olean").is_file(), "Сначала lake build Laiu.PudAbilityTrial")
    def test_pilot(self):
        rows = lesson.cards()
        matrix = dict(pilot())
        self.assertEqual(len(matrix), 480)
        ordinary = dict(cases())
        for key, text in rows.items():
            if key in {"01", "06", "10"}:
                self.assertIn("@ " + text[:-1], matrix)
            else:
                self.assertIn(text[:-1], ordinary)
        form = "@ " + rows["01"][:-1]
        for old, changed in (("туно", "тумлэ"), ("лип ло", "лип лу"), ("лип", "тал"),
                             ("ло косу", "ло ка косу"), ("ир", "ур"), ("тэр", "и"),
                             ("вэри ло", "вэри"), ("отом коти", "коти отом"),
                             ("тумо", "тум"), (" эт", ""), ("ин копу", "копу"), ("пэкуам", "пэкуамам")):
            matrix[form.replace(old, changed)] = "-"
        self.assertEqual(len(matrix), 492)
        self.verify(matrix)
