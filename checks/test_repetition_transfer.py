"""Перенос правила продолжения в PUD и смена его области в простых сообщениях."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from expression_persons import PEOPLE, CLEAR, _profile
import repetition_transfer as t


BUILT = t.pud.ROOT / "Lean/.lake/build/lib/lean/Laiu/RepeatScopeTrial.olean"
DRIVER = """
import Laiu.RepeatScopeTrial
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (Laiu.RepeatScopeTrial.toLine (row.trimAscii.toString.splitOn " "))
"""


def cases():
    persons = dict(zip(PEOPLE, PEOPLE))
    persons.update(zip(CLEAR.values(), PEOPLE))
    matrix = {}
    for (who, subject), op, act, time in product(persons.items(), t.OPERATORS, t.ACTIONS, t.TIMES):
        head = f"{who} {op}" + (" "+time if time else "")
        frame = f"{subject} {op} {time or '_'} {act}"
        for tail, layer in [(act, "plain"), (op+" "+act, "modal"), (act+" "+act, "action")]:
            matrix[head+" "+tail] = frame+" "+layer
        matrix[f"{head} {op} {act} {act}"] = "-"
        matrix[f"{head} {act} {op}"] = "-"
        if time:
            matrix[f"{who} {op} {op} {time} {act}"] = "-"
    return matrix


class Transfer(unittest.TestCase):
    def test_latest_uses_ordered_forms_and_uncoached_answers(self):
        trial = {c.position: c for c in t.materials()}
        answers = {int(n): plain for n, _, _, plain, _ in t.pud.read(
            t.pud.CORPUS / "repeat-transfer.tsv", "position digest form control taught")}
        latest = {c.position: (c, reading, status) for c, reading, status, _ in
                  t.pud.latest_reviews(t.pud.build(), through=t.pud.REPEAT)}
        for n in (84, 260):
            self.assertEqual(latest[n], (trial[n], answers[n], "риск"))

    def test_orders(self):
        for first, second in [("и тил ло тил ки", "и тил ло ки ки"),
                              ("а лип лу лип мит", "а лип лу мит мит")]:
            a, b = map(t.parse, (first, second))
            self.assertEqual((a.scope, b.scope), ("modal", "action"))
            self.assertNotEqual(a, b)
            self.assertEqual((a.render(), b.render()), (first, second))
        for bad in ("и тил тил лу киран", "и тил лу тил", "и тил лу тил ки ки", "и тил лу тил ло ки",
                    "и тил лу ми ки", "и тил лу ки тил", "и ми ми", "и ми тэ ми эт"):
            self.assertIsNone(t.parse(bad), bad)
        self.assertEqual(t.parse("и тил лу тил киран").scope, "modal")

    def test_blind_packets(self):
        def digest(text):
            return sha256(text.encode()).hexdigest()

        cards = t.materials()
        self.assertEqual(len(cards), 20)
        self.assertEqual(digest(t.sheet(cards)), "eb4690b0dd8ec6d73989b98c796740129da1911c82ba8dadaf2a32b3dbf0eb3c")
        for taught, length, checksum in (
            (False, 4466, "8ab56e78b51922bd6eb5f851796be53b3feb5308fda60f61fe9e3b273bbe50cb"),
            (True, 4766, "e6f6477f7f9f3449191c4098580f1832b912c228602dc664b1bd801d9f62cd9e"),
        ):
            guide = t.guide(cards, taught)
            self.assertEqual((len(guide), digest(guide)), (length, checksum))
        corpus = [c for c in cards if c.position in t.REPEATS]
        self.assertEqual((sum(len(c.words) for c in corpus), sum(c.beats for c in corpus),
                          sum(c.labels for c in corpus)), (246, 388, 12))
        path = t.pud.CORPUS / "repeat-transfer.tsv"
        self.assertEqual(digest(path.read_text(encoding="utf-8")),
                         "7cc93deb0abafba72b37a8227fc6cd6b9b3a68399d898e094b75c961e8360aa2")
        responses = list(t.pud.read(path, "position digest form control taught"))
        blind = {}
        for c, (pos, checksum, form, *readings) in zip(cards, responses, strict=True):
            self.assertEqual((str(c.position), c.digest, c.form), (pos, checksum, form))
            if c.position in t.REPEATS or 1001 <= c.position <= 1004:
                for i, reading in enumerate(readings):
                    key = digest(f"{c.position:04d} {reading}")[:10]
                    self.assertNotIn(key, blind)
                    blind[key] = (c.position, i)
        for i, checksum in enumerate((
            "74c3507d5ce80deea8715b98882a033bb551622825545239daf7a5d2c21874d2",
            "47ca6f2b4bf0206cc4f1ace7a18aaeaf931cba3a71d6d619508838d2c840b1a6",
        )):
            text = t.HEADER + "".join(f"{r[1][:16]}\t{r[2]}\t{r[i+3]}\n" for r in responses)
            self.assertEqual(digest(text), checksum)
        path = t.pud.CORPUS / "repeat-transfer-grades.tsv"
        self.assertEqual(digest(path.read_text(encoding="utf-8")),
                         "2b99004e0ebaa002478033b2a57ca8de67641de8f71c50e0a891bddc8cef4e99")
        grades = {}
        goals = {}
        for (code, target, grade, note), expected in zip(t.pud.read(path, "code target grade note"),
                                                         sorted(blind), strict=True):
            self.assertEqual(code, expected)
            pos, side = blind[code]
            self.assertEqual(goals.setdefault(pos, target), target)
            self.assertIn(grade, ["явно", "близко", "неясно", "сдвиг"])
            grades[pos, side] = grade
        self.assertEqual(len(grades), 26)
        self.assertEqual({pos for (pos,i), grade in grades.items() if not i and grade == "явно"}, {260,318})
        self.assertEqual(sum(i and g == "явно" for (_,i), g in grades.items()), 13)

    def test_matrix(self):
        matrix = cases()
        self.assertEqual(len(matrix), 19*5*3*(4*3+3+4+4))
        for words, expected in matrix.items():
            found = t.parse(words)
            self.assertEqual(found.line() if found else "-", expected, words)
            if found:
                self.assertEqual(t.parse(found.render()), found)
        for persons, count in [(PEOPLE, 7), (CLEAR.values(), 13)]:
            profiles = {_profile(w) for w, row in matrix.items() if row != "-" and w.split()[0] in persons}
            self.assertEqual(len(profiles), count*5*3*4*3)
        # A dropped copy changes the meaning without leaving the language.
        for words in ("и тил лу тил ки", "и тил лу ки ки", "и тил лу ки"):
            self.assertIsNotNone(t.parse(words))
        self.assertEqual(len({t.parse(w) for w in ("и тил лу тил ки", "и тил лу ки ки", "и тил лу ки")}), 3)

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.RepeatScopeTrial")
    def test_lean(self):
        matrix = cases()
        with TemporaryDirectory() as work:
            source = Path(work) / "Probe.lean"
            source.write_text(DRIVER, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=t.pud.ROOT / "Lean",
                                 input="\n".join(matrix)+"\n", capture_output=True, timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (text, expected), result in zip(matrix.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(result, expected, text)
