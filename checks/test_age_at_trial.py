"""Аудит того, какие концы интервала названы. Опыты с возрастом."""
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from expression_persons import CLEAR, PEOPLE, _profile
from number_edges import Vocabulary
from pud_handout import GUIDE, glossary_text
import pud_laiu as pud


BUILT = pud.ROOT / "Lean/.lake/build/lib/lean/Laiu/AgeAtTrial.olean"
TABLE = pud.CORPUS / "age-readings.tsv"
SINGLE = {"и", "а", "у", "о", "э", "ааа"}


def forms(who, number):
    end = f" {number} тумо"
    owner = "сул" + who
    since = f"мэту си тумоам эн викисри {owner} лурос"
    yield f"{who} вэри ло" + end
    yield f"мэс то рукул {who} вэри ло" + end
    yield f"мэс то рукул мэту си тумоам си вэрири {owner} ри ло" + end
    yield f"{since} то рукул ри ло" + end
    yield f"{since} вэлори {owner} ри" + end
    yield f"{who} вэри ло ин то там" + end


def matrix():
    v = Vocabulary()
    aliases = dict(zip(PEOPLE, PEOPLE))
    aliases.update(zip(CLEAR.values(), PEOPLE))
    for label, who in aliases.items():
        for year in range(100):
            number = v.spell(year)
            canonical = list(forms(who, number))
            # At the cutoff the person is alive, or death occurred
            # before, at or after the event (84 full years from birth).
            for j, text in enumerate(forms(label, number)):
                if who not in SINGLE:
                    yield text, "reject"
                    continue
                verdicts = []
                for death in (None, 1007, 1013, 1030):
                    end = 1100 if death is None else death
                    values = (None, 84 if end > 1013 else None, (min(1013, end) - 5) // 12,
                              84, None if death is None else (death - 5) // 12, 2)
                    n = values[j]
                    verdicts.append("-" if n is None else str(int(n == year)))
                yield text, canonical[j] + "|" + "".join(verdicts)
    for left in SINGLE:
        for right in SINGLE - {left}:
            yield f"мэту си тумоам эн викисри сул{left} лурос вэлори сул{right} ри коти тумо", "reject"


DRIVER = r"""
import Laiu.AgeAtTrial
open Laiu.AgeAtTrial

def inspect (ws : Words) : String := Id.run do
  let some item := parse ws | return "reject"
  let mut verdict := ""
  for death in [none, some 1007, some 1013, some 1030] do
    let l : Life := ⟨5,death,[(125,149)]⟩
    let s : Scene := ⟨1100,fun p => if p == item.who then [l] else [],[1013]⟩
    let v := match evaluate ws s with
      | none => "-"
      | some true => "1"
      | some false => "0"
    verdict := verdict ++ v
  return String.intercalate " " item.render ++ "|" ++ verdict

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect (row.trimAscii.toString.splitOn " "))
"""


class AgeAtTrial(unittest.TestCase):
    def test_age_seams(self):
        v = Vocabulary()
        phrases = [s for who in ("у", "о") for n in range(100) for s in forms(who, v.spell(n))]
        self.assertEqual(len(set(map(_profile, phrases))), 1200)
        joins = [sum(x[-1] == y[0] for s in phrases[i::6]
                     for x, y in zip(s.split(), s.split()[1:])) for i in range(6)]
        self.assertEqual(joins, [66, 66, 66, 66, 22, 0])

    def test_blind(self):
        self.assertEqual(sha256(TABLE.read_text(encoding="utf-8").encode()).hexdigest(),
                         "8b30b7877b58596d1e1789174f13b968ccfe8a4ff937348bfd25b63f7054d4c0")
        rows = list(pud.read(TABLE, "key digest form reading"))
        self.assertEqual(len(rows), 12)
        stock, terms = pud.inventory(), pud.glossary()
        forms_tested = dict(matrix())
        for batch in (0, 1):
            cards = []
            for j in range(6):
                key, digest, text, _ = rows[6*batch+j]
                self.assertEqual(key, f"age{batch+1}-{j+1}")
                c = pud.card(3001+6*batch+j, key, text, terms, stock)
                self.assertEqual(digest, c.digest)
                self.assertNotEqual(forms_tested[text.removesuffix(".")], "reject")
                cards.append(c)
            self.assertEqual([c.beats for c in cards], [10, 14, 24, 25, 26, 13])
            guide = GUIDE + "\n\n" + glossary_text(cards)
            self.assertEqual(sha256(guide.encode()).hexdigest(),
                             "90e42e67fbb5e187bb848e8bf3680958f9ba53219c4f21bea3d4b6c6beeb4728")

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.AgeAtTrial")
    def test_intervals(self):
        cases = dict(matrix())
        self.assertEqual(len(cases), 11430)
        self.assertEqual(sum(v != "reject" for v in cases.values()), 4200)
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "Probe.lean"
            source.write_text(DRIVER, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=pud.ROOT / "Lean",
                                 input="\n".join(cases)+"\n", capture_output=True, timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (text, expected), result in zip(cases.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(expected, result, text)
