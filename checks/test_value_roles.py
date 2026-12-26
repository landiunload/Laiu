"""Владелец и носитель чувства проверяются на разных лицах."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from expression_persons import PEOPLE, CLEAR
import pud_laiu as pud
import pud_sounds as sound
import trial_lexicon
import trial_usage
import value_roles as value


BUILT = pud.ROOT / "Lean/.lake/build/lib/lean/Laiu/ValueRolesTrial.olean"
TABLE = pud.CORPUS / "value-readings.tsv"


def cases():
    persons = dict(zip(PEOPLE, PEOPLE))
    persons.update(zip(CLEAR.values(), PEOPLE))
    owners = {prefix + word: person for word, person in persons.items() for prefix in ("сул", "си ")}
    endings = {"": "?"} | {" куа " + s: p for s, p in persons.items()} | {
        " ин вим " + s: p for s, p in owners.items()}
    for role in ("киэвэ", "пумэвэ"):
        for stem, owner in owners.items():
            first = f"{role} {stem} ри мэли"
            for rest, who in endings.items():
                yield first + rest, f"{role} {owner} {who}"
            for rest in ("куа", "куа сули", "куа и куа а", "ин вим", "ин вим а", "ин вим си",
                         "ин вим сула куа и", "ин вим си и сула", "куа и ин вим сула", "ин сули"):
                yield f"{first} {rest}", "-"
    for prefix in ("", "си ", "сул"):
        for person in persons:
            yield f"пумур {prefix}{person} ри мэли", "-"
            yield f"и му ил куа {prefix}{person}", "-"


DRIVER = """
import Laiu.ValueRolesTrial
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (Laiu.ValueRolesTrial.toLine (row.trimAscii.toString.splitOn " "))
"""


class ValueRoles(unittest.TestCase):
    def test_two_readers_per_set(self):
        self.assertEqual(sha256(TABLE.read_text(encoding="utf-8").encode()).hexdigest(),
                         "3727d9a2f0973814523b43ccc14ca0f490170845b894962f3d4473638a678683")
        rows = list(pud.read(TABLE, "key digest form target first second"))
        self.assertEqual(len(rows), 32)
        stock = pud.inventory()
        terms = trial_usage.dictionaries(trial_lexicon.build()["entries"])
        glossary = terms["PUD"] | terms["Стол"] | terms["TALK"]
        for batch, digest in zip([rows[:16], rows[16:]], [
                "e235e60c2984cbc7b00cede79cfe4da2217906c81f5bbfa2daece612d4588c00",
                "32207cc0ac27fd39151d2c05e66e84b59cc07302de8481a56fcda2cf905a622f"], strict=True):
            hints = {}
            for i, (key, checksum, form, *_) in enumerate(batch, 1):
                c = pud.card(i, key, form, glossary, stock)
                self.assertEqual(c.digest, checksum)
                for w in c.words:
                    hints[w] = " / ".join(t for t in (stock.get(w, {}).get("d"), glossary.get(w)) if t)
                accepted = key in ("П1", "К2", "К3", "О2", "О3") or key[0] in "ВС"
                self.assertEqual(value.parse(form.removesuffix(".")) is not None, accepted)
            guide = trial_usage.GUIDE + "\n\n" + "".join(f"{w}\t{hints[w]}\n" for w in sorted(hints))
            self.assertEqual(sha256(guide.encode()).hexdigest(), digest)

    def test_independent_positions_and_unknown(self):
        base = "пумэвэ сули ри мэли"
        undecided = value.parse(base)
        self.assertIsNone(undecided.valuer)
        self.assertTrue(all(undecided.admits("и", who) for who in PEOPLE))
        self.assertFalse(undecided.admits("а", "и"))
        known = value.parse(base + " ин вим сула")
        self.assertEqual(known, value.parse(base + " куа а"))
        self.assertTrue(known.admits("и", "а"))
        self.assertFalse(known.admits("и", "и"))
        self.assertFalse(known.admits("а", "и"))
        self.assertEqual(value.render(known), base + " ин вим сула")
        self.assertEqual(value.render(undecided), base)
        for text in ("", base + " куа сии", "пумэвэ сули ри мэли куа ?", "пумэвэ  сули ри мэли",
                     "и мил пумэвэ сули", "пумэвэ и ри мэли", "пумэвэ си сули ри мэли"):
            self.assertIsNone(value.parse(text))

    def test_recover_and_measure(self):
        parsed = Counter()
        for text, expected in cases():
            frame = value.parse(text)
            if expected == "-":
                self.assertIsNone(frame, text)
                continue
            self.assertEqual(frame.line(), expected)
            self.assertEqual(value.parse(value.render(frame)), frame)
            parsed[frame] += 1
        self.assertEqual(len(parsed), 364)
        self.assertEqual(sum(parsed.values()), 4408)
        # Five vowel roots plus inclusive and exclusive first-person forms.
        self.assertEqual({value._profile(p) for p in PEOPLE}, {"и", "а", "у", "о", "э", "ила", "инэ"})
        for heart in (False, True):
            self.assertEqual(value.measure(heart), (338, 2 * 7 * 7, 338))

    def test_degree_and_interrupted_utterance_are_outside_matrix(self):
        forbidden = sound.avoided()
        stock = pud.inventory()
        self.assertNotEqual(stock["мэли"]["d"], stock["мээли"]["d"])
        for heart in (False, True):
            for loss in (False, True):
                counts = Counter()
                for role in value.ROLES:
                    for owner in PEOPLE:
                        for valuer in PEOPLE:
                            text = value.render(value.Judgment(role, owner, valuer), heart=heart, loss=loss)
                            other = text.replace("мэли", "мээли")
                            self.assertIsNone(value.parse(other))
                            self.assertEqual(value._profile(text), value._profile(other))
                            if not heart and valuer == "а":
                                cut = text.removesuffix(" а")
                                self.assertIsNone(value.parse(cut))
                                self.assertEqual(value._profile(text), value._profile(cut))
                            for run in sound.groups(text):
                                counts["joins"] += sum(a[-1] == b[0] for a, b in zip(run, run[1:]))
                                for i in range(len(run)):
                                    for n in range(1, min(4, len(run) - i) + 1):
                                        self.assertNotIn(sound.flat("".join(run[i:i+n])), forbidden)
                self.assertEqual(counts["joins"], 338 if heart else 78)

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.ValueRolesTrial")
    def test_lean(self):
        matrix = dict(cases())
        self.assertEqual(len(matrix), 5282)
        with TemporaryDirectory() as work:
            source = Path(work) / "Probe.lean"
            source.write_text(DRIVER, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=pud.ROOT / "Lean",
                                 input="\n".join(matrix)+"\n", capture_output=True, timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (text, expected), result in zip(matrix.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(result, expected, text)
