from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import pud_handout as handout
import pud_laiu as pud


class BlindText(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cards = handout.current()

    def test_only_inputs_and_glosses(self):
        page = handout.render(self.cards)
        raw = page.split('<script id="data" type="application/json">', 1)[1].split('</script>', 1)[0]
        data = json.loads(raw)
        self.assertEqual(set(data), {"items", "words"})
        self.assertEqual(len(data["items"]), 1000)
        self.assertEqual(data["items"], [[c.digest[:16], c.form] for c in sorted(self.cards, key=lambda c: c.digest)])
        self.assertEqual(set(data["words"]), {w for c in self.cards for w in c.words})
        self.assertTrue(all(data["words"].values()))
        self.assertNotIn("sent_id", page)
        with self.assertRaises(ValueError):
            handout.data(self.cards[:1] * 2)
        with self.assertRaises(ValueError):
            handout.data([])

    def test_replay_guidance(self):
        original = pud.build()
        cards = list((pud.revisions(original,pud.STANCE) | pud.revisions(original,pud.SCOPE)).values())
        self.assertEqual(sha256(handout.GUIDE.encode()).hexdigest(),
                         "7a916e102f27653cdd793d23b125a2a8c77a85105a898473164b9cdb0198aaaa")
        self.assertEqual(sha256(handout.glossary_text(cards).encode()).hexdigest(),
                         "aa484168a6a271a0b8e58cf1eef45fd8cb299ee92b7e6de0054bd9b1731a2fc0")

    def test_partial_does_not_replace_complete_check(self):
        with TemporaryDirectory() as folder:
            answers = Path(folder) / "responses.tsv"
            header = "code\tform\treading\n"
            c = self.cards[0]
            line = f"{c.digest[:16]}\t{c.form}\tПересказ\n"
            answers.write_text(header + line, encoding="utf-8-sig")
            self.assertEqual(pud.collect(self.cards, answers, partial=True), [(c, "Пересказ")])
            cmd = [sys.executable, "-X", "utf8", pud.__file__, "--partial", answers]
            got = subprocess.run(cmd + ["--latest"], encoding="utf-8", capture_output=True, timeout=30, check=True)
            self.assertEqual(got.stdout.splitlines(), [
                pud.BACK_HEADER.replace(" ", "\t"),
                f"{c.sid}\t{c.digest[:16]}\t{c.digest}\tПересказ\t\t",
            ])
            self.assertNotEqual(subprocess.run(cmd, capture_output=True, timeout=30).returncode, 0)
            with self.assertRaises(ValueError):
                pud.collect(self.cards, answers)
            for bad in ["", line * 2, line.replace(c.form, "и ки."), line.replace("Пересказ", " ")]:
                answers.write_text(header + bad, encoding="utf-8")
                with self.assertRaises(ValueError):
                    pud.collect(self.cards, answers, partial=True)


if __name__ == "__main__":
    unittest.main()
