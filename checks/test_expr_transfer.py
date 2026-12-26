from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import expr_transfer as trial
import pud_laiu as pud


class Transfer(unittest.TestCase):
    def test_blind_packets(self):
        self.assertEqual(sha256(trial.SOURCE.read_text(encoding="utf-8").encode()).hexdigest(),
                         "6583512d4756a75f4e9bde07aa9910495aa9580d46c1a7898e1521be170ae4bc")
        cards = trial.cards()
        self.assertEqual(sum(c.beats for c in cards), 118)
        self.assertEqual(len(trial.LESSON), 435)
        for taught, digest in [(False, "70c1ab8ca609da2b35ea63e6bbdbbd2ac0c719d612a745448f9c4c6d5f91d5b6"),
                               (True, "854d7c23028b5fee72f09edd06fcbc774db59c391e39459343e004784a20ba31")]:
            self.assertEqual(sha256(trial.instructions(cards, taught).encode()).hexdigest(), digest)
        stream = StringIO()
        pud.blind(cards, stream)
        payload = stream.getvalue().splitlines()
        self.assertEqual(payload, ["code\tform\treading"] +
                         [f"{c.digest[:16]}\t{c.form}\t" for c in sorted(cards, key=lambda x: x.digest)])
        rows = list(pud.read(trial.SOURCE, "key digest form target cold lesson"))
        with TemporaryDirectory() as tmp:
            returned = Path(tmp) / "answers.tsv"
            for index in (4, 5):
                by_code = {row[1][:16]: row[index] for row in rows}
                filled = [payload[0]] + [line + by_code[line[:16]] for line in payload[1:]]
                returned.write_text("\n".join(filled), encoding="utf-8")
                self.assertEqual(pud.collect(cards, returned), [(c, row[index]) for c, row in zip(cards, rows, strict=True)])
