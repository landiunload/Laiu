from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import covered_risks as audit
import pud_laiu as pud


class CoveredRisks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = audit.select(pud.build())

    def test_exact_inputs(self):
        self.assertEqual(sha256(audit.GUIDE.encode()).hexdigest(),
                         "abc3cc0d6d5667920cbbdbc319f4b912786fac309c55b8496110bf3ea3bb258f")
        for which, digest in [("first", "e252ccc20c503480106d4dc554641eec02f99f3662dda4c394e63af9149e2273"),
                              ("second", "fa9edb8a3a0c234576237d59a76611b68e806c30bdb256e74a99296cc8547686")]:
            result = subprocess.run([sys.executable, "-X", "utf8", audit.__file__, "--blind", which],
                                    encoding="utf-8", capture_output=True, timeout=30, check=True)
            self.assertEqual(sha256(result.stdout.encode()).hexdigest(), digest)

    def test_two_passes(self):
        self.assertEqual(Counter(t for _, t, _ in self.rows), {"ядро": 160, "риск": 97})
        labels = audit.marked(self.rows)
        self.assertEqual(Counter(a for _, _, a, b in labels if a == b),
                         {"слово": 37, "логика": 14, "роль": 16, "время": 10, "счёт": 6, "контекст": 7, "имя": 1})
        self.assertEqual([c.position for c, _, a, b in labels if a != b], [102, 185, 487, 544, 816, 821])

    def test_stale_note_or_form(self):
        raw = audit.ANNOTATIONS.read_text(encoding="utf-8")
        self.assertEqual(sha256(raw.encode()).hexdigest(),
                         "6b491bef8c72adb650ea0a085ad593e9427378dc94a3b348fce105073fe607d4")
        lines = raw.splitlines()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "tags.tsv"
            for index in range(6):
                fields = lines[1].split("\t")
                fields[index] = "неизвестно"
                path.write_text("\n".join([lines[0], "\t".join(fields)] + lines[2:]), encoding="utf-8")
                with self.assertRaises(ValueError):
                    audit.marked(self.rows, path)
            for changed in [lines[:-1], lines + lines[-1:], [lines[0], lines[2]] + lines[1:]]:
                path.write_text("\n".join(changed), encoding="utf-8")
                with self.assertRaises(ValueError):
                    audit.marked(self.rows, path)
