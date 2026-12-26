"""Регрессии по именам. Для проверки внешнего корпуса задать LAIU_PUD_ROOT."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest

from pud_labels import EN, Sentence, audit, checked, classify, load_source, sentence, verify, write_new
from pud_laiu import card

SOURCE = os.environ.get("LAIU_PUD_ROOT")


def sample(text, sid="w00000001"):
    return Sentence(sid, text, tuple(m.span() for m in re.finditer(r"\S+", text)))


def deck(meaning="я"):
    item = card(1, "w00000001", "и ‹Luma›.", {}, {"и": {"d": meaning}})
    return {item.sid: item}


class TestLabels(unittest.TestCase):
    def test_roundtrip(self):
        for name, raw in [("Luma", "Lúma"), ("Luma", "Lu\u0301ma"),
                          ("Ari Lo", "Ari 'Lo"), ("D'Ore", "D’Ore"),
                          ("San Ria", "San-Ria"), ("San-Ria", "San Ria"),
                          ("San-Ria", "Sán‑Ria"), ("Luma", "Luma")]:
            with self.subTest(raw=raw):
                row = sample("ab " + raw + " cd")
                x, = classify(1, f"‹{name}›", row)
                self.assertEqual(x.state, "exact" if name == raw else "restored")
                self.assertEqual(x.original(row), raw)

    def test_no_guess(self):
        for name, raw in [("Rio", "Riots"), ("Rio", "Rio-Norte"), ("Rio", "rio"),
                          ("Rio", "Riо"),  # кириллическая «о»
                          ("DOre", "D'Ore"), ("Aria", "Aría."), ("Rio", "Río2")]:
            with self.subTest(raw=raw):
                x, = classify(1, f"‹{name}›", sample(raw))
                self.assertEqual(x.state, "missing")
                self.assertIsNone(x.span)

    def test_ties_even_with_exact_match(self):
        for name, raw in [("Luma", "Lúma Luma"), ("Luma", "Lúma Lu\u0301ma"),
                          ("San Ria", "San-Ria San Ria"), ("D'Ore", "D'Ore D’Ore")]:
            with self.subTest(raw=raw):
                row = sample(raw)
                x, = classify(1, f"‹{name}›", row)
                self.assertEqual(x.state, "ambiguous")
                self.assertIsNone(x.original(row))

    def test_repeated_spelling_distinct_slots(self):
        row = sample("Lúma Lúma")
        found = list(classify(1, "‹Luma› ‹Luma›", row))
        self.assertEqual([(x.slot, x.original(row)) for x in found], [(1, "Lúma"), (2, "Lúma")])

    def test_token_edges(self):
        block = ("# text = Lúma's Rio-Norte.\n1-2\tLúma's\t_\n1\tLúma\t_\n2\t's\t_\n"
                 "3\tRio\tSpaceAfter=No\n4\t-\tSpaceAfter=No\n5\tNorte\tSpaceAfter=No\n6\t.\t_")
        row = sentence("w00000001", block)
        found = classify(1, "‹Luma› ‹Rio› ‹Norte› ‹Rio Norte›", row)
        self.assertEqual([x.original(row) for x in found], ["Lúma", None, None, "Rio-Norte"])
        with self.assertRaises(ValueError):
            sentence("w00000001", block.replace("3\tRio", "3\tRi"))

    def test_reject_changed_data(self):
        rows = [sample("Lúma")]
        result = audit(deck(), rows)
        data = result.index()
        self.assertEqual(json.loads(data)["spans"], [[1, 1, 0, 4]])
        self.assertNotIn(b"Luma", data)
        verify(data, result, rows)
        for wrong in [data[:-1], data + b"x", data.replace(b"0,4", b"0,3")]:
            with self.assertRaises(ValueError):
                verify(wrong, result, rows)
        with self.assertRaises(ValueError):
            verify(data, audit(deck("ты"), rows), rows)
        with self.assertRaises(ValueError):
            audit(deck(), [sample("Lúma", "w00000002")])
        for bad in (0, -1, 2):
            with self.assertRaises(ValueError):
                audit(deck(), rows, bad)

    def test_no_overwrite_and_source_hash(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / EN["repository"] / EN["file"]
            path.parent.mkdir()
            write_new(path, b"wrong")
            with self.assertRaises(FileExistsError):
                write_new(path, b"overwrite")
            self.assertEqual(path.read_bytes(), b"wrong")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                load_source(Path(folder))

    @unittest.skipUnless(SOURCE, "Для английского PUD задать LAIU_PUD_ROOT")
    def test_pinned_809(self):
        rows, result, reviewed = checked(Path(SOURCE), 809)
        data = result.index()
        verify(data, result, rows)
        self.assertEqual(reviewed, 809)
        self.assertEqual(Counter(x.state for x in result.labels),
                         Counter(exact=1047, restored=25, missing=188))
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         "774cde99f5070ca7b3451fa79aaeda78025da715ff45a5323283fd157af3674e")
        restored = {(x.position, x.slot) for x in result.labels if x.state == "restored"}
        self.assertTrue({(557, 1), (677, 1), (686, 1), (686, 3), (707, 4)} <= restored)

    @unittest.skipUnless(SOURCE, "Для английского PUD задать LAIU_PUD_ROOT")
    def test_pinned_full(self):
        rows, result, reviewed = checked(Path(SOURCE))
        data = result.index()
        verify(data, result, rows)
        self.assertEqual((result.size, reviewed), (1000, 1000))
        self.assertEqual(Counter(x.state for x in result.labels),
                         Counter(exact=1268, restored=39, missing=243))
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         "78755078d4311ce7030c4538a6003ec0cc54c92e2784e5380491c25a3dc6a2bd")
