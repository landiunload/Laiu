import csv
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from frequency import FIELDS, load, priority


class FrequencyTest(unittest.TestCase):
    def test_external_words(self):
        rows = load()
        self.assertEqual(len(rows), 201)
        indexed = {r["laiu"]: r for r in rows}
        self.assertTrue(
            all(
                indexed[k]["priority"] == "high"
                for k in ("ааму", "катии", "нэлу", "лури")
            )
        )
        self.assertEqual(indexed["ари"]["priority"], "review")

    def test_one_language_cannot_dominate(self):
        self.assertEqual(priority([8, 5.49, 5.49, 5.49, 5.49]), "review")
        self.assertEqual(priority([8, 5.50, 5.50, 5.50, 5.49]), "high")
        for bad in [0, float("nan"), 10]:
            with self.assertRaises(ValueError):
                priority([8, 8, 8, 8, bad])

    def test_bad_rows(self):
        with TemporaryDirectory() as root:
            path = Path(root) / "bad.tsv"
            r = load()[0]
            for sample in (
                [r, r],
                [dict(r, priority="invalid")],
                [dict(r, en="two words")],
                [dict(r, ru="")],
            ):
                with path.open("w", encoding="utf-8", newline="") as out:
                    writer = csv.DictWriter(out, fieldnames=FIELDS, delimiter="\t")
                    writer.writeheader()
                    writer.writerows(sample)
                with self.assertRaises(ValueError):
                    load(path)
