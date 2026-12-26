"""Воспроизводимость условий. Пересказы оценивает читатель."""
import csv
from hashlib import sha256
import unittest

import pilot_transfer as trial


class PilotTransfer(unittest.TestCase):
    def test_assignment(self):
        packets = {arm: trial.prompt(arm) for arm in "ABCDEF"}
        digest = sha256("\n".join(packets.values()).encode()).hexdigest()
        self.assertEqual(digest, "e93bcfe7846b93e91b7e777fa82f2c2ccbc8bca7245bdbf82a9e602a6467fc1d")
        self.assertEqual(len(trial.NOTE), 70)
        clean = []
        for plain, guided in ("AD", "EB", "CF"):
            self.assertNotIn(trial.NOTE, packets[plain])
            self.assertEqual(packets[guided].replace(trial.NOTE + "\n", ""), packets[plain])
            clean.append(packets[plain].splitlines())
        for row in zip(*clean, strict=True):
            self.assertEqual(len(set(row)), 3 if row[0].startswith("2 ") else 1)

    def test_cost(self):
        items = trial.items()
        self.assertEqual({i: item.sid for i, item in items.items()}, {
            151: "n01063011", 279: "n01113021", 526: "w01060040", 901: "w02009002"})
        variants = trial.alternatives(items[151], trial.pud.glossary(), trial.pud.inventory())
        self.assertEqual([(v.beats, len(v.words), len(v.form), len(v.form.replace(" ", "")))
                          for v in variants], [(35, 19, 105, 85), (38, 20, 112, 91), (39, 21, 116, 94)])
        for i in (526, 901):
            self.assertIn("куру си куро", items[i].form)
        self.assertIn("ва мэту си волак", items[279].form)

    def test_original_replies(self):
        raw = (trial.pud.CORPUS / "pilot-transfer.tsv").read_text(encoding="utf-8")
        self.assertEqual(sha256(raw.encode()).hexdigest(),
                         "35a870a5e3099854e689a29cc0b8986526f8a495a57c648a0c0fa42627673777")
        rows = list(csv.DictReader(raw.splitlines(), delimiter="\t"))
        self.assertEqual([(r["Вариант"], r["Код"]) for r in rows],
                         [(arm, str(i)) for arm in "ABCDEF" for i in range(1, 5)])
        self.assertTrue(all(r["Пересказ"] and r["Оговорка"] for r in rows))
        self.assertEqual([r["Вариант"] for r in rows if r["Код"] == "4" and "свиту" in r["Пересказ"]],
                         list("ACE"))
        self.assertEqual([r["Вариант"] for r in rows if r["Код"] == "4" and "двор" in r["Пересказ"]],
                         list("BDF"))
        self.assertEqual([r["Вариант"] for r in rows if r["Код"] == "3" and "долгой" in r["Пересказ"]],
                         list("ABCE"))
