"""Synthetic EXPR v1 records only. No voices or participant files."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from uuid import uuid4

import expr_report as e


def fixture(block="core", series=1, condition="cold", pace=None):
    run = dict(study="expr", version=1, block=block, condition=condition, series=series,
               attempt=str(uuid4()), audioSet=hashlib.sha256(f"{block}-{pace}".encode()).hexdigest(),
               trainingMs=0, completed=True, interruptions=[], answers=[], elapsedMs=50_000)
    if pace:
        run["pace"] = pace
    if condition == "lesson":
        run.update(trainingMs=3000, explanation="private-lesson")
    for card in e.BLOCKS[block]:
        options = card["variants"]
        v = options[(series - 1 + card["id"] - 1) % len(options)]
        row = dict(card=card["id"], form=v["form"], first=dict(audioMs=800, elapsedMs=810),
                   pleasantness=4, ratingMs=100, retelling="private-recall", retellingMs=500,
                   effort=3, articulation="private-note", effortMs=100,
                   questionsMs=[], replays=[], repairMs=1200, revision="private-edit",
                   optionOrder=list(reversed(range(len(card["answers"])))),
                   choice=str(v["key"]), choiceMs=50, choiceMatches=True)
        if "together" in v:
            row.update(moment="yes" if v["together"] else "unsaid", momentMatches=True)
        run["answers"].append(row)
    return run


class Report(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root = Path(root.name)

    def store(self, name, data):
        path = self.root / name
        path.write_text(json.dumps(data, sort_keys=True), encoding="utf-8-sig")
        return path

    def test_languages_stay_separate_with_the_same_voice_and_condition(self):
        runs = [fixture()] + [dict(fixture(), interfaceLanguage=x) for x in ("ru", "en", "mixed")]
        for run in runs:
            self.assertEqual(e.validate(run), 0)
        report = "\n".join(e.report(runs))
        for label in ("Язык интерфейса не указан", "Русский интерфейс",
                      "Английский интерфейс", "Смена языка во время пробы"):
            self.assertEqual(report.count(label), 1)
        for tag in ("", "EN", None, False, [], "ru/en"):
            with self.assertRaisesRegex(ValueError, "метка языка"):
                e.validate(dict(runs[0], interfaceLanguage=tag))
        with self.assertRaisesRegex(ValueError, "одного сеанса"):
            e.collect([self.store("first.json", runs[1]),
                       self.store("other.json", dict(runs[1], interfaceLanguage="en"))])

    def test_assignment(self):
        for block, count in (("core", 3), ("frames", 8), ("all", 11), ("edges", 9), ("cuts", 2),
                             ("length", 5), ("speech", 8), ("roles", 5), ("continuation", 4), ("first", 5)):
            seen = Counter()
            for series in range(1, 31):
                run = fixture(block, series)
                run["answers"].reverse()
                self.assertEqual(len(run["answers"]), count)
                self.assertEqual(e.validate(run), 0)
                seen.update((r["card"], r["form"]) for r in run["answers"])
            for c in e.BLOCKS[block]:
                for v in c["variants"]:
                    self.assertEqual(seen[c["id"], v["form"]] * len(c["variants"]), 30)

    def test_keys(self):
        for series, together in enumerate(("yes", "unsaid", "unsaid", "yes", "yes"), 1):
            run = fixture(series=series)
            row = run["answers"][0]
            self.assertEqual(row["moment"], together)
            row["moment"] = "unsure"
            self.assertEqual(e.validate(run), 1)
            self.assertEqual(e.matches(row, e.assignment(run)[1][1]), (True, False))
        run = fixture("edges", 1)
        bare = next(r for r in run["answers"] if r["card"] == 16)
        self.assertEqual(bare["choice"], "unsaid")
        bare["choice"] = "0"
        self.assertEqual(e.validate(run), 1)
        self.assertEqual(e.matches(bare, e.assignment(run)[16][1]), (False, None))

    def test_bad_values_and_out_of_order(self):
        for field, value in dict(series=True, block={}, condition="unknown", version=1.0, pace=None,
                                 audioSet="demo", attempt="bad", completed=False, elapsedMs=3000,
                                 interruptions=[dict(ms=90, hidden=True), dict(ms=89, hidden=False)],
                                 explanation="not trained").items():
            with self.subTest(field), self.assertRaises(ValueError):
                e.validate({**fixture(), field: value})
        for field, value in dict(card=True, form="ordinary", pleasantness=False, effort=8,
                                 retelling=" ", retellingMs=-1, effortMs=1.5, ratingMs=None,
                                 replays=[dict(audioMs=801, elapsedMs=810)], questionsMs=[1201],
                                 optionOrder=[0, 0], choice=True, moment="no", choiceMatches=1,
                                 first=dict(audioMs=25_001, elapsedMs=1), revision="a"*1501).items():
            run = fixture()
            run["answers"][0][field] = value
            with self.subTest(field), self.assertRaises(ValueError):
                e.validate(run)
        run = fixture()
        run["answers"][2] = run["answers"][0]
        with self.assertRaises(ValueError):
            e.validate(run)
        run = fixture()
        for key in ("choice", "choiceMs", "choiceMatches", "moment", "momentMatches"):
            del run["answers"][0][key]
        run["completed"] = False
        with self.assertRaises(ValueError):
            e.validate(run)

    def test_stop_and_repair_time(self):
        run = fixture(condition="lesson")
        run.update(completed=False, answers=[], trainingMs=0)
        del run["explanation"]
        self.assertEqual(e.validate(run), 0)
        run = fixture()
        run["completed"] = False
        r = run["answers"][-1]
        r.update(questionsMs=[180, 210], replays=[r["first"]])
        for fields in (("choice", "choiceMs", "choiceMatches"), ("repairMs", "optionOrder", "revision")):
            for field in fields:
                del r[field]
            self.assertEqual(e.validate(run), 0)
            self.assertEqual(len(e.blind_sheet([run])), 3)
        run["elapsedMs"] = 2 * 2760 + 810 + 100 + 500 + 100 + 1200
        self.assertEqual(e.validate(run), 0)
        run["elapsedMs"] -= 1
        with self.assertRaises(ValueError):
            e.validate(run)
        run["answers"] = [r]
        with self.assertRaises(ValueError):
            e.validate(run)
        r.update(questionsMs=[], replays=[])
        for fields in (("effort", "articulation", "effortMs"), ("retelling", "retellingMs"),
                       ("pleasantness", "ratingMs")):
            for field in fields:
                del r[field]
            self.assertEqual(e.validate(run), 0)
            self.assertEqual(len(e.blind_sheet([run])), int("retelling" in r))

    def test_duplicate_and_invalid_files(self):
        run = fixture()
        a = self.store("a", run)
        b = self.store("b", run)
        self.assertEqual(e.collect([a, b]), ([run], 1, 0))
        for bad in ({**run, "elapsedMs": 90000}, {**fixture(), "pace": "fast"}):
            with self.assertRaises(ValueError):
                e.collect([a, self.store("b", bad)])
        for raw in (b"{", b'{"a":1,"a":2}', b"\xff", b" " * (2**21 + 1)):
            b.write_bytes(raw)
            with self.assertRaises(ValueError):
                e.collect([a, b])

    def test_blind_sheet(self):
        runs = [fixture(series=3, condition="lesson") for _ in range(3)]
        for run in runs:
            run["answers"][1]["retelling"] = None
        path = self.root / "private"
        e.save_sheet(path, runs)
        with self.assertRaises(ValueError):
            e.save_sheet(path, runs)
        sheet = e.read(path)
        self.assertEqual(len(sheet), 6)
        self.assertEqual(e.load_marks(path, runs), {})
        for item in sheet:
            self.assertLessEqual(item.keys(), {"code", "question", "options", "timeOptions",
                                                "detail", "moment", "retelling"})
            self.assertEqual(item["retelling"], "private-recall")
            if "moment" in item:
                item.update(detail="0", moment="missing")
        marks = e.load_marks(self.store("coded", sheet[::-1]), runs)
        self.assertEqual(len(marks), 3)
        feel, recall, chosen, _ = next(e.group_data(runs, marks))
        self.assertEqual(feel[3], "0 0 0 3 0 0 0")
        self.assertEqual(recall[3:6], ["3/3", "0/3", "0/3"])
        self.assertEqual(chosen[1:4], ["3/3", "3/3", "3/3"])
        for bad in (sheet[:-1], [sheet[1], *sheet[1:]], [{**sheet[0], "detail": "7"}, *sheet[1:]],
                    [{**sheet[0], "retelling": "altered"}, *sheet[1:]]):
            with self.assertRaises(ValueError):
                e.load_marks(self.store("bad", bad), runs)

    def test_grouping_and_privacy(self):
        runs = [fixture(), fixture(condition="lesson"), fixture(condition="later"),
                fixture(pace="natural"), fixture(pace="fast"), fixture("all"), fixture(), fixture()]
        runs[-1]["interruptions"].append(dict(ms=2, hidden=True))
        runs[-2].update(completed=False, answers=[])
        text = "\n".join(e.report(runs))
        self.assertEqual(text.count("\n## Набор голоса"), len(runs))
        self.assertIn("остановлены", text)
        self.assertIn("со сменой видимости", text)
        self.assertIn("без метки темпа", text)
        self.assertLess(text.index("Приятность"), text.index("Пересказ до подсказок"))
        self.assertNotIn("private-", text)
        self.assertNotIn("50 [50–50]", text)
        for run in runs:
            self.assertNotIn(run["attempt"], text)
            self.assertNotIn(run["audioSet"], text)

    def test_partial_summary_and_conversation(self):
        group = [fixture() for _ in range(3)]
        for run in group:
            run["completed"] = False
            row = run["answers"][-1]
            row.update(questionsMs=[180, 210], replays=[row["first"]])
            for field in ("choice", "choiceMs", "choiceMatches", "revision", "repairMs", "optionOrder"):
                del row[field]
            self.assertEqual(e.validate(run), 0)
        _, _, final, cost = list(e.group_data(group, {}))[-1]
        self.assertEqual(final[1], "n=0")
        self.assertEqual(cost[3:5], [3, 6])
        self.assertEqual(cost[5], "0.39 [0.39–0.39] · n=3")
        self.assertEqual(cost[6], "n=0")
        self.assertIn("50 [50–50]", "\n".join(e.report(group)))
        for run in group:
            row = run["answers"][0]
            run["answers"] = [row]
            for field in ("retelling", "retellingMs", "effort", "articulation", "effortMs", "repairMs",
                          "revision", "optionOrder", "choice", "choiceMatches", "choiceMs", "moment", "momentMatches"):
                del row[field]
            self.assertEqual(e.validate(run), 0)
        feel, recall, chosen, _ = next(e.group_data(group, {}))
        self.assertEqual(feel[3], "0 0 0 3 0 0 0")
        self.assertEqual(recall[1:3], [0, 0])
        self.assertEqual(recall[-1], 3)
        self.assertEqual(chosen[1], "n=0")


if __name__ == "__main__":
    unittest.main()
