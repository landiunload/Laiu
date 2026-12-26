"""VOICE-12. Verify actual parses, not listener performance."""
import subprocess
import unittest

from check_docs import ROOT
import expr_report as report
from preference_grammar import inspect
from sense_frequency import inventory
from test_expr_report import fixture


class ExprLength(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cards = report.BLOCKS["length"]
        cls.rows = [(card, v) for card in cls.cards for v in card["variants"]]
        cls.words = inventory()
        cls.phrases = [v["text"].replace(" · ", " ") for _, v in cls.rows]
        cls.parses = inspect(cls.phrases)

    def test_controls_preserve_words_and_target_the_join(self):
        self.assertEqual([(c["id"], len(c["variants"])) for c in self.cards],
                         [(23, 6), (24, 6), (25, 3), (26, 3), (27, 3)])
        self.assertEqual(len({v["text"] for _, v in self.rows}), 21)
        self.assertEqual(len(set(self.phrases)), 14)
        for c in self.cards:
            vs = c["variants"]
            self.assertEqual(len({v["form"] for v in vs}), len(vs))
            self.assertEqual({v["key"] for v in vs}, {0, 1})
            plain = [v["text"] for v in vs if "·" not in v["text"]]
            self.assertEqual(len(plain), 2 if c["id"] == 23 else 3)
            for v in vs:
                self.assertRegex(v["text"], r"^[аэиоупбтквсмнрл ·]+$")
                self.assertEqual("·" in v["text"], v["form"].startswith(("pause", "control")))
                if "·" in v["text"]:
                    before, after = v["text"].split(" · ")
                    self.assertIn(before + " " + after, plain)
                    self.assertEqual(len(before.split()), 1 if v["form"].startswith("control") else 2)
            a, b = [s.replace(" ", "") for s in plain[:2]]
            if c["id"] in (23, 24):
                sound = "р" if c["id"] == 23 else "л"
                self.assertIn(sound * 2, a)
                self.assertEqual(a.replace(sound * 2, sound, 1), b)
            else:
                short, long, clear = [s.split() for s in plain]
                index = next(i for i, pair in enumerate(zip(short, long)) if pair[0] != pair[1])
                self.assertEqual(long[index], short[index] + short[index][-1])
                self.assertEqual(clear[index], short[index] + "мэ")
                short[index] = long[index] = clear[index]
                self.assertEqual(short, long)
                self.assertEqual(long, clear)

    def role(self, card, parsed):
        """Return the participant behind the question, plus the typed Lean serialization."""
        self.assertEqual(parsed["status"], "ok")
        sig = parsed["signature"]
        main, child = sig["main"], sig["child"]

        def person(word):
            return self.words[word].get("alias") or word

        if card == 23:
            self.assertEqual((sig["kind"], sig["gap"], sig["ask"], main["verb"]),
                             ("open", "place", "эмбо", "ри"))
            who = main["who"]
            return who, f"open:place:эмбо:{who}||ри||"
        if card == 27:
            self.assertEqual((sig["kind"], main["who"], main["verb"], main["object"], main["question"]),
                             ("question", "то", "ри", "там", "эм"))
            owner = person(self.words[main["owner"]]["base"])
            return owner, f"question:то||ри||эм|object:noun:там|owner:{owner}"
        self.assertEqual(sig["kind"], "statement")
        who = person(main["who"])
        if card == 24:
            target = person(main["object"])
            self.assertEqual((who, main["verb"]), ("и", "мил"))
            self.assertEqual(main["time"], "ло" if target == "о" else None)
            return target, f"statement:и||мил|{main['time'] or ''}||object:person:{target}"
        self.assertTrue(child["shared"])
        self.assertEqual((person(child["who"]), main["verb"]), (who, "ми"))
        modal = f"statement:{who}||ми||={who}||{child['verb']}||"
        if card == 25:
            self.assertEqual(child["verb"], "но")
            return who, modal
        self.assertEqual((card, who, child["verb"], child["role"][:2]), (26, "и", "ру", ["goal", "там"]))
        owner = person(self.words[child["role"][2]]["base"])
        return owner, modal + "|goal:noun:там|landmark:" + owner

    def test_keys_derived_from_browser_participants(self):
        answers = {23: {"ар": "О солнце", "а": "О собеседнике"},
                   24: {"о": "К ней", "оо": "К ним (женский род)"},
                   25: {"и": "Я", "ии": "Мы"},
                   26: {"и": "Мой", "ии": "Наш"},
                   27: {"а": "Твой дом", "аа": "Ваш дом"}}
        for (c, v), p in zip(self.rows, self.parses, strict=True):
            with self.subTest(text=v["text"]):
                participant, _ = self.role(c["id"], p)
                self.assertEqual(c["answers"][v["key"]], answers[c["id"]][participant])

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu.olean").is_file(), "Build Lean first")
    def test_lean_independently_restores_the_same_roles(self):
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_syntax.lean"],
                             cwd=ROOT / "Lean", input="\n".join(self.phrases) + "\n",
                             stdout=subprocess.PIPE, encoding="utf-8", timeout=120, check=True)
        self.assertEqual(run.stdout.splitlines(),
                         [self.role(c["id"], p)[1] for (c, _), p in zip(self.rows, self.parses, strict=True)])

    def test_blind_report_keeps_pace_forms_and_recall_separate(self):
        for pace in ("natural", "fast"):
            runs = [fixture("length", series=n, pace=pace) for n in range(1, 31)]
            self.assertTrue(all(report.validate(r) == 0 for r in runs))
            sheet = report.blind_sheet(runs)
            self.assertEqual(len(sheet), 150)
            self.assertTrue(all(set(m) == {"code", "question", "options", "detail", "retelling"}
                                and m["detail"] is None for m in sheet))
            rows = list(report.group_data(runs, {}))
            self.assertEqual(sorted(r[0][1] for r in rows), [5] * 12 + [10] * 9)
            self.assertTrue(all(r[1][2] == r[0][1] for r in rows))
            row = runs[0]["answers"][0]
            row["choice"] = str(1 - int(row["choice"]))
            self.assertEqual(report.validate(runs[0]), 1)
            row["form"] = "plainWater"
            with self.assertRaises(ValueError):
                report.validate(runs[0])
