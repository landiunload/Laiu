"""VOICE-13. Ключи выводятся из разбора, ответы слушателей здесь синтетические."""
import subprocess
import unittest

from check_docs import ROOT
from expression_persons import _profile
import expr_report as report
from preference_grammar import inspect
from test_expr_report import fixture


def lean(name, rows):
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                          f"../checks/input_{name}.lean"], cwd=ROOT / "Lean",
                         input="".join(v["text"] + "\n" for _, v in rows),
                         stdout=subprocess.PIPE, encoding="utf-8", timeout=120, check=True)
    return run.stdout.splitlines()


class ExprSpeech(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cards = report.BLOCKS["speech"]
        cls.aspect = [(c, v) for c in cards[:5] for v in c["variants"]]
        cls.story = [(c, v) for c in cards[5:] for v in c["variants"]]
        cls.parses = inspect([v["text"] for _, v in cls.aspect])

    def test_positions_and_loss(self):
        cards = report.BLOCKS["speech"]
        self.assertEqual([c["id"] for c in cards], list(range(28, 36)))
        for c in cards:
            self.assertEqual({v["key"] for v in c["variants"]}, set(range(len(c["answers"]))))
        texts = [v["text"] for _, v in self.aspect + self.story]
        self.assertEqual(len(set(texts)), 21)
        self.assertEqual(len({_profile(s) for s in texts}), 20)
        short, plural, clear = [v["text"] for v in cards[6]["variants"]]
        self.assertEqual(_profile(short), _profile(plural))
        self.assertNotEqual(_profile(short), _profile(clear))

    def test_aspect(self):
        # Состав фразы внутри темы фиксирован. Меняется только способ выражения фазы.
        expected = [
            ("statement", "и", "ки", None, None, None),
            ("question", "а", "ри", "лу", None, ["location", "тоу", None]),
            ("directive", "а", "ри", None, None, ["location", "тоу", None]),
            ("statement", "у", "пи", "ло", "ну", None),
            ("directive", "а", "мит", None, None, None),
        ]
        for (c, v), p in zip(self.aspect, self.parses, strict=True):
            with self.subTest(v["text"]):
                self.assertEqual(p["status"], "ok")
                kind = p["signature"]["kind"]
                m = p["signature"]["main"]
                self.assertEqual((kind, m["who"], m["verb"], m["time"], m["object"], m["role"]),
                                 expected[c["id"] - 28])
                self.assertIsNone(m["negative"])
                self.assertEqual(m["directive"], "мо" if kind == "directive" else None)
                self.assertEqual(m["question"], "эм" if kind == "question" else None)
                self.assertFalse(m["continuing"] and m["again"])
                self.assertEqual(v["key"], 1 if m["continuing"] else 2 if m["again"] else 0)

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu.olean").is_file(), "Build Lean first")
    def test_lean_aspect_and_question(self):
        for line, p in zip(lean("syntax", self.aspect), self.parses, strict=True):
            sig = p["signature"]
            m = sig["main"]
            fields = [sig["kind"] + ":" + m["who"], "", m["verb"], m["time"] or "", m["question"] or ""]
            for key in ("continuing", "again"):
                if m[key]:
                    fields.append(key + ":" + m[key])
            if m["role"]:
                fields.append(":".join(m["role"][:2]))
            if m["object"]:
                fields.append("object:noun:" + m["object"])
            self.assertEqual(line, "|".join(fields))

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu.olean").is_file(), "Build Lean first")
    def test_lean_teller_holder_and_recipient(self):
        for (c, v), line in zip(self.story, lean("dialogue", self.story), strict=True):
            with self.subTest(v["text"]):
                self.assertTrue(line.startswith("question "))
                *outer, inner = line.removeprefix("question ").split(" / ")
                story = dict(w.split(":") for w in inner.split())
                holder = None
                if outer:
                    who, verb = outer[0].split()
                    holder = who.removeprefix("who:")
                    self.assertEqual(outer, ["who:" + holder + " verb:ми"])
                to = story.pop("recipient")
                time = story.pop("time", None)
                self.assertEqual(story, {"who": "и", "verb": "мит", "object": "мэра",
                                         "topic": ("ну", "или", "тив")[c["id"] - 33], "question": "эм"})
                if c["id"] == 33:
                    self.assertEqual(to, "а")
                    key = [(None, None), (None, "лу"), ("а", None)].index((holder, time))
                elif c["id"] == 34:
                    self.assertEqual((holder, time), ("о", None))
                    key = ["а", "аа"].index(to)
                else:
                    self.assertEqual((to, time), ("а", None))
                    key = ["ила", "инэ"].index(holder)
                self.assertEqual(v["key"], key)

    def test_sessions(self):
        for pace in ("natural", "fast"):
            runs = [fixture("speech", series=n, pace=pace) for n in range(1, 31)]
            self.assertTrue(all(report.validate(r) == 0 for r in runs))
            self.assertEqual(len(report.blind_sheet(runs)), 240)
            rows = list(report.group_data(runs, {}))
            self.assertEqual(sorted(r[0][1] for r in rows), [10] * 15 + [15] * 6)
            row = runs[0]["answers"][0]
            row["choice"] = "1" if row["choice"] == "0" else "0"
            self.assertEqual(report.validate(runs[0]), 1)
            row["form"] = "plainWater"
            with self.assertRaises(ValueError):
                report.validate(runs[0])
