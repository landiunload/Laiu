"""Offline phrase checker. Compare complete turns, without inventing their context."""
import json
from pathlib import Path
import subprocess
import unittest

from dialogue_release import build
from preference_grammar import inspect
from sense_frequency import inventory


ROOT = Path(__file__).resolve().parents[1]
BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu.olean"


class InputSyntax(unittest.TestCase):
    def run_matrix(self, *args):
        turns = [line for p in build() for line in (p.a, p.b)]
        run = subprocess.run(["node", "checks/input_syntax.mjs", "--dialogues", *args],
                             cwd=ROOT, timeout=150, check=True, input=json.dumps(turns),
                             stdout=subprocess.PIPE, encoding="utf-8")
        self.assertIn("Целых реплик 106 из 200", run.stdout)
        self.assertIn("Дополнительно с явным адресатом 50", run.stdout)
        self.assertIn("Групп без контекста 24", run.stdout)
        self.assertIn("Уникальных входов 14456 принято 13503 отказов 953", run.stdout)
        return run.stdout

    def test_browser_grammar(self):
        self.run_matrix()

    def test_optional_dialogue_grammar(self):
        turns = [line for p in build() for line in (p.a, p.b)]
        args = ["node", "checks/input_dialogue.mjs"]
        if BUILT.is_file():
            args.append("--lean")
        run = subprocess.run(args, cwd=ROOT, timeout=150, check=True, input=json.dumps(turns),
                             stdout=subprocess.PIPE, encoding="utf-8")
        self.assertIn("Дополнительные входы 3656 принято 454 отказов 3202", run.stdout)
        self.assertIn("Вопросы о рассказе 8889 принято 4485 отказов 4404", run.stdout)
        self.assertIn("Профили рассказа 343 2197 новых написаний 1854", run.stdout)
        if BUILT.is_file():
            self.assertIn("Роли дополнительных реплик совпали с Lean.", run.stdout)

    def test_degree_roles_in_python_projection(self):
        forms = [w for w, entry in inventory().items() if entry.get("op") == "долгота"]
        self.assertEqual(len(forms), 12)
        phrases = [f"{who} ри {form}" for who in ("и", "там") for form in forms]
        for phrase, parsed in zip(phrases, inspect(phrases), strict=True):
            self.assertEqual(parsed["status"], "ok", phrase)
            main = parsed["signature"]["main"]
            self.assertEqual([main["who"], main["verb"], main["property"]], phrase.split())
        garden, place, degree, object_ = [r["signature"]["main"] for r in inspect([
            "тив ри ваа", "и ри сим ин тив", "и ри сиим ин тив", "и ми сиим ари"])]
        self.assertEqual(garden["property"], "ваа")
        self.assertEqual(place["role"], ["place", "тив", None])
        self.assertEqual(degree["role"], ["reference", "тив", None])
        self.assertEqual((object_["property"], object_["quality"], object_["object"]), (None, "сиим", "ари"))
        for row in inspect(["и ри сим ари ин тив", "и ри сиим ари ин тив"]):
            main = row["signature"]["main"]
            self.assertEqual((main["property"], main["object"], main["role"]),
                             (None, "ари", ["place", "тив", None]))
        for row in inspect(["и ри сииим", "там ри ув сиим", "и ри сиим ин", "там ри симу"]):
            self.assertNotEqual(row["status"], "ok")

    @unittest.skipUnless(BUILT.is_file(), "Build Lean first (lake build)")
    def test_lean_roles(self):
        self.assertIn("Роли и отказы совпали с Lean.", self.run_matrix("--lean"))
