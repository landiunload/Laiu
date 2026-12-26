"""Offline phrase checker. Compare complete turns, without inventing their context."""
import json
from pathlib import Path
import subprocess
import unittest

from dialogue_release import build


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
        self.assertIn("Уникальных входов 11291 принято 10546 отказов 745", run.stdout)
        return run.stdout

    def test_browser_grammar(self):
        self.run_matrix()

    @unittest.skipUnless(BUILT.is_file(), "Build Lean first (lake build)")
    def test_lean_roles(self):
        self.assertIn("Роли и отказы совпали с Lean.", self.run_matrix("--lean"))
