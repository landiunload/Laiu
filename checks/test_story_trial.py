"""Regression checks for the public scenes and the key-free worksheet."""
import hashlib
from io import StringIO
import json
import re
import subprocess
import unittest

import story_trial as trial


class Stories(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = trial.SOURCE.read_text(encoding="utf-8-sig")
        cls.deck = trial.build()

    def test_presented_forms(self):
        for full, digest in [
            (False, "e37e591b824f3f029e0d72503848d30596cea10f74632a28811ed2bf0f445e11"),
            (True, "4ccb175936ea60cf72d797b057247a23e4efe135b0087554a9b19c3c9bd30855"),
        ]:
            text = "\n".join(story.form(full) for story in self.deck)
            self.assertEqual(hashlib.sha256(text.encode()).hexdigest(), digest)
        controls = [s.number for s in self.deck if s.form() == s.form(True)]
        self.assertEqual(controls, ["03", "05"])

    def test_costs_include_context(self):
        rows = [line.split("|") for line in self.source.splitlines() if re.match(r"\| \d+ ·", line)]
        for row, story in zip(rows, self.deck, strict=True):
            self.assertEqual(row[1].split()[0], story.number)
            a, b = [trial.cost(story.form(f)) for f in (False, True)]
            expected = [trial.cost(story.context)["beats"], a["beats"], b["beats"],
                        a["signs"], b["signs"], trial.one_repeat(story)]
            self.assertEqual(list(map(int, row[2:-1])), expected)
        self.assertEqual(sum(trial.cost(s.context)["beats"] for s in self.deck), 68)
        self.assertEqual(trial.cost(trial.REQUEST)["beats"], 5)
        self.assertLessEqual(set(re.findall(trial.WORD, trial.REQUEST)), trial.inventory().keys())
        for full, costs in [(False, [145, 172, 329, 375]), (True, [157, 186, 352, 398])]:
            entries = [trial.cost(s.form(full)) for s in self.deck]
            fields = ["words", "beats", "letters", "signs", "turns", "ends", "commas"]
            self.assertEqual([sum(c[k] for c in entries) for k in fields], costs + [16, 31, 3])
        self.assertEqual(min(trial.one_repeat(s) - trial.cost(s.form())["beats"]
                             for s in self.deck), 19)

    def test_reject_unsupported_sources(self):
        for old, new in [("и ми нум.", "и ми нэпу."), ("сокун,", "сокун"),
                         ("а мо му", "а мо  му"), ("китивэ", "2"),
                         ("эт. и ли", "эт! и ли"), ("| 08 |", "| 07 |"),
                         ("`— ла.", "— ла."), ("пар ил", "пар ил «имя»")]:
            with self.subTest(old=old):
                self.assertIn(old, self.source)
                with self.assertRaises(ValueError):
                    trial.build(self.source.replace(old, new, 1))

    def test_archived_readbacks(self):
        for full, filename, digest in [
            (False, "stories-back.tsv", "794c09dc25b90e67fedf20e2f5a0e404115411866fcd188cb93336c2b25c23b6"),
            (True, "stories-full-back.tsv", "7b2792d3a5e1c13d5727fb02a35418bbfe3922dce15779bbb4b6c4223c603d6a"),
        ]:
            data = trial.SOURCE.with_name(filename).read_text(encoding="utf-8-sig")
            self.assertEqual(hashlib.sha256(data.encode()).hexdigest(), digest)
            rows = trial.collect(self.deck, full, StringIO(data))
            self.assertEqual([x[0] for x in rows], [story.number for story in self.deck])

    def test_protection(self):
        guarded = trial.protected(self.deck)
        changed = [b.number for a, b in zip(self.deck, guarded, strict=True) if a != b]
        self.assertEqual(changed, ["06"])
        self.assertEqual(trial.protected(guarded), guarded)
        self.assertEqual(trial.cost(guarded[5].form())["beats"], 24)
        self.assertEqual(sum(trial.cost(s.form())["beats"] for s in guarded), 173)
        data = trial.SOURCE.with_name("stories-protected-back.tsv").read_text(encoding="utf-8-sig")
        self.assertEqual(hashlib.sha256(data.encode()).hexdigest(),
                         "e7d6f97b386d63869327b817d83de24ca670b6780231df2527b377e134ab4d1b")
        self.assertEqual(len(trial.collect(guarded, False, StringIO(data))), 8)
        for full in (False, True):
            with self.assertRaises(ValueError):
                trial.collect(self.deck, full, StringIO(data))

    @unittest.skipUnless((trial.ROOT / "Lean/.lake/build/lib/lean/Laiu/StoryBoundary.olean").is_file(),
                         "Сначала lake build")
    def test_actual_scope(self):
        def words(s):
            return json.dumps(s.removesuffix(".").split(), ensure_ascii=False)

        base = self.deck[5]
        guarded = trial.protected([base])[0]
        commands = ["import Laiu.StoryBoundary", "open Laiu.EmotionalContent Laiu.StoryBoundary"]
        for short, target, full in zip(base.compact.split(". "), guarded.compact.split(". "),
                                       base.expanded.split(". "), strict=True):
            commands.extend((
                f"#guard (parseFinishedUtterance {words(short)}).bind protect == some {words(target)}",
                f"#guard parseFinishedUtterance {words(target)} == parseUtterance {words(full)}",
            ))
        subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(commands),
                       cwd=trial.ROOT / "Lean", encoding="utf-8", check=True, timeout=90)

    def test_blind_and_collect(self):
        for full in (False, True):
            out = StringIO()
            trial.blind(self.deck, full, out)
            text = out.getvalue()
            header, *rows = text.splitlines()
            self.assertEqual(header, "code\tform\treading")
            self.assertEqual(len(rows), len(self.deck))
            forms = {s.form(full) for s in self.deck}
            for row in rows:
                code, form, reading = row.split("\t")
                self.assertRegex(code, "^[a-f0-9]{16}$")
                self.assertEqual(reading, "")
                forms.remove(form)
            self.assertFalse(forms)
            for s in self.deck:
                for key in (s.scene, s.key, s.details):
                    self.assertNotIn(key, text)
            # Structural fixtures only. Do not assign a score to these placeholders.
            filled = "\n".join([header] + [r + "Тест" for r in reversed(rows)])
            results = trial.collect(self.deck, full, StringIO(filled))
            self.assertEqual([r[0] for r in results], [s.number for s in self.deck])
            for bad in (text, filled.replace("сокун", "сок", 1), filled + "\n" + rows[0] + "Тест",
                        filled.split("\n", 1)[1], filled.rsplit("\n", 1)[0],
                        filled.replace("Тест", " \tТест", 1), filled.replace("Тест", "я"*4097, 1)):
                with self.assertRaises(ValueError):
                    trial.collect(self.deck, full, StringIO(bad))
            with self.assertRaises(ValueError):
                trial.collect(self.deck, not full, StringIO(filled))


if __name__ == "__main__":
    unittest.main()
