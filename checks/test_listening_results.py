"""Independent expected scores using the tasks actually shipped in Слух.html."""
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import listening_results as scores


PAGE = Path(__file__).resolve().parents[1] / "docs" / "Слух.html"
PRIVATE = "private-response-не-печатать"


def dump(value):
    return json.dumps(value, ensure_ascii=False).encode()


def entry(row, **changes):
    return dict({
        "id": row["id"], "language": "ru", "expected": deepcopy(row["lines"]),
        "typed": [line[0] for line in row["lines"]], "paraphrase": "",
        "exact": True, "stream": True, "skipped": False,
        "attempts": 1, "plays": 1, "stops": 0, "failures": 0, "elapsedMs": 3010,
        "afterFirstPlayMs": 1500,
    }, **changes)


def block(group, answers, planned=5, mode="practice"):
    return {"group": group, "mode": mode, "planned": planned, "answers": answers}


def export(*rounds):
    return {"format": "laiu-listening-1", "audio": "synthetic", "rounds": rounds}


class Rescore(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        text = PAGE.read_text(encoding="utf-8")
        cls.tasks = json.loads(re.search(
            '<script id="tasks" type="application/json">(.*?)</script>', text, re.S)[1])
        cls.by_text = {x["lines"][0][0]: x for name in ("words", "course") for x in cls.tasks[name]}
        cls.short = cls.by_text["и ки."]
        cls.long = cls.by_text["ии ки."]
        cls.talk = cls.tasks["dialogues"][0]

    def test_entire_published_bank(self):
        rounds = [block(group, [entry(x) for x in bank], len(bank)) for group, bank in self.tasks.items()]
        report = scores.parse(dump(export(*rounds)))
        self.assertEqual(len(report.groups), 4)
        self.assertEqual([x.exact for x in report.groups.values()], [2068, 58, 100, 17])
        self.assertEqual(report.total, scores.Counts(rounds=4, planned=2243, answered=2243,
                                                    exact=2243, stream=2243, plays=2243))

    def test_early_finish_skips_boundary_errors_and_repeated_prompt(self):
        turns = [
            entry(self.short, typed=[" I…ки! "], language="en", attempts=5, plays=2, stops=1, failures=2),
            entry(self.long, typed=["iiKI"], exact=False),
            entry(self.by_text["а ки эм?"], typed=["aa ki em"], exact=False, stream=False),
            entry(self.by_text["мали."], typed=[], skipped=True, exact=False, stream=False,
                  paraphrase="Meaning\n" + PRIVATE),
        ]
        other = entry(self.short, paraphrase=PRIVATE, language="en")
        report = scores.parse(dump(export(block("course", turns),
                                          block("course", [other], mode="test"),
                                          block("course", [other]))))
        c = report.total
        self.assertEqual((c.rounds, c.planned, c.answered, c.remaining), (3, 15, 6, 9))
        self.assertEqual((c.exact, c.boundaries, c.wrong, c.skipped), (3, 1, 1, 1))
        # A skip may carry a paraphrase. Repeated prompts in later rounds
        # are new entries, never counted as independent participants.
        self.assertEqual((c.stream, c.plays, c.paraphrases, c.disagreements), (4, 7, 3, 0))
        self.assertEqual(report.groups["course", "practice"].rounds, 2)
        self.assertNotIn(PRIVATE, repr(report))

    def test_keyboard_and_ecmascript_boundaries(self):
        for text, answer, exact, stream in (
            ("эмир", "\ufeffƐMIɾ\u00a0", True, True),
            ("эмир", "Эmir", False, False),
            ("ии ки.", "ii-кИ!", True, True),
            ("ии ки.", "I i\u2003ki", False, True),
            ("ии ки.", "i ki", False, False),
            ("ии ки.", "ii'ki", False, False),
            ("ии ки.", "ii\u0085ki", False, False),
            ("и ки.", "‹i ki›", False, False),
            ("и ки.", "«I—ки!»", True, True),
        ):
            with self.subTest(answer=answer):
                e = entry(self.by_text[text], typed=[answer], exact=exact, stream=stream)
                group = "course" if text.endswith(".") else "words"
                total = scores.parse(dump(export(block(group, [e])))).total
                self.assertEqual((total.exact, total.stream, total.disagreements), (exact, stream, 0))

    def test_two_turns_never_share_a_word_boundary(self):
        for typed, exact, stream in (
            (["Mali, ɛmbo ɾi?", "mali tiv"], True, True),
            (["малиэмбо ри", "мали тив"], False, True),
            (["мали эмбо", "ри мали тив"], False, False),
            (["мали эмбо ри", "мали ти"], False, False),
        ):
            with self.subTest(typed=typed):
                answer = entry(self.talk, typed=typed, exact=exact, stream=stream)
                counts = scores.parse(dump(export(block("dialogues", [answer])))).total
                self.assertEqual((counts.answered, counts.exact, counts.stream, counts.disagreements),
                                 (1, exact, stream, 0))

    def test_client_flags_are_only_an_audit(self):
        a = entry(self.short, typed=[PRIVATE], exact=True, stream=True)
        b = entry(self.long, typed=["ii ki"], exact=False, stream=False)
        c = entry(self.by_text["мали."], typed=[], skipped=True, stream=True)
        report = scores.parse(dump(export(block("course", [a, b, c]))))
        total = report.total
        self.assertEqual((total.exact, total.wrong, total.skipped, total.disagreements), (1, 1, 1, 3))
        self.assertNotIn(PRIVATE, scores.render(report))
        self.assertNotRegex(scores.render(report, "en"), "[а-яёА-ЯЁ]")

    def reject(self, raw):
        with self.assertRaises(scores.InvalidExport) as error:
            scores.parse(raw)
        self.assertNotIn(PRIVATE, str(error.exception))

    def test_source_of_truth_is_the_bank(self):
        wrong = entry(self.short)
        wrong["expected"][0][0] = wrong["typed"][0] = PRIVATE
        translation = entry(self.short)
        translation["expected"][0][2] = PRIVATE
        for bad in (wrong, translation, entry(self.long, id=self.short["id"]),
                    entry(self.short, id=PRIVATE), entry(self.talk)):
            self.reject(dump(export(block("course", [bad]))))
        duplicate = entry(self.short)
        self.reject(dump(export(block("course", [duplicate, duplicate]))))

    def test_types_fields_and_bounds(self):
        good = entry(self.short)
        for key in good:
            self.reject(dump(export(block("course", [{k: v for k, v in good.items() if k != key}]))))
        for changes in ({"other": PRIVATE}, {"language": "de"}, {"language": []}, {"id": {}},
                        {"skipped": 0}, {"exact": "yes"}, {"stream": None}, {"typed": None},
                        {"typed": "i ki"}, {"typed": [False]}, {"typed": [" !?… "]},
                        {"typed": ["i\nki"]}, {"typed": []}, {"typed": ["i", "ki"]}, {"skipped": True},
                        {"typed": ["𐐀" * 101]}, {"paraphrase": 1}, {"paraphrase": "x" * 601},
                        {"paraphrase": " x"}, {"paraphrase": "x\r\ny"}, {"paraphrase": "\0"},
                        {"elapsedMs": 0}, {"afterFirstPlayMs": -1}, {"plays": 0}, {"plays": True},
                        {"attempts": 0}, {"attempts": 1.0}, {"stops": 1}, {"failures": -1},
                        {"elapsedMs": 2**53}, {"attempts": 2**53, "plays": 2**53}):
            with self.subTest(fields=changes.keys()):
                self.reject(dump(export(block("course", [good | changes]))))
        self.reject(dump(export(block("dialogues", [entry(self.talk, typed=["мали."])]))))
        edge = entry(self.short, typed=["𐐀"*100], paraphrase="𐐀"*300, exact=False, stream=False)
        self.assertEqual(scores.parse(dump(export(block("course", [edge])))).total.wrong, 1)

    def test_malformed_documents_and_plans(self):
        valid = block("course", [entry(self.short)])
        doc = export(valid)
        for bad in (None, {}, [], doc | {"extra": PRIVATE}, doc | {"format": "laiu-listening-2"},
                    doc | {"audio": "real"}, export(), export({}), export([valid]),
                    export(*([valid]*(scores.MAX_ROUNDS+1)))):
            self.reject(dump(bad))
        for changes in ({"group": []}, {"mode": "exam"}, {"group": "test"}, {"planned": False},
                        {"planned": -1}, {"planned": 59}, {"answers": []}, {"answers": [None]},
                        {"answers": {}}, {"score": 5}):
            self.reject(dump(export(valid | changes)))
        self.reject(dump(export(block("course", [entry(self.short), entry(self.long)], 1))))
        with patch.object(scores, "MAX_ITEMS", 1):
            self.reject(dump(export(valid, valid)))
        with patch.object(scores, "MAX_BYTES", 8):
            self.reject(dump(doc))
        for raw in (b"", b"\xff", b"["*5000 + b"]"*5000, dump(doc) + b"{}",
                    dump(doc).replace(b'"typed":', b'"typed": [], "typed":'),
                    dump(doc).replace(b'"exact": true', b'"exact": NaN'),
                    dump(doc).replace(b'"paraphrase": ""', b'"paraphrase": "\\udc00"')):
            self.reject(raw)

    def test_local_command_and_private_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaises(scores.InvalidExport):
                scores.read(root)
            with self.assertRaises(scores.InvalidExport):
                scores.read(root / "absent")
            with self.assertRaises(scores.InvalidExport):
                scores.read(Path("//host/share/test.json"))
            path = root / (PRIVATE + ".json")
            for code, row in ((0, entry(self.short, paraphrase=PRIVATE)),
                              (1, entry(self.short, typed=[PRIVATE])),
                              (2, entry(self.short, id=PRIVATE))):
                path.write_bytes(dump(export(block("course", [row]))))
                proc = subprocess.run([sys.executable, "-X", "utf8", scores.__file__, str(path), "--lang", "en"],
                                      cwd=root, capture_output=True, timeout=30)
                self.assertEqual(proc.returncode, code)
                self.assertNotIn(PRIVATE, (proc.stdout + proc.stderr).decode())
                self.assertEqual(bool(proc.stdout), code != 2)
                self.assertEqual(bool(proc.stderr), code == 2)


if __name__ == "__main__":
    unittest.main()
