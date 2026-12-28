"""An interlocutor can supply the missing part of an episode."""
from itertools import product
import json
import subprocess
import unittest

from test_experience import ROOT, AGAIN, FULL, GAP, GIFT, Q, S, TEA, group, run

# Q asks, A answers. The last two columns deliberately specify each
# perspective independently of the parser and the pronoun exchanger.
CASES = (
    ("эмбо ила нум ло нэпу?", "ин тив.", TEA, FULL, FULL),
    ("эмас ила нум ло ин тив?", "нэпу.", TEA, FULL, FULL),
    ("эмкуа ила ки ло?", "тив.", "ила ки ло куа тив.",
     "ила ролу ки лу куа тив эм?", "ила ролу ки лу куа тив эм?"),
    ("эмбо и пи ло мулом пува?", "ин там.", "а пи ло мулом пува ин там.",
     "и ролу пи лу мулом пува ин там эм?", "а ролу пи лу мулом пува ин там эм?"),
    ("эмас а пи ло ин тив?", "мулом пува.", "и пи ло мулом пува ин тив.",
     "а ролу пи лу мулом пува ин тив эм?", "и ролу пи лу мулом пува ин тив эм?"),
    ("эмас ила ву ло ин там?", "пува.", "ила ву ло пува ин там.",
     "ила ролу ву лу пува ин там эм?", "ила ролу ву лу пува ин там эм?"),
    ("эмэн а кэ ло ил?", "эн а.", "и кэ ло ил эн а.",
     "а ролу кэ лу ил эн и эм?", "и ролу кэ лу ил эн а эм?"),
    ("эмас а му ло куа и?", "ил.", GIFT,
     "а ролу му лу ил куа и эм?", "и ролу му лу ил куа а эм?"),
    ("эмас а кэ ло эн и?", "ил.", "и кэ ло ил эн а.",
     "а ролу кэ лу ил эн и эм?", "и ролу кэ лу ил эн а эм?"),
)


class Recall(unittest.TestCase):
    def test_decisions_match_lean(self):
        # The decision layer sees only extracted evidence. The other
        # tests in this file start from utterances and check extraction.
        matrix = []
        expected = []
        for state in ("pending", "shared", "revoked"):
            for addressed, denied, linked, same, complete in product((False, True), repeat=5):
                matrix.append(dict(shared=state == "shared", revoked=state == "revoked", addressed=addressed,
                                   denied=denied, linked=linked, same=same, complete=complete))
                action = "skip"
                if addressed and state != "revoked":
                    if denied or state == "shared" and linked and not same:
                        action = "withdraw"
                    elif state == "pending" and complete:
                        action = "confirm"
                    elif state == "shared" and linked:
                        action = "keep"
                expected.append(action)
        script = """
globalThis.window={};
require('./Письмо/input_experience.js');
const inputs=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
process.stdout.write(JSON.stringify(inputs.map(window.inputExperience.decision)));
"""
        actual = subprocess.check_output(["node", "-e", script], input=json.dumps(matrix), cwd=ROOT,
                                         timeout=30, encoding="utf-8")
        lean = subprocess.check_output(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                                        "../checks/episode_answer.lean"], cwd=ROOT / "Lean", timeout=90,
                                       encoding="utf-8")
        self.assertEqual(len(expected), 96)
        self.assertEqual(json.loads(actual), expected)
        self.assertEqual(lean.splitlines(), expected)

    def test_past_answer_and_new_question(self):
        cases, expected = [], []
        for (question, brief, answer, same, other), full, asker, gap, direct in product(
                CASES, (False, True), (S, Q), ([], GAP), (False, True)):
            ask = same if asker == S else other
            cases.append(group("", S + question, Q + (answer if full else brief),
                               *gap, asker + (ask if direct else AGAIN)))
            expected.append((answer, ask, asker + AGAIN))
        for case, (rows, short, _, _, cost), (answer, ask, final) in zip(cases, run(cases), expected, strict=True):
            self.assertEqual(rows[1], ["ok", answer, None], case)
            self.assertEqual(rows[-1], ["ok", ask, "a2"], case)
            self.assertEqual(short.splitlines()[-1], final, case)
            self.assertEqual(cost, 0)
        self.assertEqual(len(cases), 144)

    def test_ordinary_answer_keeps_the_rest_of_the_question(self):
        cases = []
        for (ask, brief, full, *_), tense in product(CASES, ("ло", "лэ", "лу")):
            cases.append(group("", S + ask.replace(" ло", " " + tense), Q + brief))
        for i, (case, (rows, *_)) in enumerate(zip(cases, run(cases), strict=True)):
            full = CASES[i//3][2].replace(" ло ", " " + ("ло", "лэ", "лу")[i%3] + " ")
            self.assertEqual(rows[-1], ["ok", full, None], case)

    def test_polite_and_full_confirmation(self):
        asks = [TEA[:-1] + " эм?", "вимун, " + TEA[:-1] + " эм?", TEA[:-1] + " эм, нулун?"]
        cases = [group("", S + q, Q + answer, *GAP, S + AGAIN)
                 for q, answer in product(asks, ["ла.", "мали, ла.", "ла, малэ.", "ла, вимун.", TEA])]
        for c, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertEqual(rows[-1], ["ok", FULL, "t2"], c)

    def test_no_invented_or_stale_episode(self):
        ask = S + CASES[0][0]
        answer = Q + "ин тив."
        cases = [group("", ask, Q + x, S + AGAIN)
                 for x in ["ла.", "ли.", "тоу.", "ин.", "ила ли нум ло нэпу ин тив.", "и пи ло тив."]]
        cases += [group("", ask, answer, "", S + AGAIN),
                  group("", ask, answer, "Mia → Rin: " + AGAIN),
                  group("", ask, "Rin → Mia: ин тив.", S + AGAIN),
                  group("", ask, answer, Q + "#1 ин там.", S + AGAIN),
                  group("", ask, answer, Q + "ила ли нум ло нэпу ин тив.", S + AGAIN),
                  group("", ask.replace(" ло ", " лу "), answer, S + AGAIN),
                  group("", ask.replace(" ло ", " "), answer, S + AGAIN),
                  group("", ask.replace("ила", "о"), answer, S + AGAIN),
                  group("", S + TEA, Q + "ла.", S + AGAIN),
                  group("", S + TEA[:-1] + " эм?", Q + "ла, малэ.", Q + "#1 ли.", S + AGAIN),
                  group("", S + TEA[:-1] + " эм?", Q + "ила нум ло нэпу ин там.", S + AGAIN)]
        for c, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", c)
            self.assertIsNone(rows[-1][2], c)

    def test_denial_of_the_answer_and_exact_repetition(self):
        intro = [S + CASES[0][0], Q + "ин тив."]
        cases = [group("", *intro, line, *GAP, Q + "лэм тив, " + AGAIN)
                 for line in (S + "#2 ли.", S + "ли, малэ.", S + "лэм тив, ли.",
                              S + "#2 ила нум ло нэпу ин там.", Q + "#1 ин там.")]
        for c, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", c)
            self.assertIsNone(rows[-1][2], c)
        exact = [group("", *intro, line, *GAP, S + AGAIN)
                 for line in [Q + "#1 ин тив.", Q + "#1 " + TEA, S + "#2 " + TEA]]
        for c, (rows, *_) in zip(exact, run(exact), strict=True):
            self.assertEqual(rows[-1], ["ok", FULL, "a2"], c)

    def test_courtesy_can_be_a_separate_sentence(self):
        cases = [group("", S + CASES[0][0], Q + answer, S + AGAIN)
                 for answer in ["мали. ин тив.", "ин тив. малу.", "ин тив, вимун."]]
        for c, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertEqual(rows[-1], ["ok", FULL, "a2"], c)
        complicated = run([group("", S + CASES[0][0], Q + "ин тив. и ки.", S + AGAIN)])[0]
        self.assertIsNone(complicated[0][-1][2])

    def test_explicit_name_is_not_part_of_the_edit(self):
        cases, expected = [], []
        for prefix, two, cue in product(["‹Mia›, ", "мэли ‹Mia›, "], [False, True], [False, True]):
            past = S + TEA + ("\n" + S + "ила нум ло нэпу ин там." if two else "")
            clue = "лэм тив, " if two else ""
            short = prefix + clue + AGAIN
            cases.append(group(past, "Lia: " + (short if cue else prefix + FULL), S + "ла."))
            expected.append((prefix + FULL, "Lia: " + short))
        for c, (rows, short, *_), (question, first) in zip(cases, run(cases), expected, strict=True):
            self.assertEqual(rows[0], ["ok", question, "m1"], c)
            self.assertEqual(short.splitlines()[0], first, c)
            self.assertEqual(rows[1], ["ok", "ила ролу нум лу нэпу ин тив.", None])
        bad = ["Lia: ‹Rin›, ", "Lia → Rin: ‹Mia›, ", "Lia: ‹Mia›, ‹Rin›, ", "Lia: ‹Mia, ",
               "Lia: ‹Mia›, лэм там, ", "Lia: ‹Mia Mia›, "]
        for c, (rows, *_) in zip(bad, run([group(S + TEA, s + AGAIN) for s in bad]), strict=True):
            self.assertIsNone(rows[0][2], c)

    def test_repeat_keeps_spoken_place_and_transfer_direction(self):
        # The venue in the question is as binding as the drink in the reply.
        cases = []
        for n, changed in [(1, FULL.replace("тив", "мэпон")), (1, FULL.replace(" ин тив", "")),
                           (7, "и ролу му лу ил куа а эм?")]:
            question, brief, *_ = CASES[n]
            cases.append(group("", S + question, Q + brief, S + changed))
        for c, (rows, short, *_) in zip(cases, run(cases), strict=True):
            original = c[0].splitlines()[-1]
            self.assertEqual(rows[-1], ["ok", original.removeprefix(S), None])
            self.assertEqual(short.splitlines()[-1], original)

    def test_competing_events_need_a_spoken_clue(self):
        intro = [S + "эмбо ила нум ло нэпу?", Q + "ин тив.", S + "эмбо ила ву ло пува?", Q + "ин тив."]
        cases = [group("", *intro, S + prompt) for prompt in [AGAIN, "лэм тив, " + AGAIN, FULL, "лэм пува, " + AGAIN]]
        a, b, c, d = run(cases)
        for reading in [a, b]:
            self.assertEqual(reading[0][-1][0], "context")
        self.assertEqual(c[0][-1], ["ok", FULL, "a2"])
        self.assertEqual(c[1].splitlines()[-1], S + "лэм нэпу, " + AGAIN)
        self.assertEqual(d[0][-1], ["ok", "ила ролу ву лу пува ин тив эм?", "a4"])


if __name__ == "__main__":
    unittest.main()
