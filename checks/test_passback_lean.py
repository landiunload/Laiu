"""Compare the two kinds of follow-up with the unabridged three-turn dialogue."""
from itertools import product
import subprocess
import unittest

import concise
from test_input_reply import ROOT, speech
from test_too_lean import A, B, PEOPLE

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/PassBack.olean"
OPENING = "эмас а ми?"


def compare(cases):
    def label(t):
        return f"{PEOPLE[t[0]]} → {PEOPLE[t[1]]}: "

    def turn(t):
        return " ".join(map(str, t))

    web, records = [], []
    for first, ask, second, pair, last, reply in cases:
        source = [label(first) + line for line in ask.splitlines()]
        for before, after, line in ((first, second, pair), (second, last, reply)):
            if before[2] != after[2]:
                source.append("")
            source.append(label(after) + line)
        web.append(("\n".join(source), "group"))
        records.append("|".join((turn(first), ask.replace("\n", "~"),
                                 turn(second), pair, turn(last), reply)))
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/passback.lean"]
    result = subprocess.run(command, cwd=ROOT / "Lean", input="\n".join(records) + "\n",
                            encoding="utf-8", capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return zip(cases, result.stdout.splitlines(), speech(web), strict=True)


def clauses(pair):
    first, second = pair.split(". ")
    return first + ".", second


@unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.PassBack")
class PassBackLean(unittest.TestCase):
    def assert_dialogues(self, cases, expected, count):
        self.assertEqual(len(cases), count)
        for (case, line, rows), meaning in zip(compare(cases), expected, strict=True):
            with self.subTest(case=case):
                self.assertEqual(line.split("|"), meaning)
                mode, _, _, full, short, reply = meaning
                self.assertEqual([r[0] for r in rows], ["ok"] * 4)
                self.assertEqual(rows[1][4], [1, 1])
                self.assertEqual(rows[2][3], "open" if mode == "open" else "question")
                for row, spoken, whole, brief in zip(
                        rows[1:3], clauses(case[3]), clauses(full), clauses(short), strict=True):
                    self.assertEqual(row[1:3], [whole, None] if spoken == brief else [None, brief])
                self.assertEqual(rows[3][:4], ["ok", reply, None, "reply"])
                if mode == "open":
                    self.assertEqual(rows[3][4], [2, 2])

    def test_mochi(self):
        cases, expected = [], []
        for scene in concise.mochi():
            ask, full, short, reply = (scene[k] for k in ("ask", "full", "short", "answer"))
            verb = ask.split()[-1].rstrip("?")
            content = verb + " " + short.split(". ")[0]
            if scene["mode"] == "open":
                end = f"и {verb} {reply}"
            else:
                end = ("и " if reply == "ла." else "и ли ") + content + "."
            for pair in (full, short):
                cases.append((A, ask, B, pair, A, reply))
                expected.append([scene["mode"], ask, content, full, short, end])
        self.assert_dialogues(cases, expected, 144)

    def test_four_independent_addresses(self):
        subjects = (
            ("ми", "ви пува"), ("мил", "нувэ"), ("пи", "ви санису"), ("би", "бэнупу"),
            ("бис", "мулом мон"), ("мэло", "тив"), ("ро", "сим мэра"), ("нэм", "нувэ"),
            ("ву", "мулом пува"), ("нум", "мупу"),
        )
        cases, expected = [], []
        for (i, (verb, item)), opening, claim, question, reply, (particle, subject) in product(
                enumerate(subjects), ("{}?", "арун, {}?", "{}, арилун?"),
                ("{}.", "пувалун, {}.", "{}, вимун."),
                ("{}?", "випикулун, {}?", "{}, коурун?"),
                ("{}.", "вимукулун, {}.", "{}, вумиполун."), (("ла", "и "), ("ли", "и ли "))):
            first, second = (A, B) if i % 2 else (B, A)
            ask = opening.format("эмас а " + verb)
            content = verb + " " + item
            full = claim.format("и " + content) + " " + question.format("а " + content + " эм")
            short = claim.format(item) + " " + question.format("а эм")
            for pair in (full, short):
                cases.append((first, ask, second, pair, first, reply.format(particle)))
                expected.append(["polar", ask, content, full, short, reply.format(subject + content)])
        self.assert_dialogues(cases, expected, 3240)

    def test_open_or_fixed_including_partial_repetition(self):
        cases, expected = [], []
        for verb, item, (mode, reply) in product(
                ("ми", "пи", "мил"), ("пува", "ви пува"),
                (("polar", "ли"), ("open", "пува"), ("open", "ви нэпу"), ("open", "ви пува"))):
            ask = "арун, эмас а " + verb + "?"
            content = verb + " " + item
            if mode == "polar":
                full, brief = "а " + content + " эм", "а эм"
                restored = "и ли " + content
            else:
                full, brief = "эмас а " + verb, "эмас а"
                restored = f"и {verb} {reply}"
            claims = ("и " + content + ", вимун.", item + ", вимун.")
            prompts = ("пувалун, " + full + "?", "пувалун, " + brief + "?")
            for claim, question in product(claims, prompts):
                cases.append((A, ask, B, claim + " " + question, A, reply + ", арилун."))
                expected.append([mode, ask, content, claims[0] + " " + prompts[0],
                                 claims[1] + " " + prompts[1], restored + ", арилун."])
        self.assert_dialogues(cases, expected, 96)

    def test_unlicensed_opening_or_answer(self):
        cases = []
        for question, reply in (("а эм?", "ли."), ("эмас а?", "нэпу.")):
            pairs = [(ask, B, "пува.") for ask in (
                "", "эмас о ми?", "эмас а ми лу?", "эмас а ми? эмас а пи?",
                "эмас а пи?\nэмас а ми?", "а ми пува эм?", "и мит «эмас а ми».",
                "арун, эмас а ми, вимун?", "эмас а ми!", "эмас а ми.",
            )]
            pairs.extend((OPENING, t, "пува.") for t in (A, (1, 2, 4), (2, 0, 4), (1, 0, 5)))
            pairs.extend((OPENING, B, fragment) for fragment in (
                "мэли пува.", "ви ир.", "ви сим пува.", "арилун.", "пува сули.", "а.", "то.",
                "пува, малэ.", "пува. мали.", "арун, пува, вимун.", "ки.", "но.",
            ))
            cases.extend((A, ask, middle, fragment + " " + question, A, reply)
                         for ask, middle, fragment in pairs)
        self.assertEqual(len(cases), 52)
        for case, line, rows in compare(cases):
            self.assertEqual(line, "-", case)
            self.assertIsNone(rows[-2][1], case)
            self.assertNotEqual(rows[-2][0], "ok", case)

    def test_changed_question_can_remain_explicit(self):
        cases = [(A, OPENING, B, "и ми ви пува. " + question, A, "ли.") for question in (
            "а ми пува эм?", "а ми ви мунису эм?", "а ми мулом пува эм?", "а пи ви пува эм?",
            "а ми лу ви пува эм?", "а ли ми ви пува эм?", "эмас а мил?", "эмас о ми?",
        )]
        for case, line, rows in compare(cases):
            self.assertEqual(line, "-", case)
            self.assertNotIn(rows[2][2], ("а эм?", "эмас а?"), case)

    def test_no_shift_of_person_time_or_question_type(self):
        cases = []
        for question, reply, mismatch in (("а эм?", "ли.", "нэпу."), ("эмас а?", "нэпу.", "ли.")):
            line = "ви пува. " + question
            cases.extend((A, OPENING, B, line, t, reply)
                         for t in (B, (1, 2, 4), (2, 1, 4), (0, 1, 5)))
            cases.append((A, OPENING, B, line, A, mismatch))
        self.assertEqual(len(cases), 10)
        for case, line, rows in compare(cases):
            self.assertEqual(line.split("|")[-1], "-", case)
            self.assertNotEqual(line, "-", case)
            self.assertEqual(rows[2][0], "ok", case)
            self.assertEqual(rows[3][:3], ["context", None, None], case)


if __name__ == "__main__":
    unittest.main()
