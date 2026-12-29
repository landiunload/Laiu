"""Read the same ‘а эм?’ turn in Lean and in the conversation editor."""
from itertools import product
import subprocess
import unittest

import concise
from test_input_reply import ROOT, speech
from test_too_lean import A, B, PEOPLE

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/AndYou.olean"


def compare(cases):
    def label(t):
        return f"{PEOPLE[t[0]]} → {PEOPLE[t[1]]}: "

    def turn(t):
        return " ".join(map(str, t))

    web, records = [], []
    for first, line, second, reply in cases:
        pause = "\n" if first[2] == second[2] else "\n\n"
        web.append((label(first) + line + pause + label(second) + reply, "group"))
        records.append("|".join((turn(first), line, turn(second), reply)))
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/andyou.lean"]
    result = subprocess.run(command, cwd=ROOT / "Lean", input="\n".join(records) + "\n",
                            encoding="utf-8", capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return zip(cases, result.stdout.splitlines(), speech(web), strict=True)


@unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.AndYou")
class AndYouLean(unittest.TestCase):
    def test_rain(self):
        cases, expected = [], []
        for scene in concise.rain():
            for key, other in (("short", "full"), ("full", "short")):
                cases.append((A, scene[key], B, scene["answer"]))
                expected.append(scene[other])
        self.assertEqual(len(cases), 96)
        for (case, line, rows), want in zip(compare(cases), expected, strict=True):
            action, words, content, *_, reply = line.split("|")
            self.assertEqual(words, want, case)
            change = want.split(". ")[1]
            self.assertEqual(rows[1][:3], ["ok", change, None] if action == "expand"
                             else ["ok", None, change], case)
            subject = "и " if case[-1] == "ла." else "и ли "
            self.assertEqual(reply, subject + content + ".", case)
            self.assertEqual(rows[-1][:3], ["ok", reply, None], case)

    def test_three_independent_addresses_and_two_polarities(self):
        tails = (
            "ми мунису", "мил нувэ", "пи випику", "би бэнупу", "бис биром",
            "мэло тив", "ро мэми", "нэм нувэ", "ву пулика", "нум мупу",
            "ми мулом мунису", "мил ви вумипо", "пи ви випику", "би мулом мон",
            "ри вэн", "ри мабан", "ри мэнат", "ми но", "ми ки", "вэн",
        )
        openings = (("{}.", ""), ("арун, {}.", "арун,"), ("{}, вимун.", ",вимун"))
        questions = (("{}?", ""), ("випикулун, {}?", "випикулун,"), ("{}, коурун?", ",коурун"))
        answers = ("{}.", "пувалун, {}.", "{}, арилун.")
        cases, expected = [], []
        for (i, tail), (claim, call), (ask, own), reply, (particle, subject) in product(
                enumerate(tails), openings, questions, answers, (("ла", "и "), ("ли", "и ли "))):
            first, second = (B, A) if i % 2 else (A, B)
            content = "ри вэн" if tail == "вэн" else tail
            statement = claim.format("и " + tail) + " "
            full, short = ask.format("а " + content + " эм"), ask.format("а эм")
            restored = reply.format(subject + content)
            for spoken, other, action in ((short, full, "expand"), (full, short, "shorten")):
                cases.append((first, statement + spoken, second, reply.format(particle)))
                expected.append(([action, statement + other, content, call, own, *map(str, first), restored],
                                 [other, None] if action == "expand" else [None, other]))
        self.assertEqual(len(cases), 2160)
        for (case, line, rows), (meaning, change) in zip(compare(cases), expected, strict=True):
            self.assertEqual(line.split("|"), meaning, case)
            claim, question, reply = rows
            self.assertEqual(claim[0], "ok", case)
            self.assertEqual(question[:4], ["ok", *change, "question"], case)
            self.assertEqual(reply[:4], ["ok", meaning[-1], None, "reply"], case)

    def test_keep_the_antecedent_in_the_same_turn(self):
        cases = [(A, line + " а эм?", B, "ла.") for line in (
            "и мил а.", "а мил нувэ.", "у мил нувэ.", "и мэсо мил нувэ.", "и ли мил нувэ.",
            "и мил ло нувэ.", "и мил лу нувэ.", "и мил нувэ?", "и мил нувэ!", "и мил нувэ ин тив.",
            "и пи то.", "и пи ариам.", "и пи арилун.", "и пи ви ир.", "и пи мэли вимуку.",
            "и пи ви сим вимуку.", "и пи вимуку сули.", "и мит «и мил нувэ».",
            "и мил нувэ. и мил випику.", "и мил нувэ. мали.", "арун, и мил нувэ, вимун.",
        )]
        cases += [(A, "и пи ви випику. " + ask, B, "ли.") for ask in (
            "а эм.", "а эм!", "а эм? мали.", "арун, а эм, вимун?", "а эм, малэ?",
            "а пи випику эм?", "а пи ви вимуку эм?", "а пи мулом випику эм?", "а мил ви випику эм?",
            "а пи лу ви випику эм?", "а ли пи ви випику эм?", "и пи ви випику эм?",
        )]
        self.assertEqual(len(cases), 33)
        for case, line, rows in compare(cases):
            self.assertEqual(line, "-", case)
            # Other complete questions may still license a regular answer.
            self.assertFalse(any(row[2] == "а эм?" for row in rows), case)
            if "а эм" in case[1]:
                self.assertFalse(any(row[1] and " эм" in row[1] for row in rows[:-1]), case)

    def test_answer_belongs_to_the_interlocutor_here_and_now(self):
        cases = [(A, "и би бэнупу. " + question, respondent, reply)
                 for question, respondent, reply in product(
                     ("а эм?", "а би бэнупу эм?"), (A, (1, 2, 4), (2, 0, 4), (1, 0, 5)),
                     ("ла.", "арун, ли.", "ла, вимун."))]
        self.assertEqual(len(cases), 24)
        for case, line, rows in compare(cases):
            self.assertEqual(line.split("|")[2:], ["би бэнупу", "", "", *map(str, A), "-"], case)
            self.assertEqual(rows[1][0], "ok", case)
            self.assertEqual(rows[-1][:3], ["context", None, None], case)


if __name__ == "__main__":
    unittest.main()
