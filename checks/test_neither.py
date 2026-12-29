"""Independent polarity and speaker checks for ‘мэсо’ after a direct answer."""
from itertools import product
import re
import subprocess
import unittest

from test_core_standard import cuts
from test_input_echo import stock
from test_input_reply import ROOT, speech
from test_input_talk import browser
from test_too_lean import A, B, PEOPLE


class Neither(unittest.TestCase):
    def test_examples(self):
        pairs = [
            ("мил мэлуми вумипо эм?\nли.", "мэсо ли, витупулун.",
             "и мэсо ли мил мэлуми вумипо, витупулун."),
            ("мил мэлуми вумипо эм?\nла.", "мэсо.", "и мэсо мил мэлуми вумипо."),
            ("и ли пи ви санису.", "мэсо ли.", "и мэсо ли пи ви санису."),
            ("нэм нувэ эм?\nвимун, ли.", "арун, мэсо ли.", "арун, и мэсо ли нэм нувэ."),
        ]
        for brief in (True, False):
            cases = [[past + "\n" + (short if brief else full), True, True] for past, short, full in pairs]
            for case, (_, short, full), row in zip(cases, pairs, browser(cases), strict=True):
                expected = ["ok", full, None, None] if brief else ["ok", None, short, full]
                self.assertEqual(row, expected, case)

    def test_no_invented_affirmation_or_negation(self):
        prior = ["и пи ви вумипо.", "пи ви вумипо эм?\nла."]
        negative = ["и ли пи ви вумипо.", "пи ви вумипо эм?\nли."]
        cases = [p + "\nмэсо ли." for p in prior] + [p + "\nмэсо." for p in negative]
        cases += [p + "\nли мэсо." for p in prior + negative]
        for case, row in zip(cases, browser([[s, True, True] for s in cases]), strict=True):
            self.assertIsNone(row[1], case)
            self.assertIsNone(row[2], case)

    def test_do_not_guess_a_referent(self):
        q = "Mia → Lia: пи ви вумипо эм?"
        no = "Lia → Mia: ли."
        last = "Mia → Lia: мэсо ли."
        cases = ["\n".join((first, no, last)) for first in (
            "Mia → Lia: ми но эм?\n" + q, q + " пи вэкэм эм?", "Mia → Lia: а ли пи ви вумипо эм?",
            "Mia → Lia: и мит «пи ви вумипо эм?».", "Mia → Lia: пи ви вумипо лу эм?",
            "Mia → Lia: пи то эм?", "Mia → Lia: пи мэли вумипо эм?")]
        cases += ["\n".join((q, middle, last)) for middle in (
            no + "\n", "Rin → Mia: ли.", "Lia → Rin: ли.", no + "\nRin → Dao: мали.",
            "Lia → Mia: #1 ли.", no + " ли.", no + " на эм?", no + "\nLia → Mia: мэсо ли.")]
        for label in ("Rin → Lia", "Mia → Rin", "Lia → Mia"):
            cases.append("\n".join((q, no, label + ": мэсо ли.")))
        for case, row in zip(cases, browser([[s, "group", True] for s in cases]), strict=True):
            self.assertIsNone(row[1], case)

    def test_joins_under_loss_of_length_and_spaces(self):
        # ‘и ли’ has an exact competitor, ‘или’ (river). The one-word
        # alternative omitted by cuts must be checked separately as well.
        self.assertIn("или", stock())
        for spoken, answer in (("мэсо ли", "ли"), ("мэсо", "ла")):
            word = spoken.replace(" ", "")
            forms = cuts(stock(), [word], loss=True).get(word, set())
            if word in stock():
                forms.add((word,))
            candidates = sorted(" ".join(parts) + "." for parts in forms)
            cases = [("мил нувэ эм?\n" + answer + ".\n" + option,) for option in candidates]
            actual = [text for text, rows in zip(candidates, speech(cases), strict=True)
                      if all(row[0] == "ok" for row in rows)]
            self.assertEqual(actual, [spoken + "."])


BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/Neither.olean"
CALLS = ("{}", "вимун, {}", "{}, витупулун")
RESPONSES = (("ла", ""), ("ли", "ли "))


def compare(cases):
    records, group = [], []
    for case in cases:
        fields, lines = [], []
        for i, (turn, text) in enumerate(case):
            if i and case[i - 1][0][2] != turn[2]:
                lines.append("")
            lines.append(f"{PEOPLE[turn[0]]} → {PEOPLE[turn[1]]}: {text}")
            fields.extend((" ".join(map(str, turn)), text))
        records.append("|".join(fields))
        group.append(("\n".join(lines), "group"))
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/neither.lean"]
    result = subprocess.run(command, cwd=ROOT / "Lean", input="\n".join(records) + "\n",
                            encoding="utf-8", capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return zip(cases, result.stdout.splitlines(), speech(group), strict=True)


@unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.Neither")
class AgreementLean(unittest.TestCase):
    def assert_exchange(self, cases, goals):
        for (case, lean, browser_rows), goal in zip(compare(cases), goals, strict=True):
            with self.subTest(case=case):
                self.assertEqual(lean.split("|"), goal)
                action, other, statement = goal
                self.assertEqual([r[0] for r in browser_rows], ["ok"] * len(case))
                self.assertEqual(browser_rows[-2][1] or case[-2][1], statement)
                self.assertEqual(browser_rows[-1][:3], ["ok", other, None]
                                 if action == "expand" else ["ok", None, other])

    def test_spoken_walk(self):
        import concise

        cases, goals = [], []
        for row in concise.stroll():
            predicate = row["ask"].removesuffix(" эм?")
            self.assertIn(row["reply"], ("ла.", "ли."))
            statement = ("и ли " if row["reply"] == "ли." else "и ") + predicate + "."
            for mode, line, expected in (("expand", "short", "full"), ("shorten", "full", "short")):
                cases.append([(A, row["ask"]), (B, row["reply"]), (A, row[line])])
                goals.append([mode, row[expected], statement])
        self.assertEqual(len(cases), 96)
        self.assert_exchange(cases, goals)

    def test_polarity_and_names_in_each_turn(self):
        cases, goals = [], []
        totals = {"ла": [0, 0, 0], "ли": [0, 0, 0]}
        predicates = (
            "пи випику", "мил мэлуми вумипо", "нэм нувэ", "ми ки", "бис биром",
            "пи нибопо булуку", "мэло бусипо бэмусу", "би бэмусу", "ми мулом пува", "ри вэн",
        )
        for phrase, who, (particle, neg), ask, respond, agree in product(
                predicates, ("", "а "), RESPONSES, CALLS, CALLS, CALLS):
            prompt = ask.format(who + phrase + " эм") + "?"
            answer = respond.format(particle) + "."
            report = respond.format("и " + neg + phrase) + "."
            full = agree.format("и мэсо " + neg + phrase) + "."
            short = agree.format(("мэсо " + neg).strip()) + "."
            if not who:  # Both forms start with the question already shortened.
                totals[particle][0] += 1
                for i, line in enumerate((full, short), 1):
                    totals[particle][i] += len(re.findall("[аиоуэ]", prompt + answer + line))
            for direction, text, other in (("expand", short, full), ("shorten", full, short)):
                cases.append([(A, prompt), (B, answer), (A, text)])
                goals.append([direction, other, report])
        self.assertEqual(len(cases), 2160)
        self.assertEqual(totals, {"ла": [270, 5400, 3915], "ли": [270, 5670, 4185]})
        self.assert_exchange(cases, goals)

    def test_shared_direct_report(self):
        cases, goals = [], []
        for phrase, (_, neg), first, second in product(
                ("ми но", "пи ви санису", "мил нумипул витупу", "би бэмусу",
                 "пи нибопо булуку", "нэм нувэ", "ри мабан", "ми ки"), RESPONSES, CALLS, CALLS):
            report = first.format("и " + neg + phrase) + "."
            full = second.format("и мэсо " + neg + phrase) + "."
            short = second.format(("мэсо " + neg).strip()) + "."
            for direction, text, other in (("expand", short, full), ("shorten", full, short)):
                cases.append([(B, report), (A, text)])
                goals.append([direction, other, report])
        self.assertEqual(len(cases), 288)
        self.assert_exchange(cases, goals)

    def test_do_not_silently_change_the_appraisal(self):
        question = (A, "мил нумипул витупу эм?")
        no, neither = (B, "ли."), (A, "мэсо ли.")
        cases = [[question, no, (A, phrase)] for phrase in (
            "мэсо.", "ли мэсо.", "мэсо ли?", "мэсо ли!", "мэсо ли ли.", "мэсо ли, малэ.",
            "вимун, мэсо ли, витупулун.", "и мэсо ли мил витупу.", "и мэсо ли мил ви витупу.",
            "и мэсо ли пи нумипул витупу.", "и мэсо мил нумипул витупу.", "и мэсо ли мил лу нумипул витупу.")]
        cases.extend([[(A, prompt), no, neither] for prompt in (
            "а ли мил нумипул витупу эм?", "мил витупу лам?", "мил а эм?", "мил арун эм?",
            "мил мэли витупу эм?", "мэло и эм?", "пи витупу ло эм?", "пи то эм?", "ми но эм? ми ки эм?")])
        cases.extend([[question, (B, answer), neither] for answer in (
            "ла.", "ли!", "ли. на эм?", "ли, малэ.", "ли, арун, вимун.", "ли. ли.")])
        cases.extend([[(B, report), neither] for report in (
            "и мил витупу.", "и ли мил а.", "и ли мил витупу сули.", "и ли мил лу витупу.",
            "и ли мил мэли витупу.", "и мэсо ли мил витупу.", "а ли мил витупу.")])
        cases.extend([[question, no, (last, neither[1])] for last in (B, (0, 2, 4), (2, 1, 4), (0, 1, 6))])
        cases.extend([[question, (middle, "ли."), neither] for middle in (A, (1, 2, 4), (2, 0, 4), (1, 0, 6))])
        cases += [[question, question, no, neither], [no, neither], [neither]]
        self.assertEqual(len(cases), 45)
        for case, lean, rows in compare(cases):
            with self.subTest(case=case):
                self.assertEqual(lean, "-")
                self.assertIsNone(rows[-1][1])
                self.assertIsNone(rows[-1][2])
