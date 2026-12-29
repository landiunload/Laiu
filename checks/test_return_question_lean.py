"""Compare reciprocal questions in Lean and the browser, including both answers."""
import csv
from itertools import product
import subprocess
import unittest

import concise
from test_input_reply import ROOT, speech
from test_too_lean import A, B, PEOPLE

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/ReturnQuestion.olean"
POLARITY = (("ла", "и "), ("ли", "и ли "))


def vocabulary(name):
    with (ROOT / f"Корпус/{name}.tsv").open(encoding="utf-8") as f:
        return [row["form"] for row in csv.DictReader(f, delimiter="\t")]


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
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/returnquestion.lean"]
    result = subprocess.run(command, cwd=ROOT / "Lean", input="\n".join(records) + "\n",
                            encoding="utf-8", capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return zip(cases, result.stdout.splitlines(), speech(web), strict=True)


@unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ReturnQuestion")
class ReturnQuestionLean(unittest.TestCase):
    def assert_dialogues(self, cases, expected, count):
        self.assertEqual(len(cases), count)
        for (case, line, rows), meaning in zip(compare(cases), expected, strict=True):
            with self.subTest(case=case):
                self.assertEqual(line.split("|"), meaning)
                opening, first, full, short, last = meaning
                self.assertEqual([r[0] for r in rows], ["ok"] * 4)
                self.assertEqual(rows[0][1] or case[1], opening)
                self.assertEqual(rows[1][1], first)
                question = case[3].split(". ")[1]
                self.assertEqual(rows[2][1] or question, full)
                self.assertEqual(rows[2][2], None if question == short else short)
                self.assertEqual(rows[3][1], last)

    def test_nest_including_omitted_subjects(self):
        cases, expected = [], []
        for scene in concise.nest():
            ask = "а " + scene["ask"]
            answer, full = scene["full"].split(". ")
            short = scene["short"].split(". ")[1]
            omitted = full.replace(ask[:-1], scene["ask"][:-1])
            self.assertNotEqual(full, omitted)
            content = scene["ask"].removesuffix(" эм?") + "."
            first = ("и " if answer == "ла" else "и ли ") + content
            last = ("и " if scene["answer"] == "ла." else "и ли ") + content
            for opening, follow in ((ask, full), (scene["ask"], full),
                                    (scene["ask"], omitted), (scene["ask"], short)):
                cases.append((A, opening, B, answer + ". " + follow, A, scene["answer"]))
                expected.append([ask, first, full, short, last])
        self.assert_dialogues(cases, expected, 384)

    def test_each_call_has_its_own_position(self):
        cases, expected = [], []
        for tail, opening, reply, follow, last, (a, who), (b, other) in product(
                ("мил мэлуми вумипо", "пи випику", "ри вэн"),
                ("{}?", "арун, {}?", "{}, вимун?"),
                ("{}.", "арилун, {}.", "{}, пувалун."),
                ("{}?", "випикулун, {}?", "{}, коурун?"),
                ("{}.", "витупулун, {}.", "{}, вумиполун."), POLARITY, POLARITY):
            ask = opening.format("а " + tail + " эм")
            full, short = follow.format("а " + tail + " эм"), follow.format("на эм")
            for question in (full, short):
                first = opening.format(tail + " эм") if question == short else ask
                cases.append((B, first, A, reply.format(a) + " " + question, B, last.format(b)))
                expected.append([ask, reply.format(who + tail), full, short, last.format(other + tail)])
        self.assert_dialogues(cases, expected, 1944)

    def test_licensed_predicates_with_both_answers(self):
        cases, expected = [], []
        tails = ("ми нэпу", "мил нувэ", "пи санису", "би бэнупу", "бис бибуку",
                 "мэло ви пува", "ро мэра", "нэм нувэ", "ву пулика", "нум пубэн",
                 "ми но", "ми ки", "ри вэн", "ри мабан", "ри мэнат")
        for tail, (a, who), (b, other) in product(tails, POLARITY, POLARITY):
            full = "а " + tail + " эм?"
            for question in (full, "на эм?"):
                cases.append((A, tail + " эм?", B, a + ". " + question, A, b + "."))
                expected.append([full, who + tail + ".", full, "на эм?", other + tail + "."])
        self.assert_dialogues(cases, expected, 120)

    def test_current_nouns_and_modifiers_with_two_short_questions(self):
        # Read the source lists, so a stale include_str in an incremental Lean
        # build cannot silently discard a newly introduced or renamed word.
        heads = {
            "пува": "момос мисунэ насэс бипуби мулутан билупо",
            "вэрэл": "вэпими нипуни",
            "пувир": "рэтир пувими нусус",
            "вумипо": "мэлуми мэбини нумипул мэринэ милупол",
            "булуку": "сосом нибопо пунуми",
            "субану": "висуни пувэпо",
            "тив": "мэмуни",
            "бэмусу": "бусипо",
            "ласипо": "павивэ вупони носэпо ламилон вилитан",
        }
        pairs = [(a, n) for n, words in heads.items() for a in words.split()]
        self.assertCountEqual([a for a, _ in pairs], vocabulary("petal"))
        tails = ["мил " + noun for noun in vocabulary("nest")]
        tails.extend(f"мэло {a} {n}" for a, n in pairs)
        cases, expected = [], []
        for tail, (a, who), (b, other) in product(tails, POLARITY, POLARITY):
            full = "а " + tail + " эм?"
            cases.append((A, tail + " эм?", B, a + ". на эм?", A, b + "."))
            expected.append([full, who + tail + ".", full, "на эм?", other + tail + "."])
        self.assert_dialogues(cases, expected, 272)

    def test_no_collapsing_a_different_predicate(self):
        cases = [(A, "а мил ви вумипо эм?", B, "ли. " + question, A, "ла.") for question in (
            "а мил вумипо эм?", "а мил ви вимуку эм?", "а мил мулом вумипо эм?", "а пи ви вумипо эм?",
            "а ли мил ви вумипо эм?", "а мил лу ви вумипо эм?", "а мил ви вумипо лам?",
        )]
        for case, line, rows in compare(cases):
            self.assertEqual(line, "-", case)
            self.assertNotEqual(rows[2][2], "на эм?", case)

    def test_block_conflicting_sources_and_ineligible_predicates(self):
        opening = "а мил нувэ эм?"
        cases = [(A, q, B, "ли. на эм?", A, "ла.") for q in (
            "", "а мил нувэ эм?\nа пи випику эм?", "а мил нувэ эм? а пи випику эм?",
            "а мил нувэ лам?", "а ли мил нувэ эм?", "а мил нувэ сули эм?", "а мил ви ир эм?",
            "а мил мэли нувэ эм?", "а мил о эм?", "а мил то эм?", "и мит «а мил нувэ эм?».",
            "и мил нувэ.", "арун, а мил нувэ эм, вимун?", "а ри сим эм?",
        )]
        cases += [(A, opening, t, "ли. на эм?", A, "ла.")
                  for t in (A, (1, 2, 4), (2, 0, 4), (1, 0, 5))]
        cases.extend((A, "а ри " + word + " эм?", B, "ла. на эм?", A, "ли.")
                     for word in vocabulary("petal"))
        self.assertEqual(len(cases), 46)
        for case, line, rows in compare(cases):
            self.assertEqual(line, "-", case)
            self.assertIsNone(rows[-2][1], case)

    def test_last_turn_must_reverse_the_previous_one(self):
        cases = [(A, "мил нувэ эм?", B, a + ". на эм?", t, b + ".")
                 for t, (a, _), (b, _) in product((B, (1, 2, 4), (2, 1, 4), (0, 1, 5)),
                                                   POLARITY, POLARITY)]
        self.assertEqual(len(cases), 16)
        for case, line, rows in compare(cases):
            self.assertNotEqual(line, "-", case)
            self.assertEqual(line.split("|")[-1], "-", case)
            self.assertEqual(rows[3][:3], ["context", None, None], case)


if __name__ == "__main__":
    unittest.main()
