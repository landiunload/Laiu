"""Independent Lean and browser readings of the same spoken turns."""
import csv
from itertools import product
import subprocess
import unittest

import concise
from test_input_reply import ROOT, speech

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/Tea.olean"
PEOPLE = ("Mia", "Lia", "Rin")
FIRST = (0, 1, 0)
SECOND = (1, 0, 0)


def compare(cases):
    def label(t):
        return f"{PEOPLE[t[0]]} → {PEOPLE[t[1]]}: "

    def turn(t):
        return " ".join(map(str, t))

    web, records = [], []
    for ask, answer, first, second in cases:
        pause = "\n" if first[2] == second[2] else "\n\n"
        web.append((label(first) + ask + pause + label(second) + answer, "group"))
        records.append("|".join((turn(first), turn(second), ask.replace("? ", "?~"), answer)))
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/tea.lean"]
    result = subprocess.run(command, cwd=ROOT / "Lean", input="\n".join(records) + "\n",
                            encoding="utf-8", capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return zip(cases, result.stdout.splitlines(), speech(web), strict=True)


@unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.Tea")
class TeaLean(unittest.TestCase):
    def test_expansion_and_contraction(self):
        cases, expected = [], []

        def pair(ask, short, full, intent, item, name, call, first, second):
            for raw, other, action in ((short, full, "expand"), (full, short, "shorten")):
                cases.append((ask, raw, first, second))
                expected.append([action, other, intent, item, name, call, str(second[0]), str(second[1])])

        for s in concise.picnic():
            pair(s["ask"], s["short"], s["full"], s["intent"], s["item"], s["name"], "", FIRST, SECOND)
        self.assertEqual(len(cases), 108)

        # Exchange roles and give the other speaker an independent nickname.
        with (ROOT / "Корпус/picnic.tsv").open(encoding="utf-8") as file:
            items = [row["form"] for row in csv.DictReader(file, delimiter="\t")]
        self.assertEqual(len(items), 16)
        for obj in [*items, "ил", "мупу", "мулом пува", "ви пува"]:
            for intent, body, answer, courtesy in (
                    ("choose", obj, "и ми", "малэ"), ("yes", "ла", "и ми", "малэ"),
                    ("no", "ли", "и ли ми", "малу")):
                ask = "эмас а ми?" if intent == "choose" else f"а ми {obj} эм?"
                for layout in ("пипулун, {}, {c}.", "{}, пипулун, {c}.", "{}, {c}, пипулун."):
                    pair("випуналун, " + ask, layout.format(body, c=courtesy),
                         layout.format(answer + " " + obj, c=courtesy), intent, obj,
                         "випуналун", "пипулун", SECOND, FIRST)

        self.assertEqual(len(cases), 468)
        for (case, line, rows), want in zip(compare(cases), expected, strict=True):
            self.assertEqual(line.split("|"), want, case)
            expanded, short = (want[1], None) if want[0] == "expand" else (None, want[1])
            self.assertEqual(rows[-1][:3], ["ok", expanded, short], case)

    def test_no_invented_or_changed_preference(self):
        ask, offer = "эмас а ми?", "ми нэпу эм?"
        cases = [(ask, answer, FIRST, SECOND) for answer in (
            "пипулун, малэ.", "мэли ир, малу.", "мэли ир, малэ.", "мэли вумипо, малэ.",
            "ир, малэ.", "и ми мэли вумипо, малэ.", "ла, малэ.", "ли, малу.",
            "нэпу малэ.", "нэпу, малэ?", "нэпу, малу.", "и ми нэпу, малу.")]
        cases.extend((offer, answer, FIRST, SECOND) for answer in (
            "мупу, малэ.", "и ми мупу, малэ.", "и ми нэпу.", "и ми нэпу, малу.",
            "и ли ми нэпу, малэ.", "о ми нэпу, малэ.", "и ми лу нэпу, малэ.",
            "ла, малэ, малу.", "ла, пипулун, арун.", "ла, малэ, пипулун, малу."))
        cases.extend((q, "нэпу, малэ.", FIRST, SECOND) for q in (
            "эмас а пи?", "эмас а ми? эмас а пи?", "эмас а ми? эмас а ми?",
            "эмас а ли ми?", "эмас о ми?", "эмас а ми лу?"))
        cases.extend([("ми ви пува эм?", "и ми пува, малэ.", FIRST, SECOND),
                      ("а ли ми нэпу эм?", "и ми нэпу, малэ.", FIRST, SECOND)])
        for second, (q, reply) in product(
                (FIRST, (2, 0, 0), (1, 2, 0), (1, 0, 1)),
                ((ask, "нэпу, малэ."), (offer, "ла, малэ."), (offer, "ли, малу."),
                 (ask, "и ми нэпу, малэ."), (offer, "и ли ми нэпу, малу."))):
            cases.append((q, reply, FIRST, second))
        self.assertEqual(len(cases), 50)
        for case, line, rows in compare(cases):
            self.assertEqual(line, "-", case)
            # A different full sentence may stand by itself.
            self.assertEqual(rows[-1][1:3], [None, None], case)


if __name__ == "__main__":
    unittest.main()
