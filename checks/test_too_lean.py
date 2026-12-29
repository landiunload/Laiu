"""Cross-check the meaning of ‘мэсо’ in the formal and browser readers."""
import itertools
import subprocess
import unittest

import concise
import endearments
from test_input_echo import stock
from test_input_reply import ROOT, speech

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/MeToo.olean"
PEOPLE = ("Mia", "Lia", "Rin")
A = (0, 1, 4)
B = (1, 0, 4)


def compare(cases):
    def label(t):
        return f"{PEOPLE[t[0]]} → {PEOPLE[t[1]]}: "

    def turn(t):
        return " ".join(map(str, t))

    web, records = [], []
    for prior, answer, first, second in cases:
        pause = "\n" if first[2] == second[2] else "\n\n"
        source = label(first) + prior + pause if prior else ""
        web.append((source + label(second) + answer, "group"))
        records.append("|".join((turn(first), turn(second), prior.replace(". ", ".~"), answer)))
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/too.lean"]
    result = subprocess.run(command, cwd=ROOT / "Lean", input="\n".join(records) + "\n",
                            encoding="utf-8", capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return zip(cases, result.stdout.splitlines(), speech(web), strict=True)


@unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.MeToo")
class MeTooLean(unittest.TestCase):
    def test_shore(self):
        cases, expected = [], []
        for scene in concise.shore():
            for key, other in (("short", "full"), ("full", "short")):
                cases.append((scene["ask"], scene[key], A, B))
                expected.append(scene[other])
        self.assertEqual(len(cases), 48)
        for (case, line, rows), want in zip(compare(cases), expected, strict=True):
            action, words, *_ = line.split("|")
            self.assertEqual(words, want, case)
            self.assertEqual(rows[-1][:3], ["ok", words, None] if action == "expand"
                             else ["ok", None, words], case)

    def test_two_speakers_and_two_independent_names(self):
        tails = (
            "ми нэпу", "ми ви вумипо", "мил нувэ", "мил ви вумипо", "пи вовипо", "пи ви санису",
            "би бавипу", "би мулом мон", "бис биром", "бис сим биром", "мэло тив", "мэло ви вабику",
            "ро мэми", "ро сим мэра", "нэм нувэ", "нэм ви вэкэм", "ву пулика", "ву мулом пува",
            "нум мупу", "нум нар ил", "ри вэн", "ри мабан", "ри мэнат", "ми но", "ми ки", "вэн",
        )
        first_names = (("{}.", ""), ("арилун, {}.", "арилун,"), ("{}, вимун.", ",вимун"))
        second_names = (("{}.", ""), ("вимукулун, {}.", "вимукулун,"), ("{}, коурун.", ",коурун"))
        cases, expected = [], []
        for (first, second), (address, call), (reply, own), words in itertools.product(
                ((A, B), (B, A)), first_names, second_names, tails):
            claim = address.format("и " + words)
            content = "ри вэн" if words == "вэн" else words
            full = reply.format("и мэсо " + content)
            short = reply.format("мэсо")
            for spoken, other, action in ((short, full, "expand"), (full, short, "shorten")):
                cases.append((claim, spoken, first, second))
                expected.append([action, other, content, call, own, *map(str, second)])
        self.assertEqual(len(cases), 936)
        for (case, line, rows), want in zip(compare(cases), expected, strict=True):
            self.assertEqual(line.split("|"), want, case)
            expanded, short = (want[1], None) if want[0] == "expand" else (None, want[1])
            self.assertEqual(rows[-1][:3], ["ok", expanded, short], case)

    def test_every_registered_call_and_simple_object(self):
        forms = stock()
        cases, expected = [], []

        def check(content, ending=""):
            cases.append(("и " + content + ".", "мэсо" + ending + ".", A, B))
            expanded = "и мэсо " + content + ending + "."
            expected.append(["expand", expanded, content, "", ending.replace(" ", ""), *map(str, B)])

        for name in sorted(endearments.names()):
            check("ми мупу", ", " + name)
        for word, entry in sorted(forms.items()):
            if entry["group"] == "Существительные" and word != "ир":
                check("пи " + word)
            if entry["group"] == "Прилагательные" and word != "мэли":
                check("пи " + word + " вумипо")
        # All 1030 calls, 744 simple nouns and 138 attributive adjectives.
        self.assertEqual(len(cases), 1912)
        for (case, line, rows), want in zip(compare(cases), expected, strict=True):
            self.assertEqual(line.split("|"), want, case)
            self.assertEqual(rows[-1][:3], ["ok", want[1], None], case)

    def test_no_change_of_stance_partners_or_scope(self):
        claim = "и пи ви вимуку."
        cases = [(prior, "мэсо.", A, B) for prior in (
            "", "и пи ви вимуку?", "и пи ви вимуку!", "и пи ви вимуку. и пи нувэ.",
            "и пи ви вимуку. мали.", "а пи ви вимуку.", "у пи ви вимуку.", "ила пи ви вимуку.",
            "и ли пи ви вимуку.", "и пи ло ви вимуку.", "и пи лу ви вимуку.", "и пи ви вимуку ин тив.",
            "и пи то.", "и пи ви ир.", "и пи мэли вимуку.", "и пи ви сим вимуку.", "и пи вимуку сули.",
            "и пи коур.", "и пи ариам.", "и пи арилун.", "и пи а.", "и мэсо пи ви вимуку.",
            "и ри сим.", "и ми нэпу, малэ.", "арун, и пи ви вимуку, вимун.", "и мит «и пи ви вимуку».")]
        cases.extend((claim, answer, A, B) for answer in (
            "и мэсо.", "мэсо!", "мэсо?", "мэс о.", "мэсо, малэ.", "мэсо, мэли ир.",
            "и мэсо пи вимуку.", "и мэсо пи сим вимуку.", "и мэсо пи ви ну.", "и мэсо мил ви вимуку.",
            "и мэсо пи ло ви вимуку.", "а мэсо пи ви вимуку.", "арун, мэсо, вимун.", "мэсо, вимун, малу."))
        for second, reply in itertools.product((A, (1, 2, 4), (2, 0, 4), (1, 0, 5)),
                                                ("мэсо.", "и мэсо пи ви вимуку.")):
            cases.append((claim, reply, A, second))
        self.assertEqual(len(cases), 48)
        for case, line, rows in compare(cases):
            self.assertEqual(line, "-", case)
            self.assertEqual(rows[-1][1:3], [None, None], case)


if __name__ == "__main__":
    unittest.main()
