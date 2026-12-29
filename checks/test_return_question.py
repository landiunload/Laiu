"""Direct answers and reciprocal questions keep their own polarity and scope."""
from collections import defaultdict
from itertools import product
import re
import unittest

from test_experience import S, Q, group, run
from test_input_echo import stock
from test_input_reply import speech


class ReturnQuestion(unittest.TestCase):
    def test_return_is_not_a_way_to_choose_the_last_of_two_questions(self):
        ambiguous, numbered, expected = [], [], []
        for first, second, earlier, later in (
                ("ми но эм?", "ми ки эм?", "ми но", "ми ки"),
                ("мил и эм?", "мэло и эм?", "мил и", "мэло и"),
                ("мил нувэ эм?", "пи випику эм?", "мил нувэ", "пи випику")):
            prefix = S + first + "\n" + S + second + "\n" + Q
            for reply in ("ла.", "ли.", "арун, ла.", "ли, вимун."):
                case = prefix + reply + " на эм?\n" + S + "ли."
                ambiguous.append((case, "group"))
            # Explicit numbered choices still work for the earlier readers.
            if first.startswith(("ми ", "мил и ")):
                numbered.extend((prefix + f"#{n} ла. на эм?", "group") for n in (1, 2))
                expected.extend([earlier, later])
        for case, rows in zip(ambiguous, speech(ambiguous), strict=True):
            self.assertEqual(rows[2][:3], ["context", None, None], case)
            self.assertIsNone(rows[3][1], case)
            self.assertIsNone(rows[4][1], case)
        for rows, selected in zip(speech(numbered), expected, strict=True):
            self.assertEqual(rows[-1][:2], ["ok", "а " + selected + " эм?"])

    def test_replay_the_whole_dialogue(self):
        cases, expected = [], []
        for tail, agree, end, frame in product(
                ("мил нувэ", "ми но", "пи випику", "ро мэра", "би бэнупу", "бис бибуку",
                 "ри вэн", "мэло ви пува", "нэм нувэ", "мил ви вумипо"),
                ("ла", "ли"), ("ла", "ли"), ("{}?", "арун, {}?", "{}, арилун?")):
            first = S + "а " + tail + " эм?"
            reply = Q + "вимун, " + agree + ". "
            ask = "а " + tail + " эм"
            last = S + end + ", вумиполун."
            cases.append(group("", first, reply + frame.format(ask), last))
            expected.append(reply + frame.format("на эм"))
        self.assertEqual(len(cases), 120)
        for case, (rows, short, *_), want in zip(cases, run(cases), expected, strict=True):
            self.assertTrue(all(r[0] == "ok" for r in rows), case)
            self.assertEqual(short.splitlines()[1], want, case)

    def test_no_new_reading_across_a_break_or_a_change_of_perspective(self):
        opening = S + "а мил нувэ эм?"
        exchange = Q + "ли. на эм?"
        cases = [group("", q, exchange) for q in (
            S + "и мил нувэ.", S + "а мил нувэ!", S + "а мил нувэ лам?",
            S + "а ли мил нувэ эм?", S + "а мил нувэ сули эм?", S + "а мил ви ир эм?",
            S + "а мил мэли нувэ эм?", S + "а мил о эм?", S + "а мил то эм?",
            S + "а мил нувэ эм? а пи випику эм?", S + "и мит «а мил нувэ эм?».",
            S + "арун, а мил нувэ эм, вимун?", S + "а ри сим эм?",
        )]
        cases += [group("", opening, Q + a) for a in (
            "ла. а эм?", "ли. а эм?", "ла, на эм?", "ли! на эм?", "на эм?", "ла. на эм.",
            "ла. мали. на эм?", "ли. на эм, малэ?", "ли. арун, на эм, вимун?",
        )]
        cases += [group("", opening, gap, exchange) for gap in ("", "Rin → Lia: мали.", Q + "ла.")]
        cases += [group("", opening, who + "ли. на эм?") for who in ("Lia → Rin: ", S, "Rin → Mia: ")]
        for case, rows in zip(cases, speech([(text, mode) for text, _, mode in cases]), strict=True):
            self.assertIsNone(rows[-1][1], case)

    def test_the_sentence_break_is_a_real_cue(self):
        # As in input_spoken, consecutive words may share one sound,
        # provided each word advances. Enumerate every break, or no break.
        forms = defaultdict(list)
        for word in stock():
            forms[re.sub(r"(.)\1+", r"\1", word)].append(word)

        def paths(sound, start=0):
            if start == len(sound):
                yield ()
                return
            for stop in range(start + 1, len(sound) + 1):
                for left in range(max(start - 1, 0), start + 1):
                    for word in forms.get(sound[left:stop], ()):
                        for tail in paths(sound, stop):
                            yield (word, *tail)

        for particle in ("ла", "ли"):
            candidates = set()
            for words in paths(particle + "наэм"):
                candidates.add(" ".join(words) + "?")
                for i in range(1, len(words)):
                    candidates.add(" ".join(words[:i]) + ". " + " ".join(words[i:]) + "?")
            texts = sorted(candidates)
            rows = speech([("мил нувэ эм?\n" + text,) for text in texts])
            accepted = [text for text, trace in zip(texts, rows, strict=True)
                        if all(row[0] == "ok" for row in trace)]
            self.assertIn(particle + " на эм?", candidates)
            self.assertEqual(accepted, [particle + ". на эм?"])

    def test_a_real_change_needs_its_own_question(self):
        opening = S + "мил ви вумипо эм?\n" + Q + "ли. "
        cases = [(opening + q, "group") for q in (
            "а мил вумипо эм?", "а мил ви вимуку эм?", "а мил мулом вумипо эм?", "а пи ви вумипо эм?",
            "а ли мил ви вумипо эм?", "а мил лу ви вумипо эм?", "а мил ви вумипо лам?",
        )]
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertNotEqual(rows[-1][2], "на эм?", case)


if __name__ == "__main__":
    unittest.main()
