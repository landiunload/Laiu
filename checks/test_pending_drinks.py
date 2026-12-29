"""Two offers from the same person do not become one when sent separately."""
from itertools import product
import unittest

from test_experience import S, Q
from test_input_reply import speech


def scene(*lines):
    return "\n".join(lines), "group"


class PendingDrinks(unittest.TestCase):
    def test_splitting_an_offer_does_not_change_the_answer(self):
        cases = []
        for earlier, later, line in product(
                ("ми нэпу эм?", "вимун, ми ви пува эм?", "пи ну эм?"),
                ("ми мупу эм?", "арун, ми мупу эм?"),
                ("ла.", "ли.", "ла, малэ.", "ли, малу.", "ли, арилун, малу.",
                 "арун, ла, малэ.", "ла, малэ, пипулун.", "‹Mia›, ли, малу.",
                 "мали. ла, малэ.")):
            cases.extend([scene(S + earlier + " " + later, Q + line),
                          scene(S + earlier, S + later, Q + line),
                          scene(S + earlier, "Rin → Dao: мали.", S + later, Q + line)])
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertEqual(rows[-1][:3], ["context", None, None], case)
        self.assertEqual(len(cases), 162)

    def test_full_answers_keep_the_choice(self):
        cases = [scene(S + "ми нэпу эм?", S + "ми мупу эм?", Q + answer)
                 for answer in ("и ми мупу, малэ.", "и ли ми мупу, малу.",
                                "арун, и ми мупу, малэ.", "и ли ми мупу, малу, арилун.")]
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertEqual(rows[-1][:3], ["ok", None, None], case)

    def test_select_offer_by_number_or_topic(self):
        cases = []
        expected = []
        for index, item in enumerate(("нэпу", "мупу"), 1):
            for cue, reply, verb, marker in product(
                    (f"#{index} ", f"лэм {item}, "), ("арун, ", ""),
                    ("ла", "ли"), (", пипулун", "")):
                if reply and marker:
                    continue
                body = "и ми " if verb == "ла" else "и ли ми "
                tail = marker + (", малэ." if verb == "ла" else ", малу.")
                cases.append(scene(S + "ми нэпу эм?", S + "ми мупу эм?", Q + cue + reply + verb + tail))
                expected.append(reply + body + item + tail)
        for case, rows, want in zip(cases, speech(cases), expected, strict=True):
            self.assertEqual(rows[-1][:3], ["ok", want, None], case)

    def test_an_answer_new_scene_or_new_partner_ends_the_sequence(self):
        cases = []
        for between in ("", Q + "ли, малу.", "Rin → Lia: ми нэпу эм?", "Lia → Rin: мали."):
            cases.append(scene(S + "ми нэпу эм?", between, S + "ми мупу эм?", Q + "арун, ла, малэ."))
        cases.append(scene(S + "и мит «ми нэпу эм?».", S + "ми мупу эм?", Q + "арун, ла, малэ."))
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertEqual(rows[-1][:3], ["ok", "арун, и ми мупу, малэ.", None], case)


if __name__ == "__main__":
    unittest.main()
