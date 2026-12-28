"""An address belongs to the turn in which it was spoken."""
import json
import unittest

import endearments
import standard
from test_experience import Q, S, group, run


class AffectionDialogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = standard.atlas().decode().removeprefix("window.LAIU = ").strip().removesuffix(";")
        words = json.loads(source)["words"]
        cls.nouns = [w for w, entry in words.items() if entry["group"] == "Существительные"]
        if not {"вим", "ну", "вэви", "пува"}.issubset(cls.nouns):
            raise AssertionError("Missing address examples in the course dictionary")

    def test_questions_never_give_their_address_to_another_speaker(self):
        cases = [group("", S + address + ", а мил и эм?", Q + "ла.")
                 for noun in self.nouns for address in ("мэли " + noun, noun + " сули")]
        errors = []
        for (text, *_), (rows, *_) in zip(cases, run(cases), strict=True):
            if rows != [["ok", text.splitlines()[0].removeprefix(S), None], ["ok", "и мил а.", None]]:
                errors.append((text, rows))
        self.assertEqual(len(errors), 0, f"{len(errors)}/{len(cases)} wrong, first {errors[:1]}")

    def test_nicknames_can_call_but_cannot_replace_an_object(self):
        cases, expected = [], []
        for noun in self.nouns:
            address = noun + ("л" if noun[-1] in "иэаоу" else "") + "ун"
            for spoken, status, full in (
                (address + "!", "ok", address + "!"),
                (address + ", мо но.", "ok", address + ", а мо но."),
                (address + ", и мил а.", "ok", address + ", и мил а."),
                ("и пи " + address + ".", "outside", "и пи " + address + "."),
            ):
                cases.append(group("", S + spoken))
                expected.append([[status, full, None]])
        errors = []
        for case, (rows, *_), want in zip(cases, run(cases), expected, strict=True):
            if rows != want:
                errors.append((case[0], rows, want))
        self.assertEqual(len(errors), 0, f"{len(errors)}/{len(cases)} wrong, first {errors[:1]}")

    def test_response_keeps_its_own_address_and_polarity(self):
        cases, expected = [], []
        for speaker, address in [(Q, "вим сули"), (Q, "мэли ир"), (Q, "вимун"),
                                 (Q, "мэли ‹Mia›"), ("Lia: ", "мэли ‹Mia›")]:
            for answer, claim in [("ла.", "и мил а."), ("ли.", "и ли мил а.")]:
                cases.append(group("", S + "а мил и эм?", speaker + address + ", " + answer))
                expected.append(["ok", address + ", " + claim, None])
        for case, (rows, *_), want in zip(cases, run(cases), expected, strict=True):
            with self.subTest(case=case[0]):
                self.assertEqual(rows[-1], want)

    def test_address_cannot_license_another_listener(self):
        cases = [group("", S + "а мил и эм?", reply)
                 for reply in ("Lia: вим сули, ла.", "Lia: мэли ‹Rin›, ла.", Q + "мэли ‹Rin›, ла.")]
        for case, (rows, *_) in zip(cases, run(cases), strict=True):
            with self.subTest(case=case[0]):
                self.assertNotEqual(rows[-1][0], "ok")
                self.assertEqual(rows[-1][1], case[0].splitlines()[-1].split(": ", 1)[1])

    def test_short_answer_before_a_final_nickname(self):
        names = ("вимун", "пувалун", "арилун", "мэмилун")
        cases = [group("", S + "эмбо а ри?", Q + "тив, " + name + ".") for name in names]
        for name,(rows,*_) in zip(names, run(cases), strict=True):
            self.assertEqual(rows[-1], ["ok", "и ри ин тив, " + name + ".", None])

    def test_every_spoken_name_in_both_positions(self):
        names = sorted(endearments.names())
        self.assertEqual(len(names), 811)
        for question, reply, full in (
            ("мил и эм?", "{}, мил.", "{}, и мил а."),
            ("ал мэмиам куа а!", "{}, на мэмиам!", "{}, ал мэмиам куа а!"),
            ("эмбо а ри?", "тив, {}.", "и ри ин тив, {}."),
        ):
            cases = [[question + "\n" + reply.format(name), "", True] for name in names]
            for name, (rows, *_) in zip(names, run(cases), strict=True):
                self.assertEqual(rows[-1], ["ok", full.format(name), None], (question, name))

    def test_address_does_not_fill_the_object_slot(self):
        cases = [group("", S + address + ", эмас а пи?", Q + "ви вэви.")
                 for address in ("мэли ир", "вим сули", "вимун")]
        for case, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertEqual(rows[-1], ["ok", "и пи ви вэви.", None], case[0])


if __name__ == "__main__":
    unittest.main()
