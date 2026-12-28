"""Answering one question and extending an invitation are separate acts."""
import unittest
from itertools import product

import endearments
from test_input_reply import speech


class InvitationTurns(unittest.TestCase):
    def check_invitations(self, pause, names):
        cases = []
        expected = []
        for action, permission, name, answer, mode in product(
                ("ки", "ру", "роки", "но", "ву", "нум"), (False, True), names,
                ("ла", "ли"), (True, "group")):
            question = f"и тал {action} лан а эм?" if permission else f"ми {action} эм?"
            ask, respond = ("Mia → Lia: ", "Lia → Mia: ") if mode == "group" else ("", "")
            lead = "ла" + pause + " "
            invite = (name + ", " if name else "") + "ила мо"
            for ending in ("!", " " + action + "!"):
                cases.append(("\n".join((ask + question, respond + lead + invite + ending,
                                         ask + answer + ", пувалун.")), mode))
                part = (lead if pause == "," else "") + invite
                expanded = part + " " + action + "!" if ending == "!" else None
                short = None if ending == "!" else part + "!"
                expected.append((expanded, short, "accept" if answer == "ла" else "decline"))
        for case, rows, (full, short, kind) in zip(cases, speech(cases), expected, strict=True):
            self.assertEqual(rows[-2][:4], ["ok", full, short, "directive"], case)
            self.assertEqual(rows[-1][:4], ["ok", None, None, kind], case)
            if pause == ".":
                self.assertEqual((rows[1][0], rows[1][3]), ("ok", "reply"), case)

    def test_nickname_inside_invitation(self):
        self.check_invitations(",", ("арун", "вумиполун", "випуналун"))

    def test_invitation_after_a_separate_yes(self):
        self.check_invitations(".", ("", "вубанун"))

    def test_refusal_requires_a_new_explicit_action(self):
        explicit, omitted = [], []
        for separator in (", ", ". "):
            lead = "ми ки эм?\nли" + separator + "вумиполун, ила мо"
            explicit.append((lead + " но!\nла.", True))
            omitted.append((lead + "!\nла.", True))
        for case, rows in zip(explicit, speech(explicit), strict=True):
            self.assertEqual(rows[-2][:4], ["ok", None, None, "directive"], case)
            self.assertEqual(rows[-1][:4], ["ok", None, None, "accept"], case)
        for case, rows in zip(omitted, speech(omitted), strict=True):
            self.assertNotEqual(rows[-2][0], "ok", case)
            self.assertIsNone(rows[-2][1], case)
            self.assertEqual(rows[-1][0], "context", case)

    def test_all_nicknames_survive_expansion_and_contraction(self):
        names = sorted(endearments.names())
        cases = [(f"ми ки эм?\nла, {name}, ила мо{action}!\nли.", True)
                 for name in names for action in ("", " ки")]
        for case, rows in zip(cases, speech(cases), strict=True):
            spoken = case[0].splitlines()[1]
            full = spoken.replace("мо!", "мо ки!")
            short = spoken.replace("мо ки!", "мо!")
            self.assertEqual(rows[1][:4], ["ok", None if spoken == full else full,
                                           None if spoken == short else short, "directive"], case)
            self.assertEqual(rows[2][:4], ["ok", None, None, "decline"], case)

    def test_no_assent_when_speaker_listener_or_scene_changes(self):
        cases = []
        for reply, third in product(("ла. ила мо!", "ла, вумиполун, ила мо!"),
                                    ("Mia → Rin: ла.", "Rin → Lia: ла.", "Lia → Mia: ла.",
                                     "Mia: ла.", "\nMia → Lia: ла.")):
            cases.append((f"Mia → Lia: ми ки эм?\nLia → Mia: {reply}\n{third}", "group"))
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertEqual(rows[-1][:4], ["context", None, None, "answer"], case)

    def test_reaction_or_competing_request_needs_clarification(self):
        cases = [(f"ми ки эм?\n{reply}\nла.", True) for reply in (
            "виспу?! ила мо ки!", "ла. ила мо ки! виспу?!",
            "ла. ила мо ки! ила мо но!", "ми ки эм? ила мо ки!",
        )]
        cases.extend((f"ми ки эм?\n{reply}\n{answer}", True) for reply, answer in product(
            ("ла. ила мо!", "ла, вумиполун, ила мо!"), ("виспу?! ла.", "мупси… ли.")))
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertEqual(rows[-1][:4], ["context", None, None, "answer"], case)

    def test_do_not_guess_an_action_or_strip_please(self):
        cases = [(question + "\nла, вумиполун, ила мо!\nли.", True) for question in (
            "а ми ли ки эм?", "ми ки ло эм?", "и тал ки лан о эм?", "ми ки эм? ми ву эм?",
        )]
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertIsNone(rows[-2][1], case)
            self.assertNotEqual(rows[-2][0], "ok", case)
            self.assertEqual(rows[-1][0], "context", case)
        controls = [("ми ки эм?\nла, вумиполун, ила мо " + tail, True)
                    for tail in ("ки, малэ!", "но!", "ки лу!", "ки им а ми но!")]
        for case, rows in zip(controls, speech(controls), strict=True):
            self.assertEqual(rows[-1][:4], ["ok", None, None, "directive"], case)


if __name__ == "__main__":
    unittest.main()
