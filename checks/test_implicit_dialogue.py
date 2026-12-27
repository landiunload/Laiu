"""Read interrupted exchanges from plain text. The answer has no turn number or topic."""
import unittest

from test_input_talk import BUILT, READERS, browser, spatial, transfers, typed

GAP = "\nRin → Lia: эмас а ми?\nLia → Rin: мэлут."
ASK, BACK = "Mia → Lia: ", "\nLia → Mia: "
SCENE = ASK + "эмбо а пи ло ви вэви?" + GAP + BACK


class ImplicitDialogue(unittest.TestCase):
    @unittest.skipUnless(all((BUILT / f"{m}.olean").exists() for m in READERS), "Build Lean first")
    def test_fill_spatial_role_after_interruption(self):
        cases = [c for c in (*spatial(), *transfers()) if len(c[1]) == 1 and " " in c[2]]
        texts = [[ASK + q + "?" + GAP + BACK + answer + ".", "group"] for _, (q,), answer, _ in cases]
        for case, forms, row in zip(cases, typed(cases), browser(texts), strict=True):
            self.assertEqual(bool(forms), case[-1], case)
            if forms:
                self.assertEqual(row[:2], ["ok", forms[0]], case)
            else:
                self.assertNotEqual(row[0], "ok", case)
                self.assertIsNone(row[1], case)

    @unittest.skipUnless(all((BUILT / f"{m}.olean").exists() for m in READERS), "Build Lean first")
    def test_full_and_fragment_close_the_same_question(self):
        cases = [c for c in (*spatial(), *transfers()) if len(c[1]) == 1 and " " in c[2] and c[-1]]
        self.assertEqual(len(cases), 280)
        texts = []
        for (_, (q,), fragment, _), (full,) in zip(cases, typed(cases), strict=True):
            for gap in ("", GAP):
                for answer in (full, fragment + "."):
                    texts.append(ASK + q + "?" + gap + BACK + answer + GAP + BACK + fragment + ".")
        for text, got in zip(texts, browser([[t, "group"] for t in texts]), strict=True):
            self.assertEqual(got[:2], ["context", None], text)

    def test_time_is_distinct_from_frequency(self):
        cases = []
        for actor, reply in (("а", "и"), ("и", "а"), ("о", "о")):
            for time, point in (("ло", "лоло"), ("лэ", "лэлэ"), ("лу", "лулу")):
                when = ASK + f"эмлу {actor} ки {time}?"
                times = ASK + f"эмкивэ {actor} ки {time}?"
                for q, other, short, full in (
                    (when, times, point + ".", f"{reply} ки {time} {point}."),
                    (when, times, "нуу.", f"{reply} ки {time} нуу."),
                    (times, when, "китивэ.", f"{reply} китивэ ки {time}."),
                ):
                    text = q + "\n" + other + GAP + BACK
                    cases.extend([(text + short, ["ok", full, None, None]),
                                  (text + full, ["ok", None, short, full]),
                                  (text + full + GAP + BACK + short, ["context", None, None, None]),
                                  (q + "\n" + q + GAP + BACK + short, ["context", None, None, None])])
                for wrong in {"лоло", "лэлэ", "лулу"} - {point}:
                    cases.append((when + GAP + BACK + wrong + ".", ["context", None, None, None]))
            for day in ("тумло", "тумлэ", "тумлу"):
                start = ASK + f"эмлу {actor} ки?" + GAP + BACK
                full = f"{day} {reply} ки."
                cases.extend([(start + day + ".", ["ok", full, None, None]),
                              (start + full, ["ok", None, day + ".", full])])
        for (text, want), got in zip(cases, browser([[t, "group", True] for t, _ in cases]), strict=True):
            self.assertEqual(got, want, text)

    def test_address_before_delayed_answer(self):
        q = ASK + "эмбо а ри?"
        closed = GAP + BACK + "ин там."
        starts = [
            (q + GAP + BACK + "мали. ин тив.", "и ри ин тив."),
            (q + GAP + "\nLia: мэли ‹Mia›, ин тив.", "мэли ‹Mia›, и ри ин тив."),
            (q + GAP + "\nLia: ‹Mia [mia]›, ин тив.", "‹Mia [mia]›, и ри ин тив."),
            ("Mia: мэли ‹Lia›, эмбо а ри?" + GAP + BACK + "ин тив.", "и ри ин тив."),
            (ASK + "мали. эмбо а ри?" + GAP + BACK + "ин тив.", "и ри ин тив."),
        ]
        for (text, full), row in zip(starts, browser([[t, "group"] for t, _ in starts]), strict=True):
            self.assertEqual(row[:2], ["ok", full], text)
        bad = [text + closed for text, _ in starts]
        bad.extend([q + GAP + "\nLia: ‹Rin›, ин тив.", q + GAP + "\nLia → Rin: ‹Mia›, ин тив.",
                    q + GAP + BACK + "ин тив. и ки." + closed])
        for text, row in zip(bad, browser([[t, "group"] for t in bad]), strict=True):
            self.assertEqual(row[:2], ["context", None], text)

    def test_unique_role_and_closed_questions(self):
        q = ASK + "эмбо а ри?"
        goal = ASK + "эмкуа а ки лу?"
        far = q + GAP + BACK
        rows = [
            (SCENE + "ин тив.", "и пи ло ви вэви ин тив."),
            (SCENE + "нулун, ин там.", "нулун, и пи ло ви вэви ин там."),
            (q + "\n" + goal + GAP + BACK + "ин тив.", "и ри ин тив."),
            (q + "\n" + goal + GAP + BACK + "куа тив.", "и ки лу куа тив."),
            (q + "\n" + goal + BACK + "ин тив.", "и ри ин тив."),
            (q + "\n" + goal + GAP + BACK + "ин тив." + BACK + "куа там.", "и ки лу куа там."),
            (q + "\n" + SCENE + "#1 ин там." + BACK + "ин тив.", "и пи ло ви вэви ин тив."),
            (q + "\n" + SCENE + "ин тив.", None),
            (q + "\n" + ASK + "эмбо а ки лу?" + BACK + "ин тив.", None),
            (q + "\n" + ASK + "эмбо а ки лу?" + BACK + "тив.", None),
            (q + "\n" + ASK + "эмбо а ки лу?" + BACK + "#2 ин тив.", "и ки лу ин тив."),
            (q + "\n" + ASK + "эмбо а ри вус вус?" + GAP + BACK + "ин там.", None),
            (far + "ин тив." + GAP + BACK + "ин там.", None),
            (q + BACK + "тив." + GAP + BACK + "ин там.", None),
            (q + BACK + "и ри ин тив." + GAP + BACK + "ин там.", None),
            (SCENE + "и пи ло ви вэви ин тив." + GAP + BACK + "ин там.", None),
            (q + "\n" + GAP + BACK + "ин тив.", None),
            (q + GAP + "\nRin → Mia: ин тив.", None),
            (q + GAP + "\nLia: ин тив.", None),
            (q + GAP + "\nMia → Lia: ин тив.", None),
            (ASK + "и мит тэ «эмбо а ри?» эт." + GAP + BACK + "ин тив.", None),
            (ASK + "эмбо ии ри?" + GAP + BACK + "ин тив.", None),
            *[(SCENE + word, None) for word in ("ла.", "тив.", "куа там.", "эн там.", "#2 ин тив.", "лэм ил, ин тив.")],
        ]
        for (text, want), got in zip(rows, browser([[t, "group"] for t, _ in rows]), strict=True):
            self.assertEqual(got[:2], ["ok" if want else "context", want], text)

    def test_consumption_is_independent_of_written_style(self):
        cases = []
        for intro in ("", "мали. "):
            for line in ("тив.", "ин тив.", "и ри ин тив.", "и ри ин тив!", "и ри ин тив"):
                cases.append(ASK + "эмбо а ри?" + BACK + intro + line + GAP + BACK + "ин там.")
        for line in ("и ки лу тив.", "#1 и ки лу тив.", "и ки лу куа тив."):
            cases.append(ASK + "эмкуа а ки лу?" + BACK + line + GAP + BACK + "куа там.")
        for tag in ("", "#1 ", "лэм ил, "):
            cases.append(ASK + "эмкуа а му лу ил? эмбо а ри?" + BACK + tag + "куа у.\n" + SCENE + "ин там.")
        for text, got in zip(cases, browser([[t, "group"] for t in cases]), strict=True):
            self.assertEqual(got[:2], ["context", None], text)

    def test_whole_conversation_replay(self):
        lines = [
            ("и пи ло ви вэви ин тив.", "ин тив."),
            ("нулун, и пи ло ви вэви ин тив.", "нулун, ин тив."),
            ("и пи ло ви вэви ба сэпату.", "ба сэпату."),
            ("и пи лу ви вэви ин тив.", None),
            ("и ли пи ло ви вэви ин тив.", None),
            ("о пи ло ви вэви ин тив.", None),
        ]
        for (full, short), got in zip(lines, browser([[SCENE + s, "group", True] for s, _ in lines]), strict=True):
            self.assertEqual(got, ["ok", None, short, full if short else None], full)


if __name__ == "__main__":
    unittest.main()
