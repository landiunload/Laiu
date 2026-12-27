"""Shared past episodes are scoped to a pair. Exercise the actual text parser."""
import json
import subprocess
import unittest
from itertools import product

from test_input_talk import ROOT, SCRIPT, sources

PROGRAM = SCRIPT.split('const talk =')[0] + """
const results=cases.map(([text,notes,mode])=>{
  const ctx=window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact,experiences:()=>notes});
  const result=ctx.read(text,mode,true);
  const trace=t=>t.turns.map(b=>b.rows.map(r=>
    [r.reading,r.expanded||r.text,r.memory||null,b.source,b.speaker,b.listener]));
  if(result.error) return result.error;
  const back=ctx.read(result.shorter,mode,true,false);
  if(JSON.stringify(trace(result))!==JSON.stringify(trace(back))) throw Error(text+' => '+result.shorter);
  return [trace(result).map(x=>x[0].slice(0,3)),result.shorter,result.beats,result.saved,result.contextCost];
});
process.stdout.write(JSON.stringify(results));
"""

S = "Mia → Lia: "
Q = "Lia → Mia: "
GAP = ["Rin → Lia: эмас а ми?", "Lia → Rin: мэлут."]
TEA = "ила нум ло нэпу ин тив."
RIVER = "ила нум ло нэпу ин мэпон."
GIFT = "и му ло ил куа а."
AGAIN = "лу ролу эм?"
FULL = "ила ролу нум лу нэпу ин тив эм?"


def group(notes, *lines):
    return ["\n".join(lines), notes, "group"]


def run(cases):
    data = json.dumps(dict(sources=sources(), cases=cases), ensure_ascii=False)
    output = subprocess.run(["node", "-e", PROGRAM], cwd=ROOT, input=data, timeout=100,
                            stdout=subprocess.PIPE, encoding="utf-8", check=True)
    return json.loads(output.stdout)


class SharedPast(unittest.TestCase):
    def test_perspective_tense_and_denial(self):
        cases, expected = [], []
        events = [(TEA, "ила", "нум", "нэпу ин тив", "нэпу ин тив"),
                  ("ила пи ло ну ин тив.", "ила", "пи", "ну ин тив", "ну ин тив"),
                  ("ила ву ло мулом пува.", "ила", "ву", "мулом пува", "мулом пува"),
                  ("ила ки ло куа тив.", "ила", "ки", "куа тив", "куа тив"),
                  (GIFT, "и", "му", "ил куа а", "ил куа и"),
                  ("а кэ ло ил эн и.", "а", "кэ", "ил эн и", "ил эн а")]
        for (event, who, verb, direct, rev), asker, tense, denial, gap in product(
                events, [S, Q], ["ло", "лэ", "лу"], ["", "ли "], [[], GAP]):
            cases.append(group(S + event, *gap, asker + tense + " " + denial + "ролу эм?"))
            actor = {"и": "а", "а": "и", "ила": "ила"}[who] if asker == Q else who
            body = rev if asker == Q else direct
            expected.append(["ok", f"{actor} {denial}ролу {verb} {tense} {body} эм?", "m1"])
        for case, (rows, *_), want in zip(cases, run(cases), expected, strict=True):
            self.assertEqual(rows[-1], want, case)
        self.assertEqual(len(cases), 144)

        # Reverse the complete exchange as well. A "no" to a negative
        # question cancels its denial and never reverses the giver.
        dialogues, answers = [], []
        swap = {"и": "а", "а": "и", "ила": "ила"}
        for (event, who, verb, direct, rev), asker, tense, denial, gap, reply in product(
                events, [S, Q], ["ло", "лэ", "лу"], ["", "ли "], [[], GAP], ["ла.", "ли."]):
            asker_is_s = asker == S
            respondent = Q if asker_is_s else S
            subject, other = (who, swap[who]) if asker_is_s else (swap[who], who)
            args, rargs = (direct, rev) if asker_is_s else (rev, direct)
            question = f"{subject} {denial}ролу {verb} {tense} {args} эм?"
            polarity = "ли " if bool(denial) != (reply == "ли.") else ""
            answer = f"{other} {polarity}ролу {verb} {tense} {rargs}."
            dialogues.append(group(S + event, *gap, asker + question, respondent + reply))
            answers.append([["ok", question, "m1"], ["ok", answer, None]])
        results = run(dialogues)
        for case, (rows, _, _, saved, _), want in zip(dialogues, results, answers, strict=True):
            self.assertEqual(rows[-2:], want, case)
            self.assertGreater(saved, 0)
        self.assertEqual(len(results), 288)
        self.assertEqual([sum(row[i] for row in results) for i in [2, 3, 4]], [4224, 1776, 2064])

    def test_choice_and_exact_shortening(self):
        two = S + TEA + "\n" + Q + RIVER
        cases = [
            group(S + TEA, Q + FULL, S + "ла."),
            group(two, Q + FULL, S + "ла."),
            group(two, Q + "лэм мэпон, лу ролу эм?", S + "ли."),
            group(S + GIFT, Q + AGAIN, S + "ли."),
            [AGAIN + "\nла.", TEA, True],
        ]
        simple, narrowed, other, gift, duo = run(cases)
        self.assertEqual(simple[1], Q + AGAIN + "\n" + S + "ла.")
        self.assertEqual(simple[0][1][1], "ила ролу нум лу нэпу ин тив.")
        self.assertEqual(narrowed[1], Q + "лэм тив, " + AGAIN + "\n" + S + "ла.")
        self.assertEqual(narrowed[0], simple[0])
        self.assertEqual(other[0][0], ["ok", "ила ролу нум лу нэпу ин мэпон эм?", "m2"])
        self.assertEqual(other[0][1][1], "ила ли ролу нум лу нэпу ин мэпон.")
        self.assertEqual(gift[0][0][1], "а ролу му лу ил куа и эм?")
        self.assertEqual(gift[0][1][1], "и ли ролу му лу ил куа а.")
        self.assertEqual(duo[0], simple[0])
        self.assertGreater(simple[4], simple[3])

    def test_confirmed_in_conversation(self):
        question = S + TEA[:-1] + " эм?"
        cases = [group("", question, Q + "ла.", *GAP, Q + AGAIN, S + "ла."),
                 group("", question, Q + "ла.", *GAP, S + FULL),
                 group("", S + GIFT[:-1] + " эм?", Q + "ла.", *GAP, Q + AGAIN)]
        a, b, c = run(cases)
        self.assertEqual(a[0][-2], ["ok", FULL, "t2"])
        self.assertEqual(a[0][-1][1], "ила ролу нум лу нэпу ин тив.")
        self.assertEqual(b[1].splitlines()[-1], S + AGAIN)
        self.assertEqual(c[0][-1], ["ok", "а ролу му лу ил куа и эм?", "t2"])

    def test_never_invent_an_experience(self):
        question = S + TEA[:-1] + " эм?"
        invalid = ["ила ли нум ло нэпу.", "ила нум лу нэпу.", "ила нум нэпу.",
                   "и мит тэ «ила нум ло нэпу.» эт.", "ила пи ло то.", "ила нум ло нэпу тоу.",
                   "о нум ло нэпу.", "ила нум ло нэпу эм?", "ила нум ло нэпу. и ки.",
                   "ила нум ло нэпу ин.", "ии нум ло нэпу."]
        two = S + TEA + "\n" + S + RIVER
        cases = [group(S + past, Q + AGAIN) for past in invalid]
        cases += [group("", Q + AGAIN), group(S + TEA, "Lia → Rin: " + AGAIN),
                  group(S + TEA, S + "мали.", "", Q + AGAIN),
                  group(S + TEA, "Lia: " + AGAIN),
                  group(S + TEA, Q + "лэм пува, " + AGAIN),
                  group(S + TEA + "\n" + S + TEA, Q + AGAIN),
                  group(two, Q + AGAIN), group(two, Q + "лэм нэпу, " + AGAIN),
                  group("", question, Q + "ли.", *GAP, Q + AGAIN),
                  group("", question, *GAP, Q + AGAIN),
                  group("", question, Q + "ла.", *GAP, "Rin → Lia: " + AGAIN),
                  group("", question, Q + "ла.", "", Q + AGAIN),
                  group(S + TEA, question, Q + "ли.", *GAP, Q + AGAIN)]
        for c, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", c)
            self.assertIsNone(rows[-1][2], c)

    def test_no_assumption_or_private_pointing(self):
        forms = ["ила нум ло нэпу " + adv + "." for adv in ("нэлу", "тубэ", "тэку", "лувэ", "тумлу")]
        forms += ["ила пи ло том.", "ила ки ло куа вом тив.", "ила пи ло вом тив."]
        cases = [group(S + f, Q + AGAIN) for f in forms]
        cases += [group("", S + f[:-1] + " эм?", Q + "ла.", Q + AGAIN) for f in forms]
        for c, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", c)

    def test_confirmation_must_not_survive_an_objection(self):
        question = S + TEA[:-1] + " эм?"
        cases = [group(S + TEA, question, Q + denial, *GAP, S + AGAIN)
                 for denial in ("#1 ли.", "лэм тив, ли.", "ли, малэ.", "ли. и ки.", "ила ли нум ло нэпу ин тив.")]
        cases += [group(S + TEA, Q + RIVER, S + AGAIN),
                  group(S + TEA, Q + RIVER[:-1] + " эм?", S + AGAIN),
                  group(S + TEA, Q + "ила ли нум ло нэпу ин тив.", S + AGAIN),
                  group("", question, Q + "ла.", S + RIVER, Q + AGAIN)]
        for c, (rows, *_) in zip(cases, run(cases), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", c)
            self.assertIsNone(rows[-1][2], c)

    def test_unrelated_pair_and_explicit_repair(self):
        cases = [group(S + TEA + "\nRin → Lia: ила пи лу ну.", Q + AGAIN),
                 group(S + TEA, Q + RIVER, S + "лэм тив, " + AGAIN),
                 group("", S + TEA[:-1] + " эм?", *GAP, Q + "#1 ла.", S + AGAIN)]
        for c, (rows, *_), key in zip(cases, run(cases), ["m1", "m1", "t4"], strict=True):
            self.assertEqual(rows[-1], ["ok", FULL, key], c)

    def test_withdrawal_and_other_dates(self):
        question = S + TEA[:-1] + " эм?"
        cases = [group("", question, Q + "ла.", Q + objection, S + AGAIN)
                 for objection in ("#1 ли.", "лэм тив, ли.", "#1 ли, малэ.")]
        for other in ("тумло ила ки куа тив эм?", "ила ки куа тив лоло эм?",
                      "и мит тэ «и пи ил.» эт. ила ки ло куа тив эм?"):
            cases.append(group(S + TEA, S + other, Q + "ла.", S + "лэм тив, " + AGAIN))
        for c, (rows, *_rest) in zip(cases, run(cases), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", c)
            self.assertIsNone(rows[-1][2], c)

    def test_boundaries_and_same_words_for_different_people(self):
        entries = [S + TEA] + [f"Mia → R{chr(97+i)}: " + RIVER for i in range(15)]
        data = "\n".join(entries)
        cases = [group(data + "\n", Q + AGAIN), group(data + "\n" + Q + RIVER, Q + AGAIN),
                 group(S + TEA + " " * 2048, Q + AGAIN), group(S + TEA + "\n" + Q + "и пи.", Q + AGAIN),
                 group(S + TEA + "\nRin → Lia: " + RIVER, Q + AGAIN, "Rin → Lia: " + AGAIN)]
        full, extra, long, broken, pairs = run(cases)
        self.assertEqual(full[0][0], ["ok", FULL, "m1"])
        for x in (extra, long, broken):
            self.assertNotEqual(x[0][0][0], "ok")
        self.assertEqual(pairs[0], [["ok", FULL, "m1"], ["ok", FULL.replace("тив", "мэпон"), "m2"]])

    def test_existing_repeat_question_and_new_action_compete(self):
        normal = S + "и кэ ло ил эн а."
        now = S + "и пи тив."
        cases = [group(S + TEA, normal, Q + "лэм ил, " + AGAIN),
                 group(S + TEA, now, Q + AGAIN),
                 group(S + TEA, now, Q + "лэм тив, " + AGAIN),
                 group(S + TEA, now, Q + FULL),
                 group(S + TEA, S + "и пи ил.", Q + "лэм тив, " + AGAIN)]
        other, unclear, tied, shortened, clear = run(cases)
        self.assertEqual(other[0][-1], ["ok", "а ролу кэ лу ил эн и эм?", None])
        for c in (unclear, tied):
            self.assertNotEqual(c[0][-1][0], "ok")
        self.assertEqual(shortened[1].splitlines()[-1], Q + "лэм нэпу, " + AGAIN)
        self.assertEqual(clear[0][-1], ["ok", FULL, "m1"])

    def test_distance_does_not_change_the_pair_or_the_source(self):
        full = "а ролу му лу ил куа и эм?"
        cases = []
        for n in (0, 1, 2, 8, 16, 29, 61):
            gap = (GAP * 31)[:n]
            cases.extend([group("", S + GIFT[:-1] + " эм?", Q + "ла.", *gap, Q + full),
                          group(S + GIFT, *gap, Q + full),
                          group("", *gap, Q + AGAIN)])
        for i, (rows, short, _, saved, cost) in enumerate(run(cases)):
            if i % 3 == 2:
                self.assertEqual(rows[-1], ["context", AGAIN, None])
                self.assertEqual(saved, 0)
                continue
            self.assertEqual(rows[-1], ["ok", full, "t2" if i % 3 == 0 else "m1"])
            self.assertEqual(short.splitlines()[-1], Q + AGAIN)
            self.assertGreater(saved, 0)
            self.assertEqual(cost, 0 if i % 3 == 0 else 7)

    def test_keep_one_warm_address_and_its_pause(self):
        cases, expected = [], []
        for second, (prefix, suffix), negative in product(
                [False, True], [("мали, ", ""), ("вимун, ", ""), ("нулун, ", ""),
                               ("", ", вимун"), ("", ", малэ"), ("", ", малу")], [False, True]):
            verb = "ли ролу" if negative else "ролу"
            full = prefix + FULL[:-1].replace("ролу", verb) + suffix + "?"
            short = prefix + ("лэм тив, " if second else "") + AGAIN[:-1].replace("ролу", verb) + suffix + "?"
            back = FULL.removesuffix(" эм?").replace("ролу", verb) + "."
            notes = S + TEA + ("\n" + S + RIVER if second else "")
            cases.append(group(notes, Q + full, S + "ла."))
            expected.append((full, short, back, 5 if second else 7))
        for c, (rows, actual, _, saved, _), (full, short, back, n) in zip(cases, run(cases), expected, strict=True):
            self.assertEqual(actual, Q + short + "\n" + S + "ла.", c)
            self.assertEqual(rows[0], ["ok", full, "m1"], c)
            self.assertEqual(rows[1], ["ok", back, None], c)
            self.assertEqual(saved, n, c)

    def test_no_double_or_broken_address(self):
        forms = ["вимун, лу ролу эм, нулун?", "мали, лэм тив, вимун, лу ролу эм?",
                 "вимун лу ролу эм?", "вимун, лу ролу эм малэ?", "лэм тив, вимун, лу ролу эм?",
                 "мали, нулун, лу ролу эм?", "мали, лэм тив, лу ролу эм, нулун?"]
        for form, (rows, *_) in zip(forms, run([group(S + TEA, Q + x) for x in forms]), strict=True):
            self.assertIsNone(rows[0][2], form)

    def test_full_question_cannot_drift(self):
        texts = ["ила ролу нум лу ил ин тив эм?", "ила ролу нум лу нэпу эм?",
                 "ила ролу нум лу нэпу ин мэпон эм?", "и ролу нум лу нэпу ин тив эм?",
                 "ила нум лу нэпу ин тив эм?"]
        for text, (rows, short, _, _, _) in zip(texts, run([group(S + TEA, Q + v) for v in texts]), strict=True):
            self.assertIsNone(rows[0][2], text)
            self.assertNotIn(AGAIN, short)


if __name__ == "__main__":
    unittest.main()
