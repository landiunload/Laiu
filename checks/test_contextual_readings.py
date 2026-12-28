"""Check the workbook's dependent turns against their intended readings.

The single-phrase UI counts a grammatical “yes” as a complete phrase. Its
meaning still depends on a particular question or request in a conversation.
The annotations below identify roles in the lessons, never parser output.
"""
import json
import re
import subprocess
import unittest

import study
from test_input_talk import ROOT, SCRIPT, sources


# Scene numbers in the 117-scene workbook. A and B label the first and
# second voices. The omitted participant is the addressee in both cases.
ASK_YOU = {
    1, 3, 4, 5, 11, 12, 13, 16, 17, 19, 21, 26, 30, 32, 35, 37, 41, 43, 44,
    45, 46, 47, 50, 51, 52, 53, 54, 55, 58, 61, 63, 64, 66, 71, 72, 75, 77,
    80, 84, 86, 87, 91, 93, 96, 99,
}
TELL_YOU = {12, 50, 58, 97}
FRAGMENTS = {
    "place": {1, 33, 40, 88},
    "source": {4},
    "goal": {23},
    "when": {8, 22},
    "actor": {6, 20, 36, 48, 82, 85},
    "subject": {34},
    "object": {15, 31, 42, 92},
    "selection": {38},
    "countObject": {39},
    "countSubject": {83},
    "owner": {74},
}
SWAP = {"и": "а", "а": "и", "сули": "сула", "сула": "сули"}


def insert_listener(clause):
    salutation, comma, rest = clause.rpartition(", ")
    words = rest.split()
    before_subject = words[0] in {"эмбо", "эмкуа", "эмэн", "лэлэ"}
    words.insert(int(before_subject), "а")
    return salutation + comma + " ".join(words)


def reply_words(question):
    # Drop a preceding statement or address. Only the question changes
    # viewpoint. The respondent's own words already belong to this voice.
    clause = question.rsplit(". ", 1)[-1].rsplit(", ", 1)[-1]
    return [SWAP.get(w, w) for w in clause.removesuffix("?").split()]


def fill(role, question, answer):
    """Apply the role named by the lesson to the spoken noun or time."""
    _, *given = reply_words(question)
    item = answer.rsplit(". ", 1)[-1].removesuffix(".").split()
    if role in {"actor", "subject"}:
        words = item + given
    elif role == "place":
        if len(given) == 1:  # Zero copula in “Where is the sun?”
            given.append("ри")
        # A bare place takes "ин". An existing relation or locative
        # adverb already supplies its own spatial meaning.
        words = given + ([] if item[0] in {"ин", "бо", "боу"} else ["ин"]) + item
    elif role in {"source", "goal"}:
        words = given + ["эн" if role == "source" else "куа"] + item
    elif role in {"object", "when"}:
        words = given + item
    elif role == "owner":
        words = given[:-1] + item
    elif role == "selection":
        # A singular member of the explicitly named plural set.
        words = given[2:] + item + [given[1].removesuffix("ам")]
    elif role == "countSubject":
        words = item + given[1:]
    elif role == "countObject":
        words = given[1:] + item + given[:1]
    else:
        raise ValueError(role)
    return " ".join(words) + "."


def agree(question, answer):
    *words, marker = reply_words(question)
    if marker not in {"эм", "лам"}:
        raise ValueError(question)
    polarity, courtesy = answer[:2], answer[2:answer.index(".")]
    if polarity == "ли":
        # Time can precede the subject. Rejecting a negative question
        # affirms the positive proposition.
        pos = 2 if words[0] in {"тумлу", "аруу"} else 1
        if words[pos] == "ли":
            words.pop(pos)
        else:
            words.insert(pos, "ли")
    return " ".join(words) + courtesy + "."


PROGRAM = SCRIPT.split("const results =")[0] + r"""
function read(text, mode, shared=true) {
  samePlace=shared;
  const parsed=talk.read(text,mode,true);
  if(!parsed || parsed.error) throw Error(text);
  return parsed.turns.map(t=>({
    from:t.speaker, to:t.listener, source:t.source,
    rows:t.rows.map(r=>({state:r.reading, kind:r.kind, gap:r.gap||null,
                         expanded:r.expanded||null, target:r.target||null}))
  }));
}
const readings=cases.map(([a,b])=>{
  const q='Mia → Lia: '+a+'\n', reply='Lia → Mia: '+b;
  return {
    story:[read(a,false)[0],read(b,false)[0]],
    public:[read('Mia: '+a,'group')[0],read('Lia: '+b,'group')[0]],
    pair:read(a+'\n'+b,true), group:read(q+reply,'group'),
    remote:read(q+reply,'group',false),
    stranger:read(q+'Rin → Mia: '+b,'group')[1],
    later:read(q+'\n'+reply,'group')[1]
  };
});
process.stdout.write(JSON.stringify(readings));
"""


def inspect_pairs(pairs):
    payload = json.dumps(dict(sources=sources(), cases=pairs), ensure_ascii=False)
    raw = subprocess.check_output(["node", "-e", PROGRAM], cwd=ROOT, timeout=100,
                                  input=payload, encoding="utf-8")
    return json.loads(raw)


class ContextualReadings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        deck = study.build(core=True)[1]["scenes"]
        pairs = [(a[0], b[0]) for a, b in deck]
        cls.scenes = dict(enumerate(zip(pairs, inspect_pairs(pairs), strict=True), 1))

    def test_isolated_and_in_conversation(self):
        self.assertEqual(len(self.scenes), 117)
        dependencies = {"listener": 0, "fragment": 0, "reply": 0, "alone": 0}
        for n, ((a, b), readings) in self.scenes.items():
            with self.subTest(scene=n, pair=(a, b)):
                for j, turn in enumerate(readings["story"]):
                    states = [r["state"] for r in turn["rows"]]
                    if n in (ASK_YOU if j == 0 else TELL_YOU):
                        dependencies["listener"] += 1
                        self.assertNotEqual(states[-1], "ok")
                    elif j and any(n in ids for ids in FRAGMENTS.values()):
                        dependencies["fragment"] += 1
                        self.assertEqual(states[-1], "context")
                    elif j and re.match(r"^л[аи](?:, мал[уэ])?\.", b):
                        dependencies["reply"] += 1
                        self.assertEqual(states[0], "context")
                    else:
                        dependencies["alone"] += 1
                        self.assertEqual(set(states), {"ok"})
                first, second = readings["group"]
                self.assertEqual((first["from"], first["to"], first["source"]), ("Mia", "Lia", 0))
                self.assertEqual((second["from"], second["to"], second["source"]), ("Lia", "Mia", 1))
                for pair, group in zip(readings["pair"], readings["group"], strict=True):
                    self.assertEqual(pair["rows"], group["rows"])
                    self.assertTrue(all(r["state"] == "ok" for r in pair["rows"]))
        self.assertEqual(dependencies, dict(listener=49, fragment=23, reply=32, alone=130))

    def test_omitted_addressee(self):
        for j, ids in enumerate([ASK_YOU, TELL_YOU]):
            for n in ids:
                pair, readings = self.scenes[n]
                with self.subTest(scene=n, turn=j):
                    clause = pair[j].rsplit(". ", 1)[-1]
                    row = readings["group"][j]["rows"][-1]
                    self.assertEqual(row["expanded"], insert_listener(clause))
                    kind = "directive" if clause.endswith(".") else "open" if n in {1, 3, 4} else "question"
                    self.assertEqual(row["kind"], kind)
                    for mode in ("public", "story"):
                        alone = readings[mode][j]["rows"][-1]
                        self.assertNotEqual(alone["state"], "ok")
                        self.assertIsNone(alone["expanded"])

    def check_detached(self, readings, index):
        for turn in [readings["stranger"], readings["later"], readings["public"][1],
                     readings["story"][1]]:
            row = turn["rows"][index]
            self.assertEqual(row["state"], "context")
            self.assertIsNone(row["target"])
            self.assertIsNone(row["expanded"])

    def test_fragment_roles(self):
        for role, ids in FRAGMENTS.items():
            for n in ids:
                (a, b), readings = self.scenes[n]
                with self.subTest(scene=n, role=role):
                    first, second = readings["group"]
                    self.assertEqual(first["rows"][-1]["gap"], role)
                    reply = second["rows"][-1]
                    self.assertEqual(reply["kind"], "reply")
                    self.assertEqual(reply["expanded"], fill(role, insert_listener(a) if n in ASK_YOU else a, b))
                    self.assertEqual(reply["target"], [1, 1])
                    self.check_detached(readings, -1)

    def test_selection_is_used_once(self):
        (question, answer), _ = self.scenes[38]
        whole = fill("selection", question, answer)
        pairs = [(question, first + " " + second)
                 for first in (answer, whole) for second in ("то.", "во.")]
        for result in inspect_pairs(pairs):
            for mode in ("group", "pair"):
                first, second = result[mode][1]["rows"]
                self.assertEqual(first["target"], [1, 1])
                self.assertEqual(second["state"], "context")
                self.assertIsNone(second["target"])
                self.assertIsNone(second["expanded"])

    def test_select_one_and_answer_another_question_in_either_order(self):
        which = "эмас эн ариам а пи?"
        pairs, targets = [], []
        for ask, answer, full in [("эмбо а ри?", "ин тив.", "и ри ин тив."), ("эмас а пи?", "ну.", "и пи ну.")]:
            for pointing in ("то", "во"):
                for qfirst in (False, True):
                    for afirst in (False, True):
                        qs = [which, ask]
                        a = [(pointing + ".", "и пи " + pointing + " ари.", 1), (answer, full, 2)]
                        pairs.append((" ".join(qs if qfirst else reversed(qs)),
                                      " ".join(x[0] for x in (a if afirst else reversed(a)))))
                        targets.append([(x[1], [1, x[2] if qfirst else 3-x[2]])
                                        for x in (a if afirst else reversed(a))])
        for pair, result, want in zip(pairs, inspect_pairs(pairs), targets, strict=True):
            for mode in ("group", "pair"):
                rows = result[mode][1]["rows"]
                self.assertEqual([(r["expanded"], r["target"]) for r in rows], want, pair)

    def test_what_yes_or_no_refers_to(self):
        count = 0
        for n, ((a, b), readings) in self.scenes.items():
            if not re.match(r"^л[аи](?:, мал[уэ])?\.", b):
                continue
            with self.subTest(scene=n, question=a, answer=b):
                count += 1
                self.check_detached(readings, 0)
                reply = readings["group"][1]["rows"][0]
                if n in {109, 115}:  # Acceptance of an imperative is not a factual assertion.
                    self.assertEqual(reply["kind"], "accept")
                    self.assertIsNone(reply["expanded"])
                else:
                    self.assertEqual(reply["kind"], "reply")
                    self.assertEqual(reply["expanded"], agree(insert_listener(a) if n in ASK_YOU else a, b))
                remote = readings["remote"][1]["rows"][0]
                if "тоу" in a.split():
                    self.assertEqual(remote["state"], "context")
                    self.assertIsNone(remote["expanded"])
                else:
                    self.assertEqual(remote, reply)
        self.assertEqual(count, 35)


if __name__ == "__main__":
    unittest.main()
