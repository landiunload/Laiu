"""Check the learner's vocabulary and test real parsers at disappearing boundaries."""
from collections import defaultdict
import json
import re
import subprocess
import unittest

import standard
from sense_frequency import inventory


LEAN = standard.ROOT / "Lean"
LOCAL = ("лэмир", "лэрин")
PROBE = """
import Laiu.Standard
open Laiu

def utterance (ws : List String) : Bool :=
  (Syntax.parse ws).isSome || (Voice.parse ws).isSome || (Modality.parse ws).isSome ||
  (YesNoQuestions.parse ws).isSome || (Standard.copular ws).isSome ||
  (ExpressionFrames.read ws).isSome || (StoryQuestion.parse ws).isSome ||
  (Standard.wish ws).isSome

#guard (ExpressionFrames.read ["тэсу","и","ло","лэмэ","а"]).isSome
#guard (StoryQuestion.parse ["и","мит","мэра","куа","а","лэм","ну","эм"]).isSome
#guard utterance ["и","ки"]
#guard (DialogueTrial.readRoles ["лав","или"]).isSome

def readCuts (ws : List String) : List String :=
  let roles := (DialogueTrial.readRoles ws).isSome
  let full := utterance ws
  let question := utterance (["и","ки"] ++ ws)
  let story := (StoryQuestion.parse (["и","мит","мэра","куа","а"] ++ ws ++ ["эм"])).isSome
  let profile := (ExpressionFrames.read (["тэсу","и","ло"] ++ ws ++ ["а"])).isSome
  let tags := [("role",roles),("utterance",full),("after-go",question),
               ("story",story),("profile",profile)]
  (tags.filter Prod.snd).map Prod.fst

#eval Standard.forms
#eval Morphology.reservedForms
#eval Standard.localNames
#eval ((SAMPLES : List (List String)).map fun xs => [xs,readCuts xs])
"""

def heard(word):
    return re.sub(r"(.)\1+", r"\1", word)


def cuts(vocabulary, candidates, *, loss):
    """Enumerate readings from actual spellings, keeping vowel length in each candidate.

    After duration loss a boundary may reuse one sound. Every next word
    contributes at least one new sound, so there are no empty steps.
    """
    surface = heard if loss else str
    lookup = defaultdict(list)
    for word in sorted(vocabulary):
        lookup[surface(word)].append(word)
    output = {}
    for word in candidates:
        profile = surface(word)

        def walk(i):
            if i == len(profile):
                return [()]
            result = []
            for start in ([i - 1, i] if loss and i else [i]):
                for stop in range(i + 1, len(profile) + 1):
                    if start == 0 and stop == len(profile):
                        continue
                    for part in lookup.get(profile[start:stop], []):
                        for rest in walk(stop):
                            result.append((part, *rest))
            return result

        if walk(0):
            output[word] = set(walk(0))
    return output


class StandardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = [*standard.additions(), *standard.additions(precise=True)]
        cls.base = set(inventory())
        cls.pool = cls.base.union(cls.words, LOCAL)
        cls.all_cuts = cuts(cls.pool, [*cls.words, *LOCAL], loss=True)

    def test_exact_and_reduced_forms(self):
        names = [*self.words, *LOCAL]
        self.assertEqual(len(self.base), 830)
        self.assertEqual(len(self.words), 29)
        self.assertEqual(len(set(map(heard, names))), 31)
        self.assertFalse(set(map(heard, names)).intersection(map(heard, self.base)))
        self.assertEqual(cuts(self.base, names, loss=False), {"малэ": {("ма", "лэ")}})
        self.assertEqual(set(cuts(self.base, names, loss=True)),
                         {"малэ", "нэн", "лэм", "лэмэ", "рувэ", "тэвин", *LOCAL})
        self.assertEqual(cuts(self.pool, names, loss=False), {
            "малэ": {("ма", "лэ")}, "мэмиам": {("мэми", "ам")},
            "тумло": {("тум", "ло")}, "тумлэ": {("тум", "лэ")}, "тумлу": {("тум", "лу")},
            "лэмэ": {("лэм", "э")}, "лэмир": {("лэм", "ир")},
        })
        self.assertEqual(set(self.all_cuts), {
            "малэ", "мэмиам", "нэн", "лэм", "тумло", "тумлэ", "тумлу",
            "лэмэ", "рувэ", "тэвин", *LOCAL,
        })
        for word, readings in self.all_cuts.items():
            for reading in readings:
                self.assertGreater(len(reading), 1)
                self.assertEqual(heard("".join(reading)), heard(word))

    def test_lean_vocabulary_and_grammar_in_five_positions(self):
        samples = sorted(set.union(*self.all_cuts.values()))
        self.assertEqual(len(samples), 50)
        # Interpolate verified Laiu words only, never raw text from a source note.
        for words in samples:
            for word in words:
                self.assertRegex(word, r"^[аэиоупбтквсмнрл]+$")
        program = PROBE.replace("SAMPLES", json.dumps(samples, ensure_ascii=False))
        run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=LEAN, input=program,
                             capture_output=True, encoding="utf-8", timeout=180)
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout[-1200:])
        results = []
        text = run.stdout.strip()
        while text:
            result, end = json.JSONDecoder().raw_decode(text)
            results.append(result)
            text = text[end:].strip()
        forms, reserved, local, rows = results
        self.assertEqual(forms, self.words)
        self.assertEqual(set(reserved), self.base)
        self.assertEqual(tuple(local), LOCAL)
        self.assertEqual([tuple(row) for row, _ in rows], samples)
        self.assertEqual({tuple(row): labels for row, labels in rows if labels}, {
            ("лэ", "эм"): ["after-go"],
            ("лэм", "ир"): ["role", "story"],
            ("лэм", "э"): ["role"],
            ("лэм", "ээ"): ["role"],
        })


if __name__ == "__main__":
    unittest.main()
