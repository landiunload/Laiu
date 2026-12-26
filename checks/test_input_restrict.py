"""RESTR-01. Explicit closing boundary and exactly one of two focus slots."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
import subprocess
import unittest

from grammar_reference import CHAPTERS
from sense_frequency import ROOT, inventory


PERSONS = sorted(w for w, d in inventory().items() if d["group"] in {"Местоимения", "Ясные формы"})
TIMES = ("", "ло", "лэ", "лу")
ENDINGS = {"бу эт": "recipient", "эт бу": "message"}
QUOTE = "о мит тэ а му лу ил куа и"
OTHER = "у мит ло тэ о му лэ вус куа а"
OUTSIDE = (
    QUOTE, QUOTE + " эт", QUOTE + " бу", QUOTE + " бу эт бу", QUOTE + " бу бу эт",
    QUOTE + " эт эт бу", QUOTE + " эт бу эм?", QUOTE + " эм эт бу", QUOTE + " бу эт?",
    QUOTE + " бу эт. ла.", "о ли мит тэ а му лу ил куа и эт бу", "о мит тэ а ли му лу ил куа и бу эт",
    "о бу мит тэ а му лу ил куа и эт", "о мит бу тэ а му лу ил куа и эт",
    "о мит тэ а му лу ил бу куа и эт", "о мит тэ а му лу ил бу куа и эт бу",
    "о мит тэ а му лу ил куа бу и эт", "о мит тэ а му лу ил эн у куа и бу эт",
    "о та тэ а му лу ил куа и бу эт", "о мит тэ а кэ лу ил куа и эт бу",
    "о мит тэ а му лу мон куа и бу эт", "о мит тэ а му лу ил куа ир эт бу",
    "о мит тэ а му лу ил бу эт", "о мит тэ а му лу ил куа и эт бу..",
    "о мит тэ му лу ил куа а бу эт", "а му лу ил куа и бу", "мит тэ а му лу ил куа и эт бу",
)


def cases():
    rows = set(OUTSIDE)
    # A Latin square covers every ordered pair of spellings at all three
    # participant positions. Both focus placements use identical stems.
    for i, j in product(range(len(PERSONS)), repeat=2):
        x, y = PERSONS[i], PERSONS[j]
        z = PERSONS[(i + j) % len(PERSONS)]
        for ending in ENDINGS:
            rows.add(f"{x} мит тэ {y} му лу ил куа {z} {ending}")
    for speech, event, item, ending in product(TIMES, TIMES, ("ил", "вус"), ENDINGS):
        rows.add(" ".join(filter(None, ("у мит", speech, "тэ о му", event, item, "куа а", ending))) + ".")
    for stem in (QUOTE, OTHER):
        for ending in ENDINGS:
            words = (stem + " " + ending).split()
            rows.add(" ".join(words))
            for i in range(len(words)):
                rows.add(" ".join(words[:i] + words[i+1:]))
                for j in range(i+1, len(words)):
                    changed = words.copy()
                    changed[i], changed[j] = words[j], words[i]
                    rows.add(" ".join(changed))
        bare = (stem + " эт").split()
        for i in range(len(bare)+1):
            for j in range(i, len(bare)+1):
                rows.add(" ".join(bare[:i] + ["бу"] + bare[i:j] + ["бу"] + bare[j:]))
            rows.add(" ".join(bare[:i] + ["бу"] + bare[i:]))
    return sorted(rows)


def browser(texts):
    p = subprocess.run(["node", "checks/input_restrict.mjs"], cwd=ROOT, timeout=60,
                       input=json.dumps(texts), encoding="utf-8", capture_output=True)
    if p.returncode:
        raise AssertionError(p.stderr)
    return dict(zip(texts, json.loads(p.stdout), strict=True))


class InputRestrict(unittest.TestCase):
    def test_examples(self):
        forms = {s for _, chapter in CHAPTERS for topic in chapter
                 if topic.key == "experiment-only" for s, _ in topic.examples}
        self.assertEqual(forms, {QUOTE + " " + end for end in ENDINGS})
        actual = browser([*forms, *OUTSIDE, "У  мит ло тэ о му лэ вус куа  а эт бу."])
        for ending, target in ENDINGS.items():
            self.assertEqual(actual[QUOTE + " " + ending], "о||а|лу|ил|и|" + target)
        self.assertEqual(actual["У  мит ло тэ о му лэ вус куа  а эт бу."], "у|ло|о|лэ|вус|а|message")
        for text in OUTSIDE:
            self.assertIsNone(actual[text], text)

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu/RestrictionReview.olean").is_file(),
                         "Requires the Lean build")
    def test_reading_and_scope(self):
        texts = cases()
        data = "\n".join(texts) + "\n"
        p = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_restrict.lean"],
            cwd=ROOT / "Lean", input=data, encoding="utf-8", capture_output=True, timeout=120)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        actual = browser(texts)
        counts = Counter()
        for text, expected in zip(texts, p.stdout.splitlines(), strict=True):
            self.assertEqual(actual[text] or "reject", expected, text)
            counts[expected.split("|")[-1]] += 1
        self.assertEqual(counts["recipient"], counts["message"])
        self.assertGreaterEqual(counts["recipient"], len(PERSONS)**2)
        print(f"RESTR-01 {len(texts)} · {dict(counts)} · {sha256(data.encode()).hexdigest()}")


if __name__ == "__main__":
    unittest.main()
