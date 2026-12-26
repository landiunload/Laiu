"""Cross-check personal subjects with quantified objects in Lean and the offline browser."""
from hashlib import sha256
from itertools import combinations, product
import subprocess
import unittest

from preference_grammar import ROOT, inspect
from sense_frequency import inventory

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu"
PERSONS = {w: item.get("alias", w) for w, item in sorted(inventory().items())
           if item.get("theme") == "Местоимения" and item["group"] in {"Местоимения", "Ясные формы"}}
NEGATION = ("", "ли")
ENDINGS = (("", ""), *product(("эм", "лам", "лим"), ("", "ла", "ли")))
FACTORS = (
    NEGATION, ("пи", "би", "бис", "ко", "мил", "та"), ("", "ло", "лэ", "лу"),
    ("", "ас"), NEGATION, ("ам", "иам", "нэ"), ("ир", "ти", "тив", "мон", "пиур"), ENDINGS,
)
FIELDS = ("who", "negative", "verb", "time", "mark", "object", "quantity", "objectNegative", "question")


def combinations_for_one_person():
    # Distinct slopes over the eleven-element field give every ordered pair
    # of residues. Projecting each column onto its own domain preserves coverage.
    for x, y in product(range(11), repeat=2):
        yield tuple(values[((x + j * y) % 11) % len(values)] for j, values in enumerate(FACTORS))


def cases():
    rows = {}
    for who in PERSONS:
        for neg, verb, time, mark, scope, quantity, item, (question, answer) in combinations_for_one_person():
            text = " ".join(filter(None, (who, neg, verb, time, mark, scope, quantity, item, question)))
            text += ("? " + answer + ".") if answer else ("?" if question else ".")
            rows[text] = (PERSONS[who], neg, verb, time, mark, item, quantity, scope, question, answer)
        for tail in (
            "пи ли ам", "пи ас ам", "пи ли мэви ир", "пи ам ирам", "пи ам пиурам",
            "пи ам а", "пи ли ам ки", "пи ли ам нэ ир", "пи ам ир тив", "пи ир ли ам ир",
            "ки ли ам ир", "но ас ам ир", "пи ли ли ам ир", "ли ли пи ам ир",
            "пи ли ас ам ир", "пи ас ас ам ир", "пи ам ир ло", "пи лэ лу ам ир",
            "тиа пи ам ир", "пи ло ка ли ам ир", "ролу пи ам ир", "пи пи ам ир",
            "пи ам ир ин тив", "пи ам ир нуу", "пи ли ам ир куа там", "ми пи ам ир",
            "та тэ а пи ам ир эт", "пи ли ам ир?", "пи ам ир ла.", "пи ам ир эм? ла ли.",
            "пи ам ир лам лим?", "пи ам ир эм? малу.", "пи ам ир эм? ли, ла.",
        ):
            rows[f"{who} {tail}"] = None
    # Actual spelling in the reference and in the listening exercises.
    rows.update({
        "и пи ли ам ир": ("и", "", "пи", "", "", "ир", "ам", "ли", "", ""),
        "и ли пи ас иам ти.": ("и", "ли", "пи", "", "ас", "ти", "иам", "", "", ""),
        "а пи ас иам ти эм? ли.": ("а", "", "пи", "", "ас", "ти", "иам", "", "эм", "ли"),
        "пи ли ам ир": None,
        "пи ам ир эм?": None,
        "ир пи ам ир": None,
    })
    return rows


def fingerprint(rows):
    return sha256(("\n".join(sorted(rows)) + "\n").encode()).hexdigest()


def lean_readings(texts):
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_quantifiers.lean"],
        cwd=ROOT / "Lean", input="\n".join(texts) + "\n", encoding="utf-8",
        capture_output=True, check=True, timeout=120)
    return [None if s == "reject" else tuple(s.split("|")) for s in result.stdout.splitlines()]


def meanings(row):
    """Observe the truth values in all groups of up to two, including empty."""
    if row is None:
        return None
    worlds = [(size, hits) for size in range(3) for hits in range(size + 1)]
    profiles = {
        tuple(hits == size for size, hits in worlds): "all",
        tuple(hits < size for size, hits in worlds): "notAll",
        tuple(hits > 0 for size, hits in worlds): "some",
        tuple(hits == 0 for size, hits in worlds): "none",
    }
    truth = []
    for size, hits in worlds:
        group = [i < hits for i in range(size)]
        claim = {"ам": all(group), "иам": any(group), "нэ": not any(group)}[row[6]]
        if row[7]:
            claim = not claim
        truth.append(not claim if row[1] else claim)
    scope = profiles[tuple(truth)]
    if row[9] == "ли":
        truth = [not claim for claim in truth]
    return (*row, scope, profiles[tuple(truth)] if row[9] else "")


def browser_readings(texts):
    for result in inspect(texts):
        if result["status"] in ("outside", "check"):
            yield None
            continue
        signature = result["signature"]
        main = signature["main"]
        if (result["status"] != "ok" or signature["child"] or main["role"]
                or signature["kind"] != ("question" if main["question"] else "statement")):
            raise AssertionError(f"Unexpected quantified reading {result}")
        values = [main[field] or "" for field in FIELDS]
        values[0] = PERSONS[values[0]]
        yield (*values, signature["answer"] or "", main["coverage"], main["replyCoverage"] or "")


class QuantifiedReadings(unittest.TestCase):
    def test_domain_and_pairs(self):
        self.assertEqual((len(PERSONS), len(set(PERSONS.values()))), (19, 13))
        sample = list(combinations_for_one_person())
        self.assertEqual(len(set(sample)), 121)
        for i, j in combinations(range(len(FACTORS)), 2):
            self.assertEqual({(v[i], v[j]) for v in sample}, set(product(FACTORS[i], FACTORS[j])))
        rows = cases()
        self.assertEqual(fingerprint(rows), "36d9115b33625a5da82cb9f669fc7ee8728ffd6d3b21db3542a6126373140c3c")
        self.assertEqual((len(rows), sum(v is not None for v in rows.values())), (2932, 2302))

    def test_browser_roles_and_refusals(self):
        rows = cases()
        for text, reading in zip(rows, browser_readings(list(rows)), strict=True):
            self.assertEqual(reading, meanings(rows[text]), text)

    @unittest.skipUnless((BUILT / "YesNoQuestions.olean").is_file(), "Build Lean first (lake build)")
    def test_entire_atlas_in_object_slot(self):
        # Try every word, including plurals, particle homographs and obscene nouns.
        words = sorted(inventory())
        self.assertEqual(len(words), 830)
        accepted = None
        for marker, op in product(("", "ас ли "), ("ам", "иам", "нэ")):
            texts = [f"и пи {marker}{op} {w}." for w in words]
            typed = lean_readings(texts)
            actual = list(browser_readings(texts))
            found = {w for w, row in zip(words, typed, strict=True) if row is not None}
            self.assertEqual(len(found), 234)
            if accepted is None:
                accepted = found
            self.assertEqual(found, accepted)
            for phrase, want, seen in zip(texts, typed, actual, strict=True):
                self.assertEqual(want, seen, phrase)

    @unittest.skipUnless(all((BUILT / name).is_file() for name in ("PolarityAnswers.olean", "YesNoQuestions.olean")),
                         "Build Lean first (lake build)")
    def test_browser_matches_quantifiers_and_agreements(self):
        rows = cases()
        texts = list(rows)
        lean = lean_readings(texts)
        for text, actual, browser in zip(texts, lean, browser_readings(texts), strict=True):
            self.assertEqual(actual, meanings(rows[text]), text)
            self.assertEqual(browser, actual, text)


if __name__ == "__main__":
    unittest.main()
