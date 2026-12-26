"""Compare single contractions in the browser with independently parsed Lean expansions."""
from collections import Counter
from itertools import product
import json
import subprocess
import unittest

from sense_frequency import ROOT, inventory


BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu"
MOTION = ("ки", "ру", "роки")
PHASES = ("", "тиа", "нэо")
NEGATIVES = ("", "ли")
RESULTS = ("", "ка")
TIMES = ("", "ло", "лэ", "лу")
PLACES = ("ти", "тив", "там")
MARKERS = ("", "эм", "лам", "лим")


def browser(texts):
    result = subprocess.run(
        ["node", "checks/short_browser.mjs"], cwd=ROOT, input=json.dumps(list(texts)),
        encoding="utf-8", capture_output=True, timeout=60)
    if result.returncode:
        raise AssertionError(result.stderr)
    return json.loads(result.stdout)


def cases():
    """Cover both seams of each family. Sample cross-products unrelated to a seam."""
    stock = inventory()
    persons = [w for w, d in stock.items() if d["group"] == "Местоимения"]
    clear = [w for w, d in stock.items() if d["group"] == "Ясные формы"]
    adjectives = [w for w, d in stock.items() if d["group"] == "Прилагательные"]
    roots = [w for w, d in stock.items() if d["group"] == "Существительные"]
    roots.extend(("савак", "тусар", "пэкат"))
    simple = roots + [w + "ам" for w in roots]
    rows = {}

    def add(family, kind, *parts):
        rows[" ".join(filter(None, parts))] = family, kind

    # PhaseJoin.table licenses only ки and ру among these verbs. Feed роки
    # too, so accepting an arbitrary stem after either prefix will fail.
    for who, neg, prefix, verb, tail in product(
            persons + clear, NEGATIVES, ("нон", "рун"), MOTION,
            ("", "эм", "ка эм?", "ло ка.", "лэ эм", "лу.")):
        add("phase", "question" if "эм" in tail else "statement", who, neg, prefix + verb, tail)

    for i, (verb, prep, place, time, result, neg, marker) in enumerate(
            product(("нонки", "нонру", "рунки", "рунру"), ("куа", "ин", "эн"), PLACES,
                    TIMES, RESULTS, NEGATIVES, ("", "эм"))):
        add("phase", "question" if marker else "statement", (persons + clear)[i % 19],
            neg, verb, time, result, prep, place, marker)

    for who, quality in product(persons + clear, adjectives):
        add("degree", "statement", who, quality, "мав")
    for quality, name in product(adjectives, simple):
        add("degree", "group", quality, "мав", name)
    # Offer all remaining Atlas forms at this one noun slot, including derived
    # nouns and non-nouns. The inventory is not a list of accepted answers.
    for word in stock:
        add("degree", "group", "ва", "мав", word)
    for head, landmark in product(roots, ("там", "ти", "тивам", "ил")):
        add("inside", "group", head + "ман", landmark)
    for landmark in simple:
        add("inside", "group", "ирман", landmark)

    # Cycle actors over the independent combinations. All three polar markers
    # and every possible left neighbour of a goal occur with every place.
    for i, (verb, phase, time, result, place, marker) in enumerate(
            product(MOTION, PHASES, TIMES, RESULTS, PLACES, MARKERS)):
        add("goal", "question" if marker else "statement",
            persons[i % len(persons)], NEGATIVES[(i // 7) % 2], phase, verb, time, result, place, marker)
    addressed = ("а", "аа", "ааа", "ила")
    for i, (verb, neg, phase, time, result, place) in enumerate(
            product(MOTION, NEGATIVES, PHASES, ("", "лэ", "лу"), RESULTS, (*PLACES, "сок", "или"))):
        add("goal", "request", addressed[i % len(addressed)], "мо", neg, phase, verb, time, result, place)

    # Check punctuation against the same words, including mismatched endings.
    for family, kind, phrase in (
        ("phase", "statement", "у нонки ло"), ("phase", "question", "и ли рунки лу эм"),
        ("inside", "group", "ирман там"), ("degree", "statement", "и ал мав"),
        ("degree", "group", "ва мав ну"), ("goal", "request", "ила мо ки сок"),
        ("goal", "statement", "и ки тив"), ("goal", "question", "а ки ло ка тив эм"),
        ("goal", "question", "а ки тив лам"), ("goal", "question", "у ли ру там лим"),
    ):
        for ending in ("", ".", "?", "!", "..", "??"):
            add(family, kind, phrase + ending)
    return rows


class ShortBrowser(unittest.TestCase):
    def test_examples_and_scope(self):
        examples = {
            "у нонки куа тив": ["phase", "statement", "у нэо ки куа тив"],
            "у нонки ин тив": None,  # ки + ин repeats the vowel at the new seam
            "у нонки ло.": ["phase", "statement", "у нэо ки ло"],
            "и ли рунки лу эм?": ["phase", "question", "и ли ролу ки лу эм"],
            "и ал мав": ["degree", "statement", "и ри ааму ал"],
            "ва мав ну.": ["degree", "group", "ааму ва ну"],
            "ирман там": ["inside", "group", "ирам ин там"],
            "и ки тив.": ["goal", "statement", "и ки куа тив"],
            "у нэо ки тив": ["goal", "statement", "у нэо ки куа тив"],
            "а ки ло ти эм?": ["goal", "question", "а ки ло куа ти эм"],
            "ила мо ки сок.": ["goal", "request", "ила мо ки куа сок"],
        }
        # The browser is intentionally narrower than Lean for commands,
        # arguments of joined verbs and explicit (already expanded) forms.
        for text in (
            "", "и ми ми", "и ми тэ ми эт", "и лик", "и ки лик", "и рунки", "у нонно",
            "нонки", "у нон ки", "у нонки ки", "у нонки ло лам?", "у нонпи ло ар",
            "у нонки куа", "у нонки тив", "у нэо ки куа тив", "у нонки ин и", "у нонки ли", "у мо нонки",
            "и ли ли рунки", "ирман", "ирман ил", "ирман нумур", "ирман там ин", "тамман тив",
            "и ли ал мав", "и сим мав", "и ал мав эм?", "и ваа мав", "ва мав ирман там",
            "и ки ти", "и ки ло ка ти", "и ки ин тив", "и ки тив там", "и ки ки тив",
            "и му ил там", "и ми ки тив", "а та тэ и ки тив эт", "и ки сок", "мо ки там",
            "ки тив эм?", "а мо ки ло тив", "и мо ки тив", "а мо ки тив эм?", "а мо роки или",
            "и ри ааму ал", "ирам ин там", "и ки куа тив", "и ли ролу ки лу эм?",
        ):
            examples[text] = None
        for text, got in zip(examples, browser(examples), strict=True):
            with self.subTest(text=text):
                self.assertEqual(got, examples[text])

    @unittest.skipUnless(all((BUILT / f"{m}.olean").is_file() for m in ("ShortReading", "FinalManner")),
                         "Build Lean first (lake build)")
    def test_typed_expansions(self):
        rows = cases()
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_short.lean"],
            cwd=ROOT / "Lean", input="\n".join(rows) + "\n", encoding="utf-8",
            capture_output=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        counts = Counter()
        for text, got, line in zip(rows, browser(rows), result.stdout.splitlines(), strict=True):
            with self.subTest(text=text):
                if line == "reject":
                    self.assertIsNone(got)
                    counts["reject"] += 1
                else:
                    family, full = line.split("|")
                    expected_family, kind = rows[text]
                    self.assertEqual(family, expected_family)
                    self.assertNotEqual(full, text.rstrip(".?"))
                    self.assertEqual(got, [family, kind, full])
                    counts[family] += 1
        self.assertEqual(len(rows), 4806 + 1152)
        self.assertEqual(counts, Counter(phase=488+563, degree=522, inside=89, goal=1185, reject=2522+589))


if __name__ == "__main__":
    unittest.main()
