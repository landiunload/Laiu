"""Independent prefix search and actual fragment counterexamples."""
from itertools import product
import re
import unittest

from preference_grammar import (alternatives, assess, dialogue_rows, inspect,
                                paths, presentation_rows)
from preference_profiles import MARKS, TOKEN, profile
from sense_frequency import inventory


def oracle(text, lexicon):
    # Independent recursive search by words, without suffix DP or pruning.
    if not text:
        yield ()
    else:
        for word in lexicon:
            if text.startswith(word):
                for rest in oracle(text[len(word):], lexicon):
                    yield (word, *rest)


def signature(text):
    return tuple(re.findall(r"[аэиоупбтквсмнрл]+|[,!?·.;:—-]", text))


def brute_phrase(phrase, lexicon):
    # Independently split on punctuation, with no shared rendering logic.
    parts = re.split(r"([,!?·.;:—-])", phrase)
    return {tuple(w for part in seq for w in part)
            for seq in product(*[((part,),) if part in MARKS else
                                  tuple(oracle("".join(part.split()), lexicon))
                                  for part in parts])}


class PreferenceGrammar(unittest.TestCase):
    def test_exact_oracle_all_covered_atlas_inputs(self):
        lexicon = set(inventory())
        count = 0
        alternatives_count = 0
        for _, _, _, phrase in (*presentation_rows(), *dialogue_rows()):
            profile(phrase)
            if any(w not in lexicon and w not in MARKS for w in TOKEN.findall(phrase)):
                continue
            actual = alternatives(phrase, lexicon)
            expected = brute_phrase(phrase, lexicon)
            self.assertEqual(len(actual), len(expected), phrase)
            self.assertEqual(set(map(signature, actual)), expected, phrase)
            count += 1
            alternatives_count += len(actual)
        self.assertEqual((count, alternatives_count), (308, 1748))

    def test_limit_no_silent_cutoff(self):
        lexicon = {"а", "аа"}
        self.assertEqual(set(paths("ааа", lexicon, 3)),
                         {("а","а","а"), ("аа","а"), ("а","аа")})
        with self.assertRaises(ValueError):
            paths("ааа", lexicon, 2)
        with self.assertRaises(ValueError):
            alternatives("а а, а а", lexicon, 3)
        self.assertEqual(len(alternatives("а а, а а", lexicon, 4)), 4)

    def test_real_parser_distinct_structures(self):
        phrases = ["ла, и бис а.", "ла, и би са.",
                   "ли, и нэм ил.", "ли, инэ мил."]
        data = inspect(phrases)
        self.assertEqual([x["status"] for x in data], ["ok"] * 4)
        one, two, three, four = [x["signature"] for x in data]
        self.assertEqual((one["main"]["verb"], one["main"]["object"]), ("бис","а"))
        self.assertEqual((two["main"]["verb"], two["main"]["object"]), ("би","са"))
        self.assertEqual((three["main"]["who"], three["main"]["verb"], three["main"]["object"]),
                         ("и","нэм","ил"))
        self.assertEqual((four["main"]["who"], four["main"]["verb"], four["main"]["object"]),
                         ("инэ","мил",None))
        self.assertNotEqual(one, two)
        self.assertNotEqual(three, four)
        for a,b in zip(phrases[::2], phrases[1::2]):
            self.assertEqual(a.replace(" ",""),b.replace(" ",""))

    def test_outside_not_invalid_or_repaired(self):
        self.assertEqual([x["status"] for x in inspect(
            ["а ки лэлэ эм?", "а ки лэ лэ эм?", "лэлэ а ки эм?",
             "иру.", "и ру."])], ["ok","check","ok","outside","ok"])

    def test_expanded_roles_and_timing(self):
        for actor, moment in [("а", "лэлэ"), ("у", "лулу"), ("о", "лоло")]:
            a, b, bare = inspect([f"{actor} ки {moment} эм?", f"{moment} {actor} ки эм?",
                                  f"{actor} ки эм?"])
            self.assertEqual(a["signature"]["main"]["moment"], moment)
            self.assertEqual(a, b)
            self.assertNotEqual(a, bare)
        item, recipient = inspect(["и му ил бу куа у", "и му ил куа у бу"])
        self.assertEqual(item["signature"]["main"]["focus"], "item")
        self.assertEqual(recipient["signature"]["main"]["focus"], "recipient")

    def test_listening_fixed_results(self):
        stats, _ = assess()
        self.assertEqual((stats["presentations"], stats["atlas_presentations"],
                          stats["paths"],stats["path_ok"]), (138,126,1054,13))
        self.assertEqual((stats["original_ok"],stats["original_check"],stats["original_outside"]),
                         (13,2,123))
        self.assertEqual((stats["covered_alternative_paths"],stats["covered_alternative_outside"],
                          stats["covered_alternative_check"]), (58,55,3))

    def test_dialogue_fixed_results(self):
        stats, _ = assess(dialogue_rows())
        self.assertEqual((stats["presentations"], stats["atlas_presentations"],
                          stats["paths"],stats["path_ok"]), (200,182,694,109))
        self.assertEqual((stats["covered"],stats["covered_multiple_accepted"],
                          stats["covered_different_signature_alts"]), (106,2,2))
        self.assertEqual((stats["covered_alternative_paths"],stats["covered_alternative_outside"],
                          stats["covered_alternative_check"]), (436,433,1))
