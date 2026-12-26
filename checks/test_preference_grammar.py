"""Independent prefix search and actual fragment counterexamples."""
from hashlib import sha256
from itertools import product
import json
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
                          stats["paths"],stats["path_ok"]), (138,126,1054,16))
        self.assertEqual((stats["path_check"], stats["path_outside"]), (8,1030))
        self.assertEqual((stats["original_ok"],stats["original_check"],stats["original_outside"]),
                         (16,0,122))
        self.assertEqual((stats["covered_alternative_paths"],stats["covered_alternative_outside"],
                          stats["covered_alternative_check"]), (79,74,5))
        self.assertEqual((stats["covered_lexically_multiple"],stats["covered_only_original_accepted"]), (14,16))

    def test_only_quantified_patients_extend_the_accepted_paths(self):
        # Sorted (phrase, signature) multisets before quantified objects, 039bda3.
        # Retain duplicate presentations. No rejected path becomes an old-style reading.
        for rows, size, digest, added in (
            (presentation_rows(), 13, "a70340065f4a3107cf4c0be994901652aa24c77894bfe0d2e3d810222eace788",
             [("а пи ас иам ти эм? ли.", "иам"), ("и ли пи ас иам ти.", "иам"), ("и пи нэ ти.", "нэ")]),
            (dialogue_rows(), 109, "7b18c2432158b11d09c9909b5882c303de8cdc0860460cd2d2caf97730fdee7a", []),
        ):
            _, details = assess(rows)
            accepted = sorted(t for *_, paths in details for t in paths)
            prior, extended = [], []
            for text, result in zip(accepted, inspect(accepted), strict=True):
                reading = result["signature"]
                main = reading["main"]
                if main and main.get("quantity"):
                    extended.append((text, main["quantity"]))
                    self.assertEqual(main["object"], "ти")
                else:
                    prior.append((text, reading))
            self.assertEqual(extended, added)
            self.assertEqual(len(prior), size)
            self.assertEqual(sha256(json.dumps(prior, sort_keys=True).encode()).hexdigest(), digest)

    def test_dialogue_fixed_results(self):
        stats, _ = assess(dialogue_rows())
        self.assertEqual((stats["presentations"], stats["atlas_presentations"],
                          stats["paths"],stats["path_ok"]), (200,182,694,109))
        self.assertEqual((stats["covered"],stats["covered_multiple_accepted"],
                          stats["covered_different_signature_alts"]), (106,2,2))
        self.assertEqual((stats["covered_alternative_paths"],stats["covered_alternative_outside"],
                          stats["covered_alternative_check"]), (436,433,1))
