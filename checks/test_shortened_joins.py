"""Independent finite checks; no acoustic judgments."""
import re
import unittest

from preference_grammar import presentation_rows, dialogue_rows
from preference_profiles import CONSONANTS, profile
from sense_frequency import inventory
from shortened_joins import shortened_pairs, group_counts, grammar_cases


class ShortenedJoins(unittest.TestCase):
    def test_inventory_inverse(self):
        lexicon = set(inventory())
        total, collisions = shortened_pairs(lexicon)
        inverse = {(w[:i],w[i-1:],w) for w in lexicon for i in range(1,len(w))
                   if w[i-1] in CONSONANTS and w[:i] in lexicon and w[i-1:] in lexicon}
        self.assertEqual(len(lexicon),830)
        self.assertEqual(total,49851)
        self.assertEqual(set(collisions),inverse)
        self.assertEqual(len(collisions),70)
        self.assertIn(("ар","ри","ари"),collisions)

    def test_actual_decks(self):
        lexicon=set(inventory())
        for rows,expected in [(list(presentation_rows()),21),(list(dialogue_rows()),5)]:
            counted=0
            for _,_,_,phrase in rows:
                try:
                    profile(phrase)
                except ValueError:
                    continue
                counted += len(re.findall(r"(?=([пбтквсмнрл])\s+\1)",phrase))
            stats=group_counts(rows,lexicon)
            self.assertEqual(counted,expected)
            self.assertEqual(stats["geminate_joins"],expected)
            self.assertEqual(stats["path_transition_2_2"],expected)

    def test_actual_parser_distinct_supported_form(self):
        stats,witnesses=grammar_cases(list(presentation_rows())+list(dialogue_rows()),set(inventory()))
        self.assertEqual(stats["cases"],25)
        self.assertEqual(stats["paths"],128)
        self.assertEqual(stats["path_ok"],1)
        self.assertEqual(stats["path_outside"],127)
        self.assertEqual(stats["original_ok"],2)
        self.assertEqual(stats["original_outside"],23)
        self.assertEqual(len(witnesses),1)
        study,key,n,phrase,a,b,other,original,changed=witnesses[0]
        self.assertEqual((study,key,n,phrase,a,b,other),
                         ("love","past",1,"и мил ло о","мил","ло","и мил оо"))
        self.assertEqual((original["signature"]["main"]["time"],
                          original["signature"]["main"]["object"]),("ло","о"))
        self.assertEqual((changed["signature"]["main"]["time"],
                          changed["signature"]["main"]["object"]),(None,"оо"))

if __name__=="__main__":
    unittest.main()
