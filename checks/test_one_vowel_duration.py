"""Independent length-run inventory and actual bounded parser comparisons."""
from collections import Counter
from itertools import combinations
import re
import unittest

from preference_grammar import presentation_rows, dialogue_rows
from preference_profiles import VOWELS,TOKEN
from sense_frequency import inventory
from one_vowel_duration import duration_groups,one_step,trial_cases,grammar_cases


class OneVowelDuration(unittest.TestCase):
    def test_inventory_scopes_and_inverse_run_distance(self):
        stock=inventory()
        roots={w for w,d in stock.items() if d["group"] not in {"Производные","Ясные формы"}}
        lexicon=set(stock)
        rg,ag=duration_groups(roots),duration_groups(lexicon)
        self.assertEqual((len(roots),len(lexicon)),(195,830))
        self.assertEqual((len(rg),sum(map(len,rg.values()))),(11,23))
        self.assertEqual((len(ag),sum(map(len,ag.values()))),(29,60))
        self.assertTrue(all(ag[k]==v for k,v in rg.items()))
        self.assertEqual(len(ag.keys()-rg.keys()),18)
        # Independent grouping by maximal letter runs. All nonvowel lengths
        # and all other vowel lengths remain fixed.
        def runs(w):
            return [(m[0][0],len(m[0])) for m in re.finditer(r"(.)\1*",w)]
        expected=set()
        by_signature={}
        for w in sorted(lexicon):
            by_signature.setdefault(tuple(c for c,_ in runs(w)),[]).append(w)
        for group in by_signature.values():
            for a,b in combinations(group,2):
                x,y=runs(a),runs(b)
                delta=[(c,abs(n-m)) for (c,n),(_,m) in zip(x,y) if n!=m]
                if len(delta)==1 and delta[0][0] in VOWELS and delta[0][1]==1:
                    expected.add((a,b))
        actual={tuple(sorted((w,t))) for w in lexicon for t in one_step(w,lexicon)}
        self.assertEqual(actual,expected)
        self.assertEqual(len(actual),31)

    def test_full_decks_and_unchanged_word_boundaries(self):
        lexicon=set(inventory())
        a,preference=trial_cases(presentation_rows(),lexicon)
        b,dialogue=trial_cases(dialogue_rows(),lexicon)
        self.assertEqual((a["presentations"],a["outside_atlas"],a["cases"],a["shorter"]),
                         (138,12,226,1))
        self.assertEqual((b["presentations"],b["outside_atlas"],b["cases"],b["shorter"]),
                         (200,18,141,3))
        for _,_,_,phrase,i,word,other,direction,changed in preference+dialogue:
            old,new=TOKEN.findall(phrase),TOKEN.findall(changed)
            self.assertEqual(len(old),len(new))
            self.assertEqual(old[:i]+old[i+1:],new[:i]+new[i+1:])
            self.assertEqual((old[i],new[i]),(word,other))
            self.assertEqual(len(other)-len(word),1 if direction=="longer" else -1)

    def test_actual_parser_structural_differences(self):
        lexicon=set(inventory())
        _,a=trial_cases(presentation_rows(),lexicon)
        _,b=trial_cases(dialogue_rows(),lexicon)
        stats,fields,pairs=grammar_cases(a+b)
        self.assertEqual(dict(stats),dict(status_outside_outside=244,status_ok_ok=103,
          different_structure=103,different_longer=103,status_ok_outside=20,
          unique_texts=547))
        self.assertEqual(fields,Counter({".main.who":69,".main.object":14,".child.who":12,
            ".main.property":7,".main.quality":2,
            ".main.role":2,".main.holder":3,".main.owner":1,".child.role":1}))
        self.assertEqual(pairs,Counter({("и","ии"):50,("а","аа"):30,("о","оо"):6,("у","уу"):3,
            ("нар","наар"):1,("пар","паар"):1,("ва","ваа"):1,("сим","сиим"):4,("ви","вии"):2,
            ("сули","сулии"):2,("сула","сулаа"):3}))

        # Only the three previously unsupported quantified objects add pairs.
        quantified = {"и ли пи ас иам ти.", "и пи нэ ти.", "а пи ас иам ти эм? ли."}
        extra = [case for case in a+b if case[3] in quantified]
        self.assertEqual({case[3] for case in extra}, quantified)
        counts, changes, pronouns = grammar_cases(extra)
        self.assertEqual(dict(counts), dict(status_ok_ok=3, different_structure=3,
                                          different_longer=3, unique_texts=6))
        self.assertEqual(changes, Counter({".main.who":3}))
        self.assertEqual(pronouns, Counter({("и","ии"):2,("а","аа"):1}))

    def test_owner_is_distinct_from_subject_and_shared_actor_is_projected_twice(self):
        from preference_grammar import inspect
        from one_vowel_duration import changed_fields
        for source,target,changed in [
                ("ла. и ми ру куа там сули.", "ла. и ми ру куа там сулии.", [".child.role"]),
                ("то ри там сула эм?", "то ри там сулаа эм?", [".main.owner"]),
                ("эмбо там сула ри?", "эмбо там сулаа ри?", [".main.holder"]),
                ("и ми но.", "ии ми но.", [".child.who", ".main.who"])]:
            a,b = inspect([source,target])
            self.assertEqual(list(changed_fields(a["signature"], b["signature"])), changed)


if __name__=="__main__":
    unittest.main()
