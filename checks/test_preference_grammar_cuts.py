from hashlib import sha256
from itertools import combinations
import json
import unittest

from preference_grammar_cuts import assess_cuts, minimum_cuts, positions
from preference_grammar_cuts import brute_cuts


class GrammarCuts(unittest.TestCase):
    def test_positions(self):
        self.assertEqual(positions("ла, и бис а."), frozenset({4,7}))
        self.assertEqual(positions("ла, и би са."), frozenset({4,6}))
        self.assertEqual(positions("ли, и нэм ил."), frozenset({4,7}))
        self.assertEqual(positions("ли, инэ мил."), frozenset({6}))
        self.assertEqual(positions("а · а"), frozenset())

    def test_exact_corpus(self):
        stats, rows = assess_cuts()
        self.assertEqual((stats["listening_original_ok"],stats["dialogue-release_original_ok"]),
                         (16,106))
        self.assertEqual((stats["listening_zero"],stats["dialogue-release_zero"],
                          stats["dialogue-release_marked"]), (16,104,2))
        self.assertEqual((stats["listening_outside_or_check_alternatives"],
                          stats["dialogue-release_outside_or_check_alternatives"]), (79,434))
        # Replay against 039bda3 retained every old ID, phrase, alternative and cut.
        original = sorted(r for r in rows if r[0] != "quantifiers")
        self.assertEqual(len(original), 119)
        self.assertEqual(sha256(json.dumps(original).encode()).hexdigest(),
                         "80d70ed14de45ff70b425aea19ce0601f64ef5815d35a869ed2e331e4f7fb01d")
        self.assertCountEqual([r[1:] for r in rows if r[0] == "quantifiers"], [
            ("negative", 1, "и ли пи ас иам ти.", (), ()),
            ("negative", 2, "и пи нэ ти.", (), ()),
            ("answer", 2, "а пи ас иам ти эм? ли.", (), ()),
        ])
        found = [(phrase, alts, marks) for *_,phrase,alts,marks in rows if alts]
        self.assertEqual(found, [("ла, и бис а.", ("ла, и би са.",), (7,)),
                                 ("ли, и нэм ил.", ("ли, инэ мил.",), (4,))])

    def test_internal_split_unresolved(self):
        self.assertIsNone(minimum_cuts("аа а", ["а а а"]))
        self.assertEqual(minimum_cuts("аа а", []), ())
        self.assertRaises(ValueError, minimum_cuts, "аа а", ["а аа а"])

    def test_tie_and_multiple_conflicts(self):
        self.assertEqual(minimum_cuts("а а а", ["ааа"]), (1,))
        self.assertEqual(minimum_cuts("а а а", ["аа а", "а аа"]), (1,2))
        self.assertEqual(minimum_cuts("а а а", ["аа а", "ааа", "аа а"]), (1,))

    def test_all_small_conflict_subsets(self):
        # All eight possible cuts across four identical letters; all subsets
        # of those possible alternative paths, including internal ambiguity.
        variants = []
        for mask in range(8):
            variants.append("".join((" " if i and mask & (1 << (i-1)) else "") + "а"
                                    for i in range(4)))
        count = 0
        for original in variants:
            others = [v for v in variants if v != original]
            for size in range(len(others)+1):
                for competing in combinations(others, size):
                    self.assertEqual(minimum_cuts(original, competing),
                                     brute_cuts(original, competing))
                    count += 1
        self.assertEqual(count, 1024)

    def test_lean_actual_witnesses(self):
        from pathlib import Path
        import subprocess
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu"
        if not all((built / name).is_file() for name in
                   ("EmotionalContent.olean", "PolarityAnswers.olean")):
            self.skipTest("Build the two Lean parser modules first")
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "../checks/preference_grammar_cuts.lean"],
                       cwd=root / "Lean", timeout=120, check=True)

    def test_expr_fragment_temporal_coverage(self):
        from expression import parse
        from preference_grammar import presentation_rows, alternatives
        from sense_frequency import inventory
        selected = {("general","order"), ("time","soon"), ("time","recent")}
        rows = [p for study,key,_,p in presentation_rows() if (study,key) in selected]
        paths = [candidate for p in rows for candidate in alternatives(p,set(inventory()))]
        self.assertEqual((len(rows), len(paths)), (6,25))
        # Verify the static Lean finite witness lists are exactly the current
        # enumerated paths, not a smaller hand-selected subset.
        import json
        from pathlib import Path
        lean = Path(__file__).with_name("preference_grammar_cuts.lean").read_text(encoding="utf-8")
        listed = lean.split("private def temporalPaths : List (List String) :=\n", 1)[1]
        listing, orig = listed.split("private def originalTemporalPaths : List (List String) :=\n", 1)
        original_listing = orig.split("example :", 1)[0].strip()
        self.assertEqual(json.loads(listing), [p.removesuffix("?").split() for p in paths])
        self.assertEqual(json.loads(original_listing),
                         [p.removesuffix("?").split() for p in paths if p in rows])
        # The independent EXPR experiment isn't a full question parser.
        # Remove punctuation only; keep the question particle.
        for candidate in paths:
            with self.assertRaises(ValueError, msg=candidate):
                parse(candidate.removesuffix("?"))
