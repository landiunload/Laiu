"""Preserve suffix order, word boundaries and number in short conversations."""
from collections import Counter
import json
import subprocess
import unittest

import course
import interface
import precision
import pud_handout
import pud_sounds
import standard
import study
import trial_lexicon
from test_company import EXTRA_SEAMS
from test_core_standard import LOCAL, cuts, heard
from test_everyday import family
from test_experience import Q, S, group, run
from test_friendly import SEAMS
from test_nested_quantities import readings
from test_together import inventory


PEOPLE = "тэлонур тэлонурам путулур путулурам кунусур кунусурам васотам киматам манотам".split()
OBJECTS = {
    "пи": "бибонум бибонумам бавикам бинэкам соракам миботам нувакам вобикам нивукам",
    "тути": "лэпури пэбакам", "пэнос": "тэнусумам тунэкам пиракам", "бис": "бивосум",
    "кунус": "бупатам", "тувэл": "луратам нулотам", "ро": "бунакам бинатам",
    "пунар": "ламэкам", "пэтис": "рувэриам",
}


def dialogues():
    for person in PEOPLE:
        yield "эмир лэпу лу а?", f"{person} лэпу лу и.", person + "."
    for verb, objects in OBJECTS.items():
        for noun in objects.split():
            yield f"эмас а {verb}?", f"и {verb} {noun}.", noun + "."


class Meadow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entries = standard.meadow()
        cls.old = inventory(meadow=False)
        cls.new = inventory(ripple=False)
        cls.trial = trial_lexicon.build()["entries"]

    def test_derivation_and_slices(self):
        self.assertEqual((len(self.old["words"]), len(self.new["words"])), (1916, 1947))
        self.assertEqual(standard.vocabulary(ripple=False), standard.vocabulary(meadow=False) | self.entries)
        for key in ("words", "en"):
            previous, current = self.old[key], self.new[key]
            self.assertEqual(current.keys() - previous.keys(), self.entries.keys())
            self.assertEqual({k: current[k] for k in previous}, previous)
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        suffixes = Counter()
        for w, (category, ru, en, base) in self.entries.items():
            entry = self.new["words"][w]
            self.assertEqual(category, "Производные")
            self.assertEqual(book["words"][w], [ru, category, base, ""])
            self.assertEqual((entry["group"], entry["d"], self.new["en"][w], labels[ru]),
                             (category, ru, en, en))
            self.assertTrue(entry["lexicalOnly"])
            op = w.removeprefix(base)
            self.assertEqual((entry["base"], entry["op"], entry["parts"]),
                             (base, "-" + op, [base, "-" + op]))
            suffixes[op] += 1
            stem = self.new["words"][base]
            root = stem.get("base", base)
            origin = self.old["words"][root]
            self.assertIn(w, family(root, origin["group"]))
            morphemes = [root] + ([stem["op"][1:]] if root != base else []) + [op]
            self.assertTrue(ru.endswith(" (" + " + ".join(morphemes) + ")"), w)
        self.assertEqual(suffixes, {"ам": 25, "ри": 1, "ум": 2, "ур": 3})

    def test_glosses_without_invented_uses(self):
        cards, phrases = precision.prepare()
        glossary = pud_handout.meanings(cards)
        before = standard.reading_scope(glossary, meadow=False)
        after = standard.reading_scope(glossary, ripple=False)
        promoted = {w for w in glossary if before[w] != after[w]}
        agents = {"тэлонур", "путулур", "кунусур"}
        self.assertEqual(self.entries.keys() - agents, promoted)
        self.assertTrue(agents.isdisjoint(glossary))
        translated = interface.hints(glossary)
        for w in promoted:
            self.assertEqual((before[w], after[w]), ("local", "standard"), w)
            _, ru, en, _ = self.entries[w]
            trial = self.trial[w]
            self.assertEqual(glossary[w], ru)
            self.assertEqual({s["gloss"] for s in trial["senses"]}, {ru})
            self.assertFalse({"gloss", "compare", "loss", "warning", "archive", "question", "held"}
                             .intersection(trial["flags"]))
            self.assertEqual(translated[ru], en + " (" + ru.rsplit(" (", 1)[1])
        self.assertEqual(sum(w in promoted for c in cards for w in c.words), 73)
        self.assertEqual(sum(bool(promoted.intersection(c.words)) for c in cards), 63)
        self.assertEqual(next(c for c in cards if c.position == 410).words.count("нувакам"), 2)
        for scope, totals in ((before, (1559, 267, 183)), (after, (1494, 288, 194))):
            sheets = [{w for w in c.words if scope[w] != "standard"} for c in cards]
            free = sum(not sheet and c.digest[:16] not in phrases for sheet, c in zip(sheets, cards, strict=True))
            self.assertEqual((sum(map(len, sheets)), sheets.count(set()), free), totals)

    def test_spoken_boundaries(self):
        protected = set(self.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        expanded = protected.union(self.entries)
        known = protected.union(self.trial)
        for w, entry in self.old["words"].items():
            known.update(family(w, entry["group"]))
        self.assertTrue(self.entries.keys() <= known)
        self.assertTrue(all(heard(w) == w and pud_sounds.spellable(w) for w in self.entries))
        self.assertTrue(self.entries.keys().isdisjoint(map(heard, known - self.entries.keys())))
        for loss, count in ((False, 61), (True, 697)):
            split = cuts(expanded, self.entries, loss=loss)
            self.assertEqual(split.keys(), self.entries.keys())
            self.assertEqual(sum(map(len, split.values())), count)
            self.assertEqual(cuts(expanded, protected, loss=loss), cuts(protected, protected, loss=loss))
        self.assertEqual(heard("тэлонурам"), heard("тэлон" + "урам"))
        data = json.dumps(dict(before=self.old["words"], after=self.new["words"]), ensure_ascii=False)
        expected = dict(losses=[], accepted=1462781, phases=[], groups=[], degree=True)
        for script, want in ((SEAMS, expected), (EXTRA_SEAMS, [])):
            result = subprocess.check_output(["node", "-e", script], input=data, encoding="utf-8",
                                             timeout=90, cwd=standard.ROOT)
            self.assertEqual(json.loads(result), want)

    def test_short_answers(self):
        deck = list(dialogues())
        self.assertCountEqual([brief[:-1] for _, _, brief in deck], self.entries.keys())
        cases, expected = [], []
        for ask, full, brief in deck:
            for answer in (full, brief):
                cases.append(group("", S + ask, Q + answer))
                expected.append((full, brief, answer == full))
        total = saved = 0
        for (full, brief, long), (rows, short, beats, gain, fee) in zip(expected, run(cases), strict=True):
            self.assertEqual(rows[-1], ["ok", full, None])
            self.assertEqual(short.splitlines()[-1], Q + brief)
            self.assertEqual(fee, 0)
            if long:
                self.assertGreater(gain, 0)
                total += beats
                saved += gain
            else:
                self.assertEqual(gain, 0)
        self.assertEqual((total, total - saved), (341, 251))

    def test_lost_boundaries_and_new_participants(self):
        ask = "эмир лэпу лу а?"
        cases = [group("", S + ask, Q + verb + " урам.") for verb in ("тэлон", "путул", "кунус")]
        for rows, _, _, gain, _ in run(cases):
            self.assertEqual(rows[-1][0], "outside")
            self.assertEqual(gain, 0)
        examples = ["и тэлон урам.", "и лэпу тэлонурам.", "и тэлонурам.", "и лэпу тэлон урам."]
        parsed = readings(examples)
        for text in examples[:2]:
            self.assertEqual(parsed[text][1], [["Действующее лицо", 0, 0], ["Сказуемое", 1, 1],
                                               ["Прямое дополнение", 2, 2]])
        for text in examples[2:]:
            self.assertIsNone(parsed[text])
        changed = [(ask, "тэлонурам лэпу ло и."), (ask, "тэлонурам лэпу лу а."),
                   ("эмас а пи?", "и пи ло бавикам.")]
        cases = [group("", S + q, Q + a) for q, a in changed]
        for (_, answer), (rows, short, _, gain, _) in zip(changed, run(cases), strict=True):
            self.assertEqual(rows[-1], ["ok", answer, None])
            self.assertEqual(short.splitlines()[-1], Q + answer)
            self.assertEqual(gain, 0)

    def test_lean_independent_analysis(self):
        # The Lean reader splits by ending and tests old stems, without
        # reading the prescribed root or the gloss of a new entry.
        probe = """import Laiu.Meadow
open Laiu.Meadow
#eval entries.filterMap (fun e => (analyse e.word).map
  fun a => [e.word, e.base, a.root, a.suffix.getD "", a.form.stem, a.form.word])
"""
        check = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                               cwd=standard.ROOT / "Lean", input=probe,
                               capture_output=True, encoding="utf-8", timeout=120)
        self.assertEqual(check.returncode, 0, check.stderr + check.stdout[-1100:])
        expected = []
        for w, (*_, base) in self.entries.items():
            stem = base if w == base + "ам" else w
            root = self.new["words"][stem].get("base", stem)
            expected.append([w, base, root, stem.removeprefix(root), stem, w])
        self.assertEqual(json.loads(check.stdout), expected)


if __name__ == "__main__":
    unittest.main()
