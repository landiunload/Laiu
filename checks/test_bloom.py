"""Sound boundaries, roles and scope of derived words in the reading course."""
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


PEOPLE = ("бибонур", "бибонурам")
OBJECTS = {
    "пи": "мэвоум мэвоумам салотам нитакам тэлутам расэкам кэвутам",
    "ро": "бибонри бибонриам", "тувэл": "кутоалам тэлонум тэлонумам",
    "толус": "павунал", "пэнос": "нэрукриам", "кунус": "бэсатам", "бэкис": "тумиам",
    "тиром": "тосикам рунокам тэлакам тавукам ноломам кувотам кусутам касэрам",
}
ADVERBS = {"и вэл а": "мулому", "и ки": "нутану", "и мит": "тарону"}


def dialogues():
    for person in PEOPLE:
        yield "эмир лэпу лу а?", f"{person} лэпу лу и.", person + "."
    for verb, objects in OBJECTS.items():
        for noun in objects.split():
            yield f"эмас а {verb}?", f"и {verb} {noun}.", noun + "."


class Bloom(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entries = standard.bloom()
        cls.old = inventory(bloom=False)
        cls.new = inventory(lantern=False)
        cls.trial = trial_lexicon.build()["entries"]

    def test_surface_and_origins(self):
        old, new = self.old["words"], self.new["words"]
        self.assertEqual((len(old), len(new)), (1963, 1992))
        self.assertEqual(standard.vocabulary(lantern=False), standard.vocabulary(bloom=False) | self.entries)
        for key in ("words", "en"):
            previous, current = self.old[key], self.new[key]
            self.assertEqual(current.keys() - previous.keys(), self.entries.keys())
            self.assertEqual({k: current[k] for k in previous}, previous)
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        suffixes = Counter()
        for w, (category, ru, en, base) in self.entries.items():
            entry = new[w]
            self.assertEqual(category, "Производные")
            self.assertEqual(book["words"][w], [ru, category, base, ""])
            self.assertEqual((entry["group"], entry["d"], self.new["en"][w], labels[ru]),
                             (category, ru, en, en))
            self.assertTrue(entry["lexicalOnly"])
            op = w.removeprefix(base)
            self.assertEqual((entry["base"], entry["op"], entry["parts"]),
                             (base, "-" + op, [base, "-" + op]))
            suffixes[op] += 1
            root = new[base].get("base", base)
            self.assertIn(w, family(root, old[root]["group"]))
            morphemes = [root] + ([new[base]["op"][1:]] if root != base else []) + [op]
            self.assertTrue(ru.endswith(" (" + " + ".join(morphemes) + ")"), w)
        self.assertEqual(suffixes, {"ам": 21, "у": 3, "ум": 2, "ур": 1, "ри": 1, "ал": 1})

    def test_only_attested_senses_change_the_reader(self):
        cards, _ = precision.prepare()
        glossary = pud_handout.meanings(cards)
        before = standard.reading_scope(glossary, bloom=False)
        after = standard.reading_scope(glossary, lantern=False)
        promoted = {w for w in glossary if before[w] != after[w]}
        singles = {"бибонур", "бибонри", "мэвоум", "тэлонум"}
        self.assertEqual(promoted, self.entries.keys() - singles)
        for w in singles:
            self.assertNotIn(w, glossary)
            self.assertIn(w + "ам", promoted)
        translations = interface.hints(glossary)
        for w in promoted:
            self.assertEqual((before[w], after[w]), ("local", "standard"), w)
            _, ru, en, _ = self.entries[w]
            self.assertEqual(glossary[w], ru)
            self.assertEqual({s["gloss"] for s in self.trial[w]["senses"]}, {ru})
            self.assertFalse({"gloss", "compare", "loss", "warning", "archive", "question", "held"}
                             .intersection(self.trial[w]["flags"]))
            self.assertEqual(translations[ru], en + " (" + ru.rsplit(" (", 1)[1])
        per_card = [promoted.intersection(c.words) for c in cards]
        self.assertEqual(sum(w in promoted for c in cards for w in c.words), 46)
        self.assertEqual((sum(map(bool, per_card)), sum(map(len, per_card))), (41, 42))
        self.assertEqual(next(c for c in cards if c.position == 641).words.count("павунал"), 2)

    def test_spoken_boundaries(self):
        old = self.old["words"]
        protected = set(old).union(LOCAL, course.SHORT, {"вэну"})
        expanded = protected.union(self.entries)
        known = protected.union(self.trial)
        for w, entry in old.items():
            known.update(family(w, entry["group"]))
        self.assertTrue(self.entries.keys() <= known)
        self.assertTrue(all(heard(w) == w and pud_sounds.spellable(w) for w in self.entries))
        self.assertTrue(self.entries.keys().isdisjoint(map(heard, known - self.entries.keys())))
        for loss, count in ((False, 56), (True, 567)):
            split = cuts(expanded, self.entries, loss=loss)
            self.assertEqual(split.keys(), self.entries.keys() - {"мэвоум"})
            self.assertEqual(sum(map(len, split.values())), count)
            self.assertIn(("бибон", "урам"), split["бибонурам"])
            self.assertEqual(cuts(expanded, protected, loss=loss), cuts(protected, protected, loss=loss))
        data = json.dumps(dict(before=old, after=self.new["words"]), ensure_ascii=False)
        expected = dict(losses=[], accepted=1574742, phases=[], groups=[], degree=True)
        for script, want in ((SEAMS, expected), (EXTRA_SEAMS, [])):
            result = subprocess.check_output(["node", "-e", script], input=data, encoding="utf-8",
                                             timeout=90, cwd=standard.ROOT)
            self.assertEqual(json.loads(result), want)

    def test_short_answers_preserve_number_and_derivation(self):
        deck = list(dialogues())
        self.assertCountEqual([brief[:-1] for _, _, brief in deck] + list(ADVERBS.values()), self.entries)
        cases = [group("", S + ask, Q + a) for ask, full, brief in deck for a in (full, brief)]
        results = iter(run(cases))
        total = saved = 0
        for _, full, brief in deck:
            for is_full in (True, False):
                rows, short, beats, gain, fee = next(results)
                self.assertEqual(rows[-1], ["ok", full, None])
                self.assertEqual(short.splitlines()[-1], Q + brief)
                self.assertEqual(fee, 0)
                if is_full:
                    self.assertGreater(gain, 0)
                    total += beats
                    saved += gain
                else:
                    self.assertEqual(gain, 0)
        self.assertEqual((total, total - saved), (278, 207))

    def test_manner_does_not_name_a_person_or_take_plural(self):
        valid = [f"{clause} {adv}." for clause, adv in ADVERBS.items()]
        invalid = [f"{clause} {adv}ам." for clause, adv in ADVERBS.items()]
        invalid += ["и вэл а мулом у.", "и вэл а мулом.", "и бибонурам.", "и лэпу бибон урам."]
        nominal = ["и бибон урам.", "и лэпу бибонурам."]
        parsed = readings(valid + invalid + nominal)
        for text in valid:
            end = len(text.split()) - 1
            self.assertEqual(parsed[text][1][-1], ["Обстоятельство", end, end])
        for text in invalid:
            self.assertIsNone(parsed[text], text)
        for text in nominal:
            self.assertEqual(parsed[text][1], [["Действующее лицо", 0, 0], ["Сказуемое", 1, 1],
                                               ["Прямое дополнение", 2, 2]])
        cases = [group("", S + "эмир лэпу лу а?", Q + a) for a in ("бибон урам.", "мулому.")]
        for rows, _, _, gain, _ in run(cases):
            self.assertEqual(rows[-1][0], "outside")
            self.assertEqual(gain, 0)

    def test_lean_recovers_word_class_and_both_stems(self):
        probe = """import Laiu.Bloom
open Laiu.Bloom
#eval entries.filterMap (fun e => (analyse e.word).map
  fun a => [e.word, a.base, a.root, a.word, match a with
    | .noun n => n.suffix.getD ""
    | .manner _ => Laiu.Morphology.mannerSuffix])
"""
        check = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                               cwd=standard.ROOT / "Lean", input=probe,
                               capture_output=True, encoding="utf-8", timeout=120)
        self.assertEqual(check.returncode, 0, check.stderr + check.stdout[-1100:])
        expected = []
        for w, (*_, base) in self.entries.items():
            stem = base if w == base + "ам" else w
            root = self.new["words"][stem].get("base", stem)
            expected.append([w, base, root, w, stem.removeprefix(root)])
        self.assertEqual(json.loads(check.stdout), expected)


if __name__ == "__main__":
    unittest.main()
