"""Check the registered plurals, their prior stems and short spoken answers."""
from collections import Counter
import json
import subprocess
import unittest

import course
import interface
import precision
import pronunciation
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


class NearbyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.nearby()
        cls.old = inventory(nearby=False)
        cls.new = inventory(picnic=False)
        cls.protected = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        cls.plurals = {w: base for w, (*_, base) in cls.words.items() if base}
        cls.trial = trial_lexicon.build()["entries"]
        cls.families = [form for w, (g, _, _, base) in cls.words.items()
                        if not base for form in family(w, g)]

    def test_slices(self):
        self.assertEqual(len(self.words), 27)
        self.assertEqual((len(self.old["words"]), len(self.new["words"])), (1873, 1900))
        self.assertEqual(standard.vocabulary(picnic=False), standard.vocabulary(nearby=False) | self.words)
        for key in ("words", "en"):
            self.assertEqual(self.new[key].keys() - self.old[key].keys(), self.words.keys())
            self.assertEqual({w: d for w, d in self.new[key].items() if w not in self.words}, self.old[key])
        self.assertEqual(Counter(g for g, *_ in self.words.values()),
                         {"Существительные": 5, "Глаголы": 1, "Производные": 21})

    def test_origins_translations_and_audio(self):
        clips = pronunciation.read_bank("trials")
        english = interface.hints({w: ru for w, (_, ru, *_) in self.words.items()})
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        glosses = {d["d"] for d in self.old["words"].values()}
        for w, (group, ru, en, base) in self.words.items():
            with self.subTest(word=w):
                case = self.trial[w]
                # The earlier doctor exercise gives the same meaning without
                # spelling out the two suffixes. Neither sense may drift.
                expected = {ru} if w != "вэмаурам" else {"врачи", "врачи (вэма + ур + ам)"}
                self.assertEqual({s["gloss"] for s in case["senses"]}, expected)
                self.assertEqual({s["gloss"] for s in case["senses"] if s["source"] == "PUD"}, {ru})
                self.assertFalse({"gloss", "compare", "loss", "warning", "archive", "question", "held"}
                                 .intersection(case["flags"]))
                self.assertTrue(clips[w])
                self.assertNotIn(ru, glosses)
                glosses.add(ru)
                self.assertEqual(book["words"][w], [ru, group, base, ""])
                entry = self.new["words"][w]
                self.assertEqual((entry["group"], entry["d"], self.new["en"][w]), (group, ru, en))
                self.assertEqual(labels[ru], en)
                self.assertIs(entry["lexicalOnly"], True)
                self.assertEqual(entry.get("base", ""), base)
                suffix = ""
                if base:
                    stem = self.new["words"][base]
                    self.assertEqual((entry["parts"], entry["op"], w), ([base, "-ам"], "-ам", base + "ам"))
                    root = stem.get("base", base)
                    self.assertIn(w, family(root, self.new["words"][root]["group"]))
                    if root != base:
                        self.assertEqual(case["root"], root)
                        self.assertEqual(base, root + stem["op"][1:])
                        suffix = f" ({root} + {stem['op'][1:]} + ам)"
                        self.assertTrue(ru.endswith(suffix))
                    else:
                        self.assertEqual(case["split"], [base, "ам"])
                        self.assertEqual(stem["group"], "Существительные")
                self.assertEqual(english[ru], en + suffix)

    def test_independent_reading(self):
        cards, phrases = precision.prepare()
        glossary = pud_handout.meanings(cards)
        before = standard.reading_scope(glossary, nearby=False)
        after = standard.reading_scope(glossary, picnic=False)
        changed = {w for w in glossary if before[w] != after[w]}
        self.assertEqual(changed, self.words.keys())
        for w in changed:
            self.assertEqual((before[w], after[w]), ("local", "standard"), w)
            self.assertEqual(glossary[w], self.words[w][1])
        self.assertEqual(sum(w in changed for c in cards for w in c.words), 99)
        self.assertEqual(sum(bool(changed.intersection(c.words)) for c in cards), 85)
        for scope, totals in ((before, (1648, 246, 171)), (after, (1559, 267, 183))):
            sheets = [{w for w in c.words if scope[w] != "standard"} for c in cards]
            free = sum(not sheet and c.digest[:16] not in phrases for sheet, c in zip(sheets, cards, strict=True))
            self.assertEqual((sum(map(len, sheets)), sheets.count(set()), free), totals)

    def test_families_and_sound_length(self):
        occupied = self.protected.copy()
        for w, (group, *_) in standard.vocabulary(nearby=False).items():
            occupied.update(family(w, group))
        outside = self.trial.keys() - set(self.families)
        self.assertEqual(len(self.families), 28)
        self.assertEqual(len(set(map(heard, self.families))), 28)
        self.assertTrue(all(map(pud_sounds.spellable, self.families)))
        self.assertTrue(set(map(heard, self.families)).isdisjoint(map(heard, occupied | outside)))
        self.assertTrue(set(map(heard, self.words)).isdisjoint(map(heard, self.protected)))
        self.assertEqual(set(map(heard, self.words)), set(self.words))
        for word in self.words:
            self.assertNotRegex(word, r"[пткбсв]{2}")
        self.assertEqual(Counter(sum(ch in "аэиоу" for ch in w) for w in self.words), {2: 4, 3: 4, 4: 19})

    def test_boundaries_and_short_forms(self):
        pool = self.protected.union(self.words)
        exact = {}
        for w, stem in self.plurals.items():
            d = self.new["words"][stem]
            exact[w] = {(stem, "ам")}
            if d.get("op") in ("-ри", "-ур"):
                exact[w].add((d["base"], d["op"][1:], "ам"))
            if d.get("op") == "-ур":
                exact[w].add((d["base"], "урам"))
        self.assertEqual(cuts(pool, self.words, loss=False), exact)
        self.assertEqual(sum(map(len, exact.values())), 42)
        reduced = cuts(pool, self.words, loss=True)
        self.assertEqual(set(reduced), set(self.plurals))
        self.assertEqual(sum(map(len, reduced.values())), 509)
        for loss in (False, True):
            self.assertEqual(cuts(pool, self.protected, loss=loss),
                             cuts(self.protected, self.protected, loss=loss))
        data = {"before": self.old["words"], "after": self.new["words"]}
        expected = {"losses": [], "accepted": 1367686, "phases": [], "groups": [], "degree": True}
        for script, result in ((SEAMS, expected), (EXTRA_SEAMS, [])):
            test = subprocess.run(["node", "-e", script], cwd=standard.ROOT, timeout=90, encoding="utf-8",
                                  input=json.dumps(data, ensure_ascii=False), capture_output=True)
            self.assertEqual(test.returncode, 0, test.stderr)
            self.assertEqual(json.loads(test.stdout), result)

    def test_argument_order(self):
        positive = {
            "и тувори вэви.": ["Действующее лицо", "Сказуемое", "Прямое дополнение"],
            "вэви сэ тувори.": ["Объект действия", "Пассив", "Сказуемое"],
            "эмас а тувори?": ["Указатель вопроса", "Действующее лицо", "Сказуемое"],
            "и тувэл урам.": ["Действующее лицо", "Сказуемое", "Прямое дополнение"],
            "и лэпу тувэлурам.": ["Действующее лицо", "Сказуемое", "Прямое дополнение"],
        }
        invalid = ["и тувори.", "и тувори куа там.", "и тувори вэви куа там.",
                   "и сэ тувори вэви.", "и тувэлурам.", "и лэпу тувэл урам."]
        results = readings([*positive, *invalid])
        for text, expected in positive.items():
            kind, parts, _ = results[text]
            self.assertEqual(kind, "open" if text.endswith("?") else "statement")
            self.assertEqual(parts, [[role, i, i] for i, role in enumerate(expected)], text)
        for text in invalid:
            self.assertIsNone(results[text], text)

    def test_short_answers_keep_number_and_agent(self):
        question = "эмир лэпу лу а?"
        questions, expected = [], []
        for plural, stem in self.plurals.items():
            d = self.new["words"][stem]
            if d.get("op") != "-ур":
                continue
            for noun in (stem, plural):
                full = noun + " лэпу лу и."
                short = noun + "."
                for spoken, saved in ((short, 0), (full, 4)):
                    questions.append(group("", S + question, Q + spoken))
                    expected.append((full, short, saved))
            questions.append(group("", S + question, Q + d["base"] + " урам."))
            expected.append(None)
        self.assertEqual(len(questions), 40)
        for target, (rows, reduced, total, saved, context) in zip(expected, run(questions), strict=True):
            if target is None:
                self.assertEqual(rows[-1][0], "outside")
                continue
            full, short, gain = target
            self.assertEqual(rows[-1], ["ok", full, None])
            self.assertEqual(reduced.splitlines()[-1], Q + short)
            self.assertEqual((saved, context), (gain, 0))
            self.assertEqual(total - gain, 6 + sum(ch in "аэиоу" for ch in short))
        changed = ["тувэлурам лэпу ло и.", "тувэлурам лэпу лу а."]
        tests = [group("", S + question, Q + text) for text in changed]
        for message, (rows, reduced, *_) in zip(changed, run(tests), strict=True):
            self.assertEqual(rows[-1], ["ok", message, None])
            self.assertEqual(reduced.splitlines()[-1], Q + message)

    def test_lean_inventory_and_plural_analysis(self):
        probe = """import Laiu.Nearby
open Laiu.Nearby
#eval entries.map (fun e => [e.word, e.group, e.base])
#eval productive
#eval entries.filterMap (fun e => (parsePlural e.word).map
  fun a => [e.word, a.form.stem, a.root, a.suffix.getD "", a.form.word])
"""
        check = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=standard.ROOT / "Lean",
                               input=probe, capture_output=True, encoding="utf-8", timeout=180)
        self.assertEqual(check.returncode, 0, check.stderr + check.stdout[-1200:])
        result = check.stdout.strip()
        entries, end = json.JSONDecoder().raw_decode(result)
        self.assertEqual(entries, [[w, g, b] for w, (g, _, _, b) in self.words.items()])
        result = result[end:].strip()
        productive, end = json.JSONDecoder().raw_decode(result)
        self.assertCountEqual(productive, self.families)
        analyses = []
        for w, stem in self.plurals.items():
            singular = self.new["words"][stem]
            analyses.append([w, stem, singular.get("base", stem), singular.get("op", "")[1:], w])
        self.assertEqual(json.loads(result[end:]), analyses)


if __name__ == "__main__":
    unittest.main()
