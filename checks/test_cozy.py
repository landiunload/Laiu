"""Verify the spoken vocabulary for nature, observation and shared activities."""
from collections import Counter, defaultdict
import json
import re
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


class CozyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.cozy()
        cls.old = inventory(cozy=False)
        cls.new = inventory(cuddly=False)
        cls.protected = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        cls.trial = trial_lexicon.build()["entries"]
        cls.origins = defaultdict(list)
        for word, (group, _, _, base) in cls.words.items():
            if not base:
                for form in family(word, group):
                    cls.origins[form].append(word)

    def test_slices(self):
        self.assertEqual(len(self.words), 57)
        self.assertEqual(len(self.new["words"]), 1857)
        self.assertEqual(standard.vocabulary(cuddly=False), standard.vocabulary(cozy=False) | self.words)
        for key in ("words", "en"):
            self.assertEqual(self.new[key].keys() - self.old[key].keys(), self.words.keys())
            self.assertEqual({w: d for w, d in self.new[key].items() if w not in self.words}, self.old[key])
        for stop, count in (("extended", 859), ("practical", 959), ("friendly", 1059),
                            ("company", 1122), ("moments", 1179), ("living", 1254), ("daily", 1344),
                            ("scenes", 1425), ("together", 1522), ("discovery", 1622), ("kindness", 1722),
                            ("cozy", 1800)):
            self.assertEqual(len(inventory(**{stop: False})["words"]), count)

    def origin(self, word):
        # The PUD glossary spells out two plurals in both languages and
        # records their split separately instead of appending the derivation.
        case = self.trial[word]
        if word in ("кулиам", "мопуам"):
            root = word.removesuffix("ам")
            self.assertNotIn("root", case)
            self.assertEqual(case["split"], [root, "ам"])
            self.assertEqual(self.words[word][2], self.words[root][2] + "s")
            return root
        return case.get("root", "")

    def test_origins_translations_and_audio(self):
        clips = pronunciation.read_bank("trials")
        english = interface.hints({w: self.trial[w]["senses"][0]["gloss"] for w in self.words})
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        known = set(self.old["words"])
        glosses = {d["d"] for d in self.old["words"].values()}
        for w, (group, ru, en, base) in self.words.items():
            with self.subTest(word=w):
                case = self.trial[w]
                self.assertEqual({s["gloss"] for s in case["senses"]}, {ru})
                self.assertFalse({"gloss", "compare", "loss", "warning", "archive", "question", "held"}
                                 .intersection(case["flags"]))
                self.assertEqual(self.origin(w), base)
                self.assertTrue(clips[w])
                self.assertNotIn(ru, glosses)
                glosses.add(ru)
                self.assertRegex(en, "[A-Za-z]")
                self.assertNotRegex(en, "[А-яЁё]")
                self.assertEqual(book["words"][w], [ru, group, base, ""])
                entry = self.new["words"][w]
                self.assertEqual((entry["group"], entry["d"], self.new["en"][w]), (group, ru, en))
                self.assertEqual(labels[ru], en)
                self.assertIs(entry["lexicalOnly"], True)
                self.assertEqual(entry.get("base", ""), base)
                suffix = ""
                if base:
                    self.assertIn(base, known)
                    self.assertIn(w, family(base, self.new["words"][base]["group"]))
                    op = w.removeprefix(base)
                    self.assertEqual(entry["parts"], [base, "-" + op])
                    self.assertEqual(entry["op"], "-" + op)
                    if "root" in case:
                        suffix = f" ({base} + {op})"
                        self.assertTrue(ru.endswith(suffix))
                self.assertEqual(english[ru], en + suffix)
            known.add(w)

    def test_independent_reading(self):
        cards, phrases = precision.prepare()
        glossary = pud_handout.meanings(cards)
        before = standard.reading_scope(glossary, cozy=False)
        after = standard.reading_scope(glossary, cuddly=False)
        changed = {w for w in glossary if before[w] != after[w]}
        self.assertEqual(changed, self.words.keys())
        for w in changed:
            self.assertEqual((before[w], after[w]), ("local", "standard"), w)
            self.assertEqual(glossary[w], self.words[w][1])
        self.assertEqual(sum(w in changed for c in cards for w in c.words), 100)
        self.assertEqual(sum(bool(changed.intersection(c.words)) for c in cards), 81)
        # A word costs one printed gloss per message. A phrase note still
        # counts even when every individual word has been taught.
        for scope, totals in ((before, (1736, 236, 164)), (after, (1648, 246, 171))):
            sheets = [{w for w in c.words if scope[w] != "standard"} for c in cards]
            free = sum(not sheet and c.digest[:16] not in phrases for sheet, c in zip(sheets, cards, strict=True))
            self.assertEqual((sum(map(len, sheets)), sheets.count(set()), free), totals)

    def test_families_and_sound_length(self):
        occupied = self.protected.copy()
        for w, (group, *_) in standard.vocabulary(cozy=False).items():
            occupied.update(family(w, group))
        outside = self.trial.keys() - self.origins.keys()
        self.assertEqual(len(self.origins), 149)
        self.assertTrue(set(map(heard, self.origins)).isdisjoint(map(heard, occupied | outside)))
        self.assertTrue(set(map(heard, self.words)).isdisjoint(map(heard, self.protected)))
        self.assertEqual(len(set(map(heard, self.words))), len(self.words))
        self.assertTrue(all(w == heard(w) for w in self.words))
        # A property of this selection, using the consonant set from
        # HighDegree.seam. It does not measure a listener's preferences.
        for word in self.words:
            self.assertNotRegex(word, r"[пткбсв]{2}")
        profiles = defaultdict(set)
        for form, roots in self.origins.items():
            self.assertEqual(len(roots), 1, (form, roots))
            self.assertTrue(pud_sounds.spellable(form), form)
            profiles[heard(form)].add(form)
            if form != roots[0] and form in self.trial:
                self.assertEqual(self.origin(form), roots[0], form)
        degrees = {w: {w, re.sub("[аэиоу]", lambda m: m[0] * 2, w, count=1)}
                   for w, (g, *_) in self.words.items() if g == "Прилагательные"}
        self.assertEqual({k: fs for k, fs in profiles.items() if len(fs) > 1}, degrees)
        for root, readings in degrees.items():
            self.assertEqual(readings & self.new["words"].keys(), {root})

    def test_boundaries_and_short_forms(self):
        pool = self.protected.union(self.words)
        exact = {w: {(base, w.removeprefix(base))} for w, (_, _, _, base) in self.words.items()
                 if base}
        self.assertEqual(cuts(pool, self.words, loss=False), exact)
        reduced = cuts(pool, self.words, loss=True)
        self.assertEqual(set(reduced), set(exact))
        self.assertEqual(sum(map(len, reduced.values())), 116)
        for loss in (False, True):
            self.assertEqual(cuts(pool, self.protected, loss=loss),
                             cuts(self.protected, self.protected, loss=loss))
        # Glosses alone are not sufficient. For example, the word for
        # care can be understood as two existing words even at full length.
        self.assertNotIn("мэса", pool)
        self.assertIn(("мэс", "а"), cuts(pool, ["мэса"], loss=False)["мэса"])
        data = {"before": self.old["words"], "after": self.new["words"]}
        expected = {"losses": [], "accepted": 1218433, "phases": [], "groups": [], "degree": True}
        for script, result in ((SEAMS, expected), (EXTRA_SEAMS, [])):
            run = subprocess.run(["node", "-e", script], cwd=standard.ROOT, timeout=60, encoding="utf-8",
                                 input=json.dumps(data, ensure_ascii=False), capture_output=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(json.loads(run.stdout), result)

    def test_argument_order(self):
        positive = {
            "и бусэр мэватуам эн ламупо куа там.": [
                "Действующее лицо", "Сказуемое", "Прямое дополнение", "Источник", "Ориентир",
                "Направление", "Ориентир"],
            "мэватуам сэ бусэр эн тив куа там.": [
                "Объект действия", "Пассив", "Сказуемое", "Источник", "Ориентир", "Направление", "Ориентир"],
            "и та тэ а ли тэсэр лу бупат эт.": [
                "Действующее лицо", "Сказуемое", "Содержание", "Действующее лицо", "Отрицание действия",
                "Сказуемое", "Время сказуемого", "Прямое дополнение", "Рамка закончена"],
            "эмэн а бусэр мэватуам куа там?": [
                "Указатель вопроса", "Действующее лицо", "Сказуемое", "Прямое дополнение", "Направление", "Ориентир"],
            "эмкуа а бусэр мэватуам эн тив?": [
                "Указатель вопроса", "Действующее лицо", "Сказуемое", "Прямое дополнение", "Источник", "Ориентир"],
            "эмас а бусэр лу куа там?": [
                "Указатель вопроса", "Действующее лицо", "Сказуемое", "Время сказуемого", "Направление", "Ориентир"],
            "эмас а бусэр куа там?": [
                "Указатель вопроса", "Действующее лицо", "Сказуемое", "Направление", "Ориентир"],
        }
        for item in ["и тэсэр туку.", "и бусэр мэватуам.", "и лэпу мопу.", "и лэпу мопуам.",
                     "и лэпу кули.", "и лэпу кулиам."]:
            positive[item] = ["Действующее лицо", "Сказуемое", "Прямое дополнение"]
        for word in ("мэвату", "мэватуам"):
            positive[f"и бусэр лу {word} куа там."] = [
                "Действующее лицо", "Сказуемое", "Время сказуемого", "Прямое дополнение", "Направление", "Ориентир"]
        invalid = ["и бусэр.", "и тэсэр.", "и бусэр ин там.", "и ми тэ тэсэр эт.", "и бусэр куа там.",
                   "и тэсэр бупат куа там.", "и бусэр мэватуам куа там эн тив.", "и бусэр мэватуам ки.",
                   "эмкуа а бусэр мэватуам куа там?", "эмэн а бусэр мэватуам эн тив?", "и лэпу мопу ам."]
        results = readings([*positive, *invalid])
        for text, expected in positive.items():
            self.assertIsNotNone(results[text], text)
            kind, parts, _ = results[text]
            self.assertEqual(kind, "open" if text.endswith("?") else "statement")
            self.assertEqual(parts, [[role, i, i] for i, role in enumerate(expected)], text)
        for text in invalid:
            self.assertIsNone(results[text], text)

    def test_short_answers_keep_count_and_route(self):
        question = "эмас а бусэр лу куа там?"
        singular = "и бусэр лу мэвату куа там."
        plural = "и бусэр лу мэватуам куа там."
        cases = [(singular, "мэвату.", 12), (plural, "мэватуам.", 13)]
        for full, short, cost in cases:
            dialogs = [group("", S + question, Q + text) for text in (short, full)]
            for saved, (rows, reduced, total, actual, context) in zip((0, 7), run(dialogs), strict=True):
                self.assertEqual((total, actual, context), (cost + saved, saved, 0))
                self.assertEqual(rows[-1], ["ok", full, None])
                self.assertEqual(reduced.splitlines()[-1], Q + short)
        # Replacing the cargo is allowed, but changing the speaker, place
        # or time would silently lose information in a bare noun answer.
        changed = [plural.replace("там", "тив"), plural.replace(" лу ", " ло "),
                   "а " + plural[2:], plural.replace(" куа там", "")]
        tests = [group("", S + question, Q + text) for text in changed]
        for expected, (rows, reduced, *_) in zip(changed, run(tests), strict=True):
            self.assertEqual(rows[-1], ["ok", expected, None])
            self.assertEqual(reduced.splitlines()[-1], Q + expected)

    def test_lean_inventory(self):
        probe = """import Laiu.Cozy
open Laiu.Cozy
#eval entries.map (fun e => [e.word, e.group, e.base])
#eval productive
"""
        run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=standard.ROOT / "Lean",
                             input=probe, capture_output=True, encoding="utf-8", timeout=180)
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout[-1200:])
        result = run.stdout.strip()
        entries, end = json.JSONDecoder().raw_decode(result)
        self.assertEqual(entries, [[w, g, b] for w, (g, _, _, b) in self.words.items()])
        self.assertCountEqual(json.loads(result[end:]), self.origins)
        self.assertEqual(Counter(sum(ch in "аэиоу" for ch in w) for w in self.words), {2: 25, 3: 31, 4: 1})


if __name__ == "__main__":
    unittest.main()
