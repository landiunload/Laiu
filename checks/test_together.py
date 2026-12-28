"""Verify the spoken vocabulary of shared experiences, storytelling and work."""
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
from test_friendly import SEAMS
from test_nested_quantities import readings


def inventory(**options):
    source = standard.atlas(**options).decode().removeprefix("window.LAIU = ").strip().removesuffix(";")
    return json.loads(source)


class TogetherTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.together()
        cls.old = inventory(together=False)
        cls.new = inventory(discovery=False)
        cls.protected = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        cls.trial = trial_lexicon.build()["entries"]
        cls.origins = defaultdict(list)
        for word, (group, _, _, base) in cls.words.items():
            if not base:
                for form in family(word, group):
                    cls.origins[form].append(word)

    def test_slices(self):
        self.assertEqual(len(self.words), 100)
        self.assertEqual(len(self.new["words"]), 1622)
        self.assertEqual(standard.vocabulary(discovery=False), standard.vocabulary(together=False) | self.words)
        for key in ("words", "en"):
            self.assertEqual(self.new[key].keys() - self.old[key].keys(), self.words.keys())
            self.assertEqual({w: d for w, d in self.new[key].items() if w not in self.words}, self.old[key])
        for stop, count in (("extended", 859), ("practical", 959), ("friendly", 1059),
                            ("company", 1122), ("moments", 1179), ("living", 1254), ("daily", 1344),
                            ("scenes", 1425), ("together", 1522)):
            self.assertEqual(len(inventory(**{stop: False})["words"]), count)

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
                self.assertEqual(case.get("root", ""), base)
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
                    suffix = f" ({base} + {op})"
                    self.assertTrue(ru.endswith(suffix))
                self.assertEqual(english[ru], en + suffix)
            known.add(w)

    def test_independent_reading(self):
        cards, phrases = precision.prepare()
        glossary = pud_handout.meanings(cards)
        before = standard.reading_scope(glossary, together=False)
        after = standard.reading_scope(glossary, discovery=False)
        changed = {w for w in glossary if before[w] != after[w]}
        self.assertEqual(changed, self.words.keys())
        for w in changed:
            self.assertEqual((before[w], after[w]), ("local", "standard"), w)
            self.assertEqual(glossary[w], self.words[w][1])
        self.assertEqual(sum(w in changed for c in cards for w in c.words), 205)
        self.assertEqual(sum(bool(changed.intersection(c.words)) for c in cards), 167)
        # A word costs one printed gloss per message. A phrase note still
        # counts even when every individual word has been taught.
        for scope, totals in ((before, (2286, 195, 135)), (after, (2095, 205, 141))):
            sheets = [{w for w in c.words if scope[w] != "standard"} for c in cards]
            free = sum(not sheet and c.digest[:16] not in phrases for sheet, c in zip(sheets, cards, strict=True))
            self.assertEqual((sum(map(len, sheets)), sheets.count(set()), free), totals)

    def test_families_and_sound_length(self):
        occupied = self.protected.copy()
        for w, (group, *_) in standard.vocabulary(together=False).items():
            occupied.update(family(w, group))
        outside = self.trial.keys() - self.origins.keys()
        self.assertEqual(len(self.origins), 335)
        self.assertTrue(set(map(heard, self.origins)).isdisjoint(map(heard, occupied | outside)))
        self.assertTrue(set(map(heard, self.words)).isdisjoint(map(heard, self.protected)))
        self.assertEqual(len(set(map(heard, self.words))), len(self.words))
        self.assertTrue(all(w == heard(w) for w in self.words))
        self.assertNotIn("тукиннум", self.new["words"])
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
                self.assertEqual(self.trial[form].get("root"), roots[0], form)
        degrees = {w: {w, re.sub("[аэиоу]", lambda m: m[0] * 2, w, count=1)}
                   for w, (g, *_) in self.words.items() if g == "Прилагательные"}
        degrees["бусу"].add("бусуу")
        self.assertEqual({k: fs for k, fs in profiles.items() if len(fs) > 1}, degrees)
        for root, readings in degrees.items():
            self.assertEqual(readings & self.new["words"].keys(), {root})

    def test_boundaries_and_short_forms(self):
        pool = self.protected.union(self.words)
        exact = {w: {(base, w.removeprefix(base))} for w, (_, _, _, base) in self.words.items()
                 if base and not w.endswith("ум")}
        self.assertEqual(cuts(pool, self.words, loss=False), exact)
        reduced = cuts(pool, self.words, loss=True)
        self.assertEqual(set(reduced), set(exact) | {"тукинум"})
        self.assertEqual(reduced["тукинум"], {("тукин", "нум")})
        self.assertEqual(sum(map(len, reduced.values())), 228)
        for loss in (False, True):
            self.assertEqual(cuts(pool, self.protected, loss=loss),
                             cuts(self.protected, self.protected, loss=loss))
        # A frequent adjective would give an existing form a new split.
        self.assertIn(("ми", "тэвэ"), cuts(pool | {"тэвэ"}, ["митэвэ"], loss=False)["митэвэ"])
        # A weekday would sound like «wait for him» without a boundary.
        self.assertIn(("тун", "у"), cuts(pool, ["туну"], loss=False)["туну"])
        self.assertNotIn("туну", pool)
        data = {"before": self.old["words"], "after": self.new["words"]}
        expected = {"losses": [], "accepted": 808793, "phases": [], "groups": [], "degree": True}
        for script, result in ((SEAMS, expected), (EXTRA_SEAMS, [])):
            run = subprocess.run(["node", "-e", script], cwd=standard.ROOT, timeout=60, encoding="utf-8",
                                 input=json.dumps(data, ensure_ascii=False), capture_output=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(json.loads(run.stdout), result)

    def test_argument_order(self):
        positive = {
            "там вэпо нувэ.": ["Действующее лицо", "Сказуемое", "Прямое дополнение"],
            "и та тэ а ли лирок лу тукэра куа пибом эт.": [
                "Действующее лицо", "Сказуемое", "Содержание", "Действующее лицо", "Отрицание действия",
                "Сказуемое", "Время сказуемого", "Прямое дополнение", "К чему подключают",
                "Ориентир", "Рамка закончена"],
            "то пэсон тэ а роки лу эт.": [
                "Действующее лицо", "Сказуемое", "Содержание", "Действующее лицо", "Сказуемое",
                "Время сказуемого", "Рамка закончена"],
        }
        invalid = ["там вэпо.", "там вэпо куа нувэ.", "нупо нумок мон.",
                   "и ми тэ лирок тукэра эт.", "и та тэ а рупэс вэс эт.", "и тэ рупэс на мэки эт тапорэ."]
        for verb, role, a, b in [("рупэс", "Замена", "вэс", "пулэ"), ("лирок", "К чему подключают", "тукэра", "пибом")]:
            for direct, target in ((a, b), (b, a)):
                positive[f"и {verb} {direct} куа {target}."] = [
                    "Действующее лицо", "Сказуемое", "Прямое дополнение", role, "Ориентир"]
                positive[f"{direct} сэ {verb} куа {target}."] = [
                    "Объект действия", "Пассив", "Сказуемое", role, "Ориентир"]
                invalid.extend([f"и {verb} {direct}.", f"{direct} сэ {verb}.", f"и {verb} куа {target}.",
                                f"и {verb} {direct} куа.", f"и {verb} {direct} эн {target}."])
        results = readings([*positive, *invalid])
        for text, expected in positive.items():
            kind, parts, _ = results[text]
            self.assertEqual(kind, "statement")
            self.assertEqual(parts, [[role, i, i] for i, role in enumerate(expected)], text)
        for text in invalid:
            self.assertIsNone(results[text], text)

    def test_lean_inventory(self):
        probe = """import Laiu.Together
open Laiu.Together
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
        self.assertEqual(Counter(sum(ch in "аэиоу" for ch in w) for w in self.words), {2: 45, 3: 50, 4: 5})


if __name__ == "__main__":
    unittest.main()
