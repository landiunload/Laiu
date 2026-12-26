import unittest
import pud_laiu

import pud_sounds as audit
from expression_persons import _profile


class Profiles(unittest.TestCase):
    def test_latest_uses_all_reviewed_revisions(self):
        data = audit.audit(full=True, latest=True)
        deck = [c for c, *_ in pud_laiu.latest_reviews(pud_laiu.build())]
        self.assertEqual(len(deck), 1000)
        words = set(audit.glossary())
        self.assertEqual(set(data["unused"]), words.difference(*(c.words for c in deck)))
        edges = [(c.position, a, b) for c in deck for run in audit.groups(c.form)
                 for a, b in zip(run, run[1:]) if a in words or b in words]
        for key in ("intact", "loss"):
            self.assertEqual(data[key]["checked"], len(edges))
            self.assertEqual(data[key]["shared"], [(i, a, b) for i, a, b in edges if a[-1] == b[0]])
            self.assertTrue({(i, a, b) for i, a, b, _ in data[key]["recut"]} <= set(edges))
        with self.assertRaises(ValueError):
            audit.audit(latest=True)

    def test_loss_across_boundary(self):
        lex = audit.index({"ар", "ри", "и", "им"}, _profile)
        self.assertIn(("ар", "ри"), audit.cuts("ари", lex, True))
        self.assertIn(("ри", "им"), audit.cuts("рим", lex, True))
        self.assertNotIn(("ар", "ри"), audit.cuts("ари", lex, False))
        self.assertNotIn(("и", "им"), audit.cuts("им", lex, True))

    def test_boundaries(self):
        form = "и ли тэ ‹USA› ми. ми, тэ а эт «то»."
        self.assertEqual(list(audit.groups(form)),
                         [["и", "ли", "тэ"], ["ми"], ["ми"], ["тэ", "а", "эт"], ["то"]])

    def test_one_edit(self):
        words = {"ри", "ар", "ир", "и", "ири", "рии", "рими", "рим"}
        self.assertEqual(audit.neighbours("ри", words), {"и", "ири", "рии", "рим"})

    def test_phonology(self):
        for word in ("а", "ааа", "ил", "вэмаурам", "арри"):
            self.assertTrue(audit.spellable(word))
        for word in ("", "р", "аиооуя", "мми", "ииии", "арр", "аррри"):
            self.assertFalse(audit.spellable(word))

    def test_three_words_and_overlap(self):
        words = {"ри", "и", "имэ", "эл"}
        lex = audit.index(words, _profile)
        path = audit.segmentation("римэл", lex, True)
        self.assertEqual(path, ("ри", "имэ", "эл"))
        self.assertIsNone(audit.segmentation("римэл", audit.index(words, str), False))
        self.assertIsNone(audit.segmentation("ри", lex, True))


class Pilot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = audit.audit()

    def test_families_and_reuse(self):
        d = self.data
        self.assertEqual((d["cards"], d["terms"], len(d["unused"])), (20, 144, 10))
        self.assertEqual(d["sources"], {"Атлас": 830, "TALK": 66, "Стол": 29,
                                        "Врач": 29, "EXPR": 12, "OWN": 2})
        self.assertEqual(d["exact"], {
            "Атлас": ["коасам", "мури"],
            "TALK": ["вэну", "лан", "пумур", "пур", "рэв", "тум"],
            "Стол": [], "Врач": ["вэмаурам", "лэсу", "сивэри"],
            "EXPR": ["вэри", "тэпо"], "OWN": ["сулсии"],
        })
        self.assertIn("вэн" + "у", audit.vocabularies()["TALK"])
        self.assertEqual(audit.glossary()["вэну"], "возраст")
        self.assertEqual(len(audit.avoided()), 16)
        for field in ("shape", "avoided", "windows"):
            self.assertEqual(d[field], [])

    def test_duration_and_reverse_cut(self):
        clean, lost = self.data["intact"], self.data["loss"]
        self.assertEqual(clean["pairs"], [])
        self.assertEqual(lost["pairs"], [("лоосу", "лосу"), ("лусу", "луусу")])
        self.assertEqual(clean["opened"], {"отовэ": ("о", "товэ")})
        self.assertEqual(lost["opened"], {})
        self.assertEqual(clean["before"]["сивэри"], ("си", "вэри"))
        self.assertIn((201, "тэ", "пури", ["тэпу ри"]), clean["recut"])
        self.assertIn((701, "то", "мэсуту", ["том мэсуту"]), lost["recut"])

    def test_witnesses_are_reversible(self):
        pools = set().union(*audit.vocabularies().values())
        terms = set(list(audit.glossary())[:audit.PILOT_TERMS])
        for mode, norm, counts in [("intact", str, (29, 7, 15)), ("loss", _profile, (66, 5, 30))]:
            section = self.data[mode]
            self.assertEqual((section["checked"], len(section["shared"])), (223, 6))
            self.assertEqual(tuple(len(section[k]) for k in ("before", "after_only", "recut")), counts)
            for key in ("before", "after_only", "opened"):
                for w, path in section[key].items():
                    self.assertGreaterEqual(len(path), 2)
                    self.assertEqual(norm(w), norm("".join(path)))
                    self.assertLessEqual(set(path), pools | terms)
                    self.assertEqual(set(path) <= pools, key == "before")
            for _, a, b, others in section["recut"]:
                for other in others:
                    self.assertEqual(norm(a+b), norm(other.replace(" ", "")))
                    self.assertNotEqual((norm(a), norm(b)), tuple(map(norm, other.split())))

    def test_near(self):
        near = self.data["near"]
        self.assertEqual({k: len(v) for k, v in near.items()}, {
            "Атлас": 72, "TALK": 30, "Стол": 14, "Врач": 17, "EXPR": 25, "OWN": 0, "PUD": 123,
        })
        self.assertIn("мэло", near["Атлас"]["вэло"])
        self.assertIn("тэпу", near["EXPR"]["тэпо"])
        self.assertIn("туно", near["PUD"]["туну"])

    def test_role_endings_when_candidates_are_added(self):
        extra = {"ливэ", "лэвэ", "пэвэ", "тэвэ"}
        clean = audit.probe(extra, [], audit.vocabularies(), False)
        self.assertEqual(clean["opened"]["милэвэ"], ("ми", "лэвэ"))
        self.assertEqual(clean["opened"]["липэвэ"], ("ли", "пэвэ"))
        self.assertEqual(clean["opened"]["митэвэ"], ("ми", "тэвэ"))
        self.assertEqual(clean["opened"]["икиливэ"], ("ики", "ливэ"))

    def test_existing_alternatives(self):
        known = audit.vocabularies()["Атлас"] | audit.vocabularies()["EXPR"]
        for trial, other, cost in [("мику", "вииу", (3, 4)), ("лумэ", "кити ир", (3, 6)),
                                   ("вэло", "нэо вэри", (4, 7)), ("пэту", "пиив", (2, 4)),
                                   ("кулиам", "лисиурам", (4, 8))]:
            self.assertIn(trial, audit.glossary())
            self.assertLessEqual(set(other.split()), known)
            self.assertEqual((sum(c in audit.VOWELS for c in other), len(other.replace(" ", ""))), cost)


if __name__ == "__main__":
    unittest.main()
