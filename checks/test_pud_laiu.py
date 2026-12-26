import hashlib
from io import StringIO
from pathlib import Path
import tempfile
import unittest

import pud_laiu as pud


class Pilot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.terms = pud.glossary()
        cls.deck = pud.build()
        cls.pilot = list(cls.deck.values())[:20]

    def temp(self, text):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        path = Path(tmp.name) / "rows.tsv"
        path.write_text(text, encoding="utf-8")
        return path

    def test_archived_first_reading(self):
        rows = list(pud.reviews(self.deck))
        pilot = rows[:20]
        self.assertEqual([x[0] for x in pilot], self.pilot)
        self.assertEqual([c.position for c in self.pilot], list(pud.PILOT_POSITIONS))
        self.assertEqual([sum(r[2] == s for r in pilot) for s in ("ядро", "риск", "потеря")],
                         [11, 7, 2])
        archive = pud.REVIEWS.read_text(encoding="utf-8-sig").splitlines()[:21]
        digest = hashlib.sha256(("\n".join(archive) + "\n").encode()).hexdigest()
        self.assertEqual(digest, "8e3963fe678eba5a431e262c5eadfdef166ac28400148f3e065a87a4c3b66a05")

    def test_cost(self):
        self.assertEqual(sum(c.labels for c in self.pilot), 36)
        self.assertEqual(sum(c.beats for c in self.pilot), 673)
        self.assertEqual(sum(len(c.words) for c in self.pilot), 421)
        self.assertEqual(sum(pud.written_counts(c.form)["orthographic_codepoints_nonspace"]
                             for c in self.pilot), 1779)
        self.assertEqual(self.pilot[2].beats, 27)

    def test_invalid_or_stale(self):
        source = pud.FORMS.read_text(encoding="utf-8-sig")
        for a, b in [("51\t", "3\t"), ("n01001011", "n01022016"), ("мури", "мурипапа"),
                     ("‹USD›", "USD"), ("‹USD›", "‹подсказка›"), ("‹USD›", "‹USD"),
                     ("си ‹Obama›", "си‹Obama›"), ("тэ лэсу", "лэсу"), ("эт бу", "бу")]:
            with self.subTest(a=a, b=b), self.assertRaises(ValueError):
                pud.build(self.temp(source.replace(a, b, 1)))
        for deck in [pud.build(terms={**self.terms, "мури": "смена"}),
                     pud.build(self.temp(source.replace("ли сум", "сум", 1)))]:
            with self.assertRaisesRegex(ValueError, "новый пересказ"):
                list(pud.reviews(deck))
        for line in ("сум\tвладеть", "лэпу\tшагать", "тятя\tбуква"):
            with self.assertRaises(ValueError):
                pud.glossary(self.temp(pud.TERMS.read_text(encoding="utf-8") + line + "\n"))

    def test_position_and_id_match(self):
        fake = [{"sent_id": ""}] * 1000
        with self.assertRaisesRegex(ValueError, "Расхождение ID"):
            pud.build(aligned={k: fake for k in pud.LANGUAGE_ORDER})
        self.assertEqual(sorted(pud.ORDER), list(range(1, 1001)))
        self.assertEqual(pud.ORDER[20:23], (2, 3, 4))

    def test_hide_and_restore_codes(self):
        out = StringIO()
        cards = self.pilot[:2]
        pud.blind(cards, out)
        text = out.getvalue()
        self.assertNotIn(cards[0].sid, text)
        self.assertNotIn("ядро", text)
        self.assertNotIn("передача", text)
        filled = text.replace("\t\n", "\tОтвет\n")
        self.assertEqual(pud.collect(cards, self.temp(filled)), [(c, "Ответ") for c in cards])
        for bad in (text, filled.replace("ли сум", "сум"), filled + filled.splitlines()[1],
                    "\n".join(filled.splitlines()[:-1])):
            with self.assertRaises(ValueError):
                pud.collect(cards, self.temp(bad))

    def test_second_round(self):
        all_edits = pud.revisions(self.deck)
        changed = dict(list(all_edits.items())[:10])
        self.assertEqual({c.position for c in changed.values()},
                         {151, 251, 301, 401, 601, 651, 751, 801, 851, 901})
        old = [self.deck[sid] for sid in changed]
        self.assertEqual(sum(c.beats for c in old), 274)
        self.assertEqual(sum(c.beats for c in changed.values()), 302)
        self.assertFalse(any("вэну" in c.words for c in (self.deck | all_edits).values()))
        rows = list(pud.reviews(all_edits, pud.RETEST, require_all=True))[:10]
        self.assertEqual({c.sid for c, *_ in rows}, set(changed))
        self.assertEqual(sum(result == "ядро" for _, _, result, _ in rows), 7)
        rows.extend(r for r in pud.reviews(self.deck) if 2 <= r[0].position <= 10)
        readings = [(c.digest, text) for c, text, *_ in rows]
        turns = pud.read(pud.CORPUS / "dialogue-retest.tsv", "turn code form reading note")
        for (turn, code, form, reading, _), expected in zip(
                turns, "002А 010А 027А 060Б 076А 089Б".split(), strict=True):
            self.assertEqual(turn, expected)
            item = pud.card(int(turn[:3]), "dialog", form, self.terms, pud.inventory())
            self.assertEqual(item.digest[:16], code)
            readings.append((item.digest, reading))
        snapshot = "\n".join(f"{key}|{text}" for key, text in sorted(readings))
        self.assertEqual(len(readings), 25)
        self.assertEqual(hashlib.sha256(snapshot.encode()).hexdigest(),
                         "ba55bc32b2d0f319e851d7eac637012643424654dc71abd0f415135285e6a047")

    def test_cause_scope_and_continuation_retest(self):
        edited = pud.revisions(self.deck)
        followup = list(pud.reviews(edited, pud.RETEST, require_all=True))[15:30]
        self.assertEqual([x.position for x, *_ in followup],
                         [117,156,234,262,264,265,266,268,342,350,355,362,387,409,426])
        self.assertEqual(sum(self.deck[x.sid].beats for x, *_ in followup), 534)
        self.assertEqual(sum(x.beats for x, *_ in followup), 574)
        self.assertEqual([x.position for x, _, score, _ in followup if score == "ядро"],
                         [156,266,268,342,387,426])
        self.assertEqual([x.position for x, _, score, _ in followup if score == "потеря"], [264])
        text = "\n".join(pud.RETEST.read_text(encoding="utf-8-sig").splitlines()[16:31]) + "\n"
        self.assertEqual(hashlib.sha256(text.encode()).hexdigest(),
                         "9f9c77c1c4aa35d375d7b508f8133937152b2078ed18efa253d166b67bfeb54d")

    def test_region_duration_and_relation_retest(self):
        edited = pud.revisions(self.deck)
        followup = list(pud.reviews(edited, pud.RETEST, require_all=True))[30:45]
        self.assertEqual([x.position for x, *_ in followup],
                         [444, 471, 524, 555, 587, 589, 603, 620, 775, 777, 797, 819, 864, 912, 936])
        self.assertEqual(sum(self.deck[x.sid].beats for x, *_ in followup), 498)
        self.assertEqual(sum(x.beats for x, *_ in followup), 545)
        self.assertEqual([x.position for x, _, score, _ in followup if score == "ядро"],
                         [471, 587, 589, 603, 620, 797, 864, 936])
        self.assertEqual([x.position for x, _, score, _ in followup if score == "потеря"], [775])
        for item, *_ in followup:
            if item.position in {524, 555, 819}:
                self.assertEqual(item.form, self.deck[item.sid].form.replace("толэр", "толус"))
            if item.position == 936:
                frame, subject = self.deck[item.sid].form.split(" тиа ри ло ")
                self.assertEqual(item.form, frame + " ит кати " + subject[:-1] + " тиа ри ло.")
        text = "\n".join(pud.RETEST.read_text(encoding="utf-8-sig").splitlines()[31:46]) + "\n"
        self.assertEqual(hashlib.sha256(text.encode()).hexdigest(),
                         "e9012133d67ebc86a3039d236325bfacdd33e1e710b87c9a9eef053962493d1e")

    def test_currency_and_bound_retest(self):
        edited = pud.revisions(self.deck)
        followup = list(pud.reviews(edited, pud.RETEST, require_all=True))[10:15]
        self.assertEqual([x.position for x, *_ in followup], [7, 13, 51, 56, 76])
        self.assertEqual([x.beats for x, *_ in followup], [17, 41, 40, 103, 26])
        for item, *_ in followup[:3]:
            original = self.deck[item.sid].form
            self.assertIn("‹USD›", original)
            self.assertEqual(item.form, original.replace("‹USD›", "‹Dollar›"))
        self.assertFalse(any("‹USD›" in x.form for x in (self.deck | edited).values()))
        archive = pud.RETEST.read_text(encoding="utf-8-sig").splitlines()
        text = "\n".join(archive[11:16]) + "\n"
        self.assertEqual(hashlib.sha256(text.encode()).hexdigest(),
                         "663364765937533b05847b2d16d75f1400d9765fcbe9e65e815d7e9d8ba35316")

    def test_complete_first_pass(self):
        from collections import Counter

        answers = list(pud.reviews(self.deck, require_all=True))
        self.assertEqual(len(answers), 1000)
        self.assertEqual({card.position for card, *_ in answers}, set(range(1, 1001)))
        self.assertEqual(Counter(row[2] for row in answers),
                         {"ядро": 530, "риск": 374, "потеря": 96})
        self.assertEqual(sum(len(c.words) for c in self.deck.values()), 22153)
        self.assertEqual(sum(c.beats for c in self.deck.values()), 35761)
        self.assertEqual(sum(c.labels for c in self.deck.values()), 1550)

    def test_sequential_readbacks(self):
        # Append a block only after the independent readings are in.
        archive = pud.REVIEWS.read_text(encoding="utf-8-sig").splitlines()
        answers = list(pud.reviews(self.deck, require_all=True))
        self.assertEqual(list(self.deck.values()), [r[0] for r in answers])
        start = 29
        for size, beats, labels, expected in [
            (10, 336, 9, "6b522b285c60ed817612864685de022c7d8ddac5e63f82837e9b9fbc29dbd934"),
            (10, 378, 13, "226c6138dcd653557bf4c5e7bb1a838e9cab0c20432143c094e39f63f4e0ef00"),
            (10, 302, 14, "c1a1750ed640d41a4824f932276ffe90e3d9e8de9c6345fbfeabf34a13fe09c3"),
            (20, 855, 26, "c37dd3741ae002d3c31246d95b543f14032f807311d027ff2be7d1231c9ee91b"),
            (20, 614, 27, "74c05211719a3324f22384872ec6f375237744c2323ceb2e9f22b6abd981698d"),
            (40, 1830, 62, "6f6510bb8391f83898e40c62b517d6ebb3585d9f22c58f088beadbb67202cb1c"),
            (40, 1483, 45, "733f38fa10ad5d8c38b32113ace6965005b42d6f36e31cf89fd9fd50b2d2c210"),
            (45, 1345, 36, "6dad3fcd574e37c074e0e64a00fdc9aab186a88790b7700973313013ab297bef"),
            (45, 1320, 40, "7d30dbbf4c2b8faf4aabf646f0a3d7c17bce6a8109dbd8379b51a4fcfe3709a0"),
            (45, 1436, 41, "1c34653613a50acb8e08560a23b1eafd8e41e81a237b821958e9a4da32fc4998"),
            (45, 1317, 51, "48e798d8279c6d22c7dffe597c3fc2768892cfebb6e30d1fca02ef2746b03606"),
            (45, 1407, 84, "21f07bef222333cc872117d57a7bba5346a0631801dd75692a07ea81d545124f"),
            (45, 1679, 106, "c0d700d51cbd6a44adaaca117a835264f307e76dbb45b95e0d2894568ef6ed07"),
            (45, 1439, 61, "4b8ec39a9d2bb9dddbffe74a6a9df7c543decac3e8fc9f311ba2027e034585a7"),
            (45, 1835, 102, "4d508121afcda6c93848201ade5801c0910be8d892645314ac5a7e64070a6c40"),
            (45, 1877, 64, "e66fa20137ee10bb4d606ea865899c70f5c33446a00a67cf49fae88a398e67a9"),
            (45, 1687, 86, "b3d715af55200687446cab65f959c1cf0ce30bc8fd4ebd33480b0d9a9fbac24c"),
            (45, 1876, 80, "5e6aea798d6b32a5bb2a473425425ba30c47c33a42d67d789c30d7e12cda0bb8"),
            (45, 1796, 114, "8b6a6bedfff53b73ec7526b5ad2ee0ff300210d85efd858190ed7eb6327e58ef"),
            (45, 1761, 97, "bc18bc568f9cc57800fa6a99375af1bd4108c13ef86e299797d97e3984339814"),
            (45, 1455, 55, "13e2c84e110f04ed2f7e481b329a1aff1023602946a7d89981684abcce55c3e4"),
            (45, 1492, 69, "09f5b3a464fd6129528ff64d18f60668801c38dab9c5f56552f8bdb4323ecbcf"),
            (45, 1448, 41, "b4b14f75c2c38779298ca7aeb57313811dbe3359640a71bf74d75412f6d9d736"),
            (45, 1496, 69, "b2e2e1753c2d0cba34169b06b080101308c53632bba1281cb0fed383abd6b6dc"),
            (45, 1834, 82, "a5fcb04ca09fc75d5db6dd22c2f5b8624ca438aeee90d299d2d16eee5804d8f6"),
            (11, 535, 29, "20d4069d216bb43be96770884bd864682aea4a1a5f2ad939b1b1342c0a378dd2"),
        ]:
            end = start + size
            rows = answers[start:end]
            self.assertEqual(tuple(r[0].position for r in rows), pud.ORDER[start:end])
            self.assertEqual(sum(r[0].beats for r in rows), beats)
            self.assertEqual(sum(r[0].labels for r in rows), labels)
            text = "\n".join(archive[start+1:end+1]) + "\n"
            self.assertEqual(hashlib.sha256(text.encode()).hexdigest(), expected)
            start = end
        self.assertEqual(start, len(answers))

    def test_ability_must_not_sound_like_negation(self):
        from expression_persons import _profile
        form = self.deck["n01005024"].form
        self.assertIn("лип лэ пум", form)
        negative = form.replace("лип лэ", "ли")
        self.assertEqual(_profile(form.replace("лип лэ", "лип")), _profile(negative))
        self.assertNotEqual(_profile(form), _profile(negative))

    def test_changed_card_invalidates_old_answer(self):
        initial = pud.EDITS.read_text(encoding="utf-8-sig")
        for bad in (initial + initial.splitlines()[1],
                    initial.replace("вэри", "вэну"), initial.replace("n01063011", "n01001011")):
            with self.assertRaises(ValueError):
                pud.revisions(self.deck, self.temp(bad))
        changed = pud.revisions(self.deck, self.temp(initial.replace("ирам", "ир", 1)))
        with self.assertRaisesRegex(ValueError, "новый пересказ"):
            list(pud.reviews(changed, pud.RETEST, require_all=True))
