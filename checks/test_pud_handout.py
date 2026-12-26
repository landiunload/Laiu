from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import pud_handout as handout
import pud_laiu as pud


class BlindText(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cards = handout.current()

    def test_only_inputs_and_glosses(self):
        page = handout.render(self.cards)
        self.assertIn("В ‹…› стоит имя или обозначение", page)
        self.assertNotIn("Имена в ‹…› сохраняют исходное написание", page)
        raw = page.split('<script id="data" type="application/json">', 1)[1].split('</script>', 1)[0]
        data = json.loads(raw)
        self.assertEqual(set(data), {"items", "words"})
        self.assertEqual(len(data["items"]), 1000)
        self.assertEqual(data["items"], [[c.digest[:16], c.form] for c in sorted(self.cards, key=lambda c: c.digest)])
        self.assertEqual(set(data["words"]), {w for c in self.cards for w in c.words})
        self.assertTrue(all(data["words"].values()))
        self.assertNotIn("sent_id", page)
        with self.assertRaises(ValueError):
            handout.data(self.cards[:1] * 2)
        with self.assertRaises(ValueError):
            handout.data([])

    def test_replay_guidance(self):
        original = pud.build()
        cards = list((pud.revisions(original,pud.STANCE) | pud.revisions(original,pud.SCOPE)).values())
        self.assertEqual(sha256(handout.GUIDE.encode()).hexdigest(),
                         "7a916e102f27653cdd793d23b125a2a8c77a85105a898473164b9cdb0198aaaa")
        self.assertEqual(sha256(handout.glossary_text(cards).encode()).hexdigest(),
                         "aa484168a6a271a0b8e58cf1eef45fd8cb299ee92b7e6de0054bd9b1731a2fc0")

    def test_older_answers_are_bound_to_previous_text(self):
        source = pud.build()
        previous = {c.position: c for c, *_ in pud.latest_reviews(source, through=pud.BINDING)}
        active = {c.position: c for c in self.cards}
        self.assertEqual(handout.earlier(self.cards), [
            [previous[n].digest[:16], previous[n].form, active[n].digest[:16]]
            for n in (84, 260)])
        self.assertFalse(handout.earlier(list(previous.values())))
        self.assertFalse(handout.earlier([previous[84]]))

    def test_repair_handouts(self):
        previous = {c.sid: c for c, *_ in pud.latest_reviews(pud.build(), repair=False)}
        trial = list(pud.revisions(previous, pud.REPAIR).values())
        packs = [
            (lambda k: k <= 253 or k == 524, 227, 5501, "a39eb0d653f7170d5b57ca646a9f916336e14c944bb764c8f420e08bede1a772"),
            (lambda k: 257 <= k <= 573 and k not in (524, 527) or k == 750, 178, 4130,
             "1240d83525253b0bc9601a6079d568119d807cd9c41bf0dc87b2573fb3f77399"),
            (lambda k: k == 527 or k >= 622 and k != 750, 211, 5110,
             "d238ae1c8c4bae3efdc88ab553bc8c5bbc049f7bc0b01c82a01dde9db75ac624"),
        ]
        used = []
        for belongs, count, size, digest in packs:
            cards = [c for c in trial if belongs(c.position)]
            used.extend(c.sid for c in cards)
            sheet = handout.glossary_text(cards)
            self.assertEqual((len(cards), len(handout.meanings(cards)), len(sheet)), (17, count, size))
            self.assertEqual(sha256(sheet.encode()).hexdigest(), digest)
        self.assertCountEqual(used, [c.sid for c in trial])

    def test_season_control_is_not_a_second_vote(self):
        mixed = pud.CORPUS / "pud-focus-mixed.tsv"
        for source, digest in [
                (pud.FOCUS, "ddc4fc48a3397922b94b746865d9c326b84e7b58faeb85dab2a25a5ea334255d"),
                (pud.FOCUS_BACK, "565fb149df5db669a49eb1a8ccf7c50528785670aae9ed2fa4a70ecc0c2778de"),
                (mixed, "a03f4bf61851997b3f9c7ab93ebcf440fd0beff9631cc47d685dadc5d88d543d")]:
            self.assertEqual(sha256(source.read_text(encoding="utf-8").encode()).hexdigest(), digest)
        self.check_controls(mixed, pud.REPAIR, pud.FOCUS, [
            (93, 2307, "bf3780c979fad0794b302d8b060ce8cc5f7201ec8bca951e18323f51567a3193"),
            (98, 2419, "f062aadaaba977553a8f0798ce521a0122f2eade9f609f2dae6797cfd8be2ccf")])

    def test_purpose_and_quality(self):
        mixed = pud.CORPUS / "pud-binding-mixed.tsv"
        for source, digest in [
                (pud.BINDING, "7b413b2508fdbabc04871a8c8727a3c34929fc4b5ab9de404465edee7e74f870"),
                (pud.BINDING_BACK, "2e7d349ae107880eb498976b635135e82191736778f2fd119c564be379883380"),
                (mixed, "740a116c43513130807315e6c9076022aa9360cfb44d4db5407be003c0c1be7b")]:
            self.assertEqual(sha256(source.read_text(encoding="utf-8").encode()).hexdigest(), digest)
        self.check_controls(mixed, pud.FOCUS, pud.BINDING, [
            (44, 1127, "4a351ddb33ff8a030d88df1a441640aa492b76019c014be22c28f8d467887c34"),
            (53, 1250, "7bbee9ed7d8f3e6b11bb9cf270e374b9d276dd4e6bb208cb11cc641c4d41c4de")])

    def check_controls(self, mixed, through, forms, sheets):
        previous = {c.sid: c for c, *_ in pud.latest_reviews(pud.build(), through=through)}
        focus = pud.revisions(previous, forms)
        full = []
        terms, stock = pud.glossary(), pud.inventory()
        for sid, pos, code, form, _ in pud.read(mixed, "item position code form reading"):
            card = pud.card(int(pos), sid, form, terms, stock)
            self.assertEqual(card.digest[:16], code)
            full.append(card)
        primary = full[:len(focus)]
        self.assertEqual(primary, list(focus.values()))
        self.assertEqual([c.position for c in full[len(focus):]], list(range(1001, 1007)))
        for trial, (count, size, digest) in zip((primary, full), sheets, strict=True):
            sheet = handout.glossary_text(trial)
            self.assertEqual((len(handout.meanings(trial)), len(sheet)), (count, size))
            self.assertEqual(sha256(sheet.encode()).hexdigest(), digest)

    def test_partial_does_not_replace_complete_check(self):
        with TemporaryDirectory() as folder:
            answers = Path(folder) / "responses.tsv"
            header = "code\tform\treading\n"
            c = self.cards[0]
            line = f"{c.digest[:16]}\t{c.form}\tПересказ\n"
            answers.write_text(header + line, encoding="utf-8-sig")
            self.assertEqual(pud.collect(self.cards, answers, partial=True), [(c, "Пересказ")])
            cmd = [sys.executable, "-X", "utf8", pud.__file__, "--partial", answers]
            got = subprocess.run(cmd + ["--latest"], encoding="utf-8", capture_output=True, timeout=30, check=True)
            self.assertEqual(got.stdout.splitlines(), [
                pud.BACK_HEADER.replace(" ", "\t"),
                f"{c.sid}\t{c.digest[:16]}\t{c.digest}\tПересказ\t\t",
            ])
            self.assertNotEqual(subprocess.run(cmd, capture_output=True, timeout=30).returncode, 0)
            with self.assertRaises(ValueError):
                pud.collect(self.cards, answers)
            for value in ["— Не знаю", "🌿" * 2048, "я" * 4096]:
                answers.write_text(header + line.replace("Пересказ", value), encoding="utf-8")
                self.assertEqual(pud.collect(self.cards, answers, partial=True), [(c, value)])
            incompatible = [line.replace("Пересказ", value) for value in
                            [" ", "- Не знаю", "=1", "+0", "@слово", "два  пробела", "🌿" * 2049]]
            for bad in ["", line * 2, line.replace(c.form, "и ки."), *incompatible]:
                answers.write_text(header + bad, encoding="utf-8")
                with self.assertRaises(ValueError):
                    pud.collect(self.cards, answers, partial=True)


if __name__ == "__main__":
    unittest.main()
