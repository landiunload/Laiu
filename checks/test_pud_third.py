"""Third renderings keep the first two trials addressable by their original digests."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import pud_laiu as pud


FORMS = pud.CORPUS / "pud-third.tsv"
BACK = pud.CORPUS / "pud-back-third.tsv"
CONTRAST = pud.CORPUS / "pud-contrast.tsv"
FOLLOW_UP = pud.CORPUS / "pud-back-contrast.tsv"
POLARITY = pud.CORPUS / "pud-polarity.tsv"


class ThirdTrial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.first = pud.build()
        cls.second = pud.revisions(cls.first)
        cls.third = pud.revisions(cls.second, FORMS)
        cls.contrast = pud.revisions(cls.first, CONTRAST)
        cls.stance = pud.revisions(cls.first, pud.STANCE)
        cls.scope = pud.revisions(cls.first, pud.SCOPE)
        cls.perspective = cls.stance | cls.scope

    def test_perspective(self):
        trial = self.perspective
        self.assertEqual([c.position for c in self.stance.values()], [66, 86, 171, 208, 479, 527])
        self.assertEqual([c.position for c in self.scope.values()], [98, 113, 186, 193, 206, 420, 481, 810])
        self.assertEqual(len(trial), 14)
        self.assertTrue(trial.keys().isdisjoint(self.second | self.contrast))
        original = {c.sid: status for c, _, status, _ in pud.reviews(self.first)}
        self.assertEqual({original[sid] for sid in trial}, {"потеря"})
        for sid, c in trial.items():
            self.assertEqual(pud.tokenize(c.form)[1], pud.tokenize(self.first[sid].form)[1])
        with self.assertRaises(ValueError):
            list(pud.reviews(self.first, pud.PERSPECTIVE_BACK))
        for sid, code, digest, *_ in pud.read(pud.PERSPECTIVE_BACK, pud.BACK_HEADER):
            self.assertEqual((code, digest), (trial[sid].digest[:16], trial[sid].digest))
        for deck, totals in [(self.first,(588,16,365,1784)),(trial,(604,16,379,1848))]:
            rows = [deck[sid] for sid in trial]
            self.assertEqual((sum(c.beats for c in rows), sum(c.labels for c in rows),
                              sum(len(c.words) for c in rows), sum(len(c.form) for c in rows)), totals)
        self.assertEqual(len(set(w for c in trial.values() for w in c.words)), 184)
        lost = [c.position for c, _, code, _ in pud.reviews(trial, pud.PERSPECTIVE_BACK) if code == "потеря"]
        self.assertEqual(lost, [810])

    def test_ten_additional_losses(self):
        trial = self.contrast
        self.assertEqual([c.position for c in trial.values()], [118, 180, 333, 655, 750, 757, 793, 796, 913, 987])
        self.assertTrue(trial.keys().isdisjoint(self.second))
        original = {c.sid: status for c, _, status, _ in pud.reviews(self.first)}
        self.assertEqual({original[sid] for sid in trial}, {"потеря"})
        with self.assertRaises(ValueError):
            list(pud.reviews(self.first, FOLLOW_UP))
        for sid, code, digest, *_ in pud.read(FOLLOW_UP, pud.BACK_HEADER):
            self.assertEqual(code, digest[:16])
            self.assertEqual(digest, trial[sid].digest)
        for deck, totals in [(self.first, (398, 18, 246, 1302)), (trial, (470, 20, 293, 1532))]:
            rows = [deck[sid] for sid in trial]
            self.assertEqual((sum(c.beats for c in rows), sum(c.labels for c in rows),
                              sum(len(c.words) for c in rows), sum(len(c.form) for c in rows)), totals)
        lost = [c.position for c, _, status, _ in pud.reviews(trial, FOLLOW_UP) if status == "потеря"]
        self.assertEqual(lost, [750])

    def test_independent_polarity_readings(self):
        # Pin the reviewed prose. No attempt to infer polarity from Russian substrings.
        self.assertEqual(sha256(POLARITY.read_text(encoding="utf-8").encode()).hexdigest(),
                         "51828dbca9ffa5e24fe68ff8be4f9541f0c149c8f5583d355e810fd5a6d88ad7")
        deck = self.first | self.contrast
        terms, stock = pud.glossary(), pud.inventory()
        header = "sent_id sentence whole_digest fragment_digest whole_reading fragment_reading whole_sign fragment_sign"
        full, isolated = [], []
        for sid, n, whole, part, reading, single, a, b in pud.read(POLARITY, header):
            c = deck[sid]
            self.assertEqual(whole, c.digest)
            self.assertEqual(int(n), 3 if c.position == 750 else 2)
            text = c.form.split(". ")[int(n) - 1].removesuffix(".") + "."
            excerpt = pud.card(c.position, sid, text, terms, stock)
            self.assertEqual(part, excerpt.digest)
            self.assertNotEqual(reading, single)
            expected = "отрицание" if "ли" in excerpt.words else "утверждение"
            self.assertEqual((a, b), (expected, expected))
            full.append(c)
            isolated.append(excerpt)
        self.assertEqual([c.position for c in full], [750, 176, 872, 948, 401, 13, 134, 219])
        for rows, cost in [(full, (426, 17, 1354, 131)), (isolated, (158, 2, 461, 68))]:
            self.assertEqual((sum(c.beats for c in rows), sum(c.labels for c in rows),
                              sum(len(c.form) for c in rows), len(set().union(*(c.words for c in rows)))), cost)

    def test_no_skipped_versions(self):
        self.assertEqual([c.position for c in self.third.values()], [264, 524, 555, 775, 819, 912])
        with self.assertRaises(ValueError):
            pud.revisions(self.first, FORMS)
        with self.assertRaises(ValueError):
            list(pud.reviews(self.second, BACK))
        for sid, code, digest, *_ in pud.read(BACK, pud.BACK_HEADER):
            self.assertEqual(code, digest[:16])
            self.assertEqual(digest, self.third[sid].digest)
            self.assertEqual(len({d[sid].digest for d in [self.first, self.second, self.third]}), 3)

    def test_cost_and_external_titling(self):
        for deck, totals in zip((self.first, self.second, self.third),
                                [(258, 5, 156, 745), (266, 5, 162, 768), (350, 7, 217, 1020)], strict=True):
            rows = [deck[sid] for sid in self.third]
            self.assertEqual((sum(c.beats for c in rows), sum(c.labels for c in rows),
                              sum(len(c.words) for c in rows), sum(len(c.form) for c in rows)), totals)
        for sid, c in self.third.items():
            self.assertEqual(c.labels - self.second[sid].labels, 2 if c.position == 912 else 0)

    def test_whole_deck_for_retesting(self):
        answers = pud.latest_reviews(self.first, perspective=False)
        cards = [c for c, *_ in answers]
        self.assertEqual(cards, list((self.first | self.second | self.third | self.contrast).values()))
        self.assertEqual(sum(c.digest != self.first[c.sid].digest for c in cards), 55)
        self.assertEqual(Counter(r[2] for r in answers), {"ядро":556, "риск":382, "потеря":62})
        self.assertEqual((sum(c.beats for c in cards), sum(c.labels for c in cards),
                          sum(len(c.words) for c in cards)), (36041, 1558, 22337))

        answers = pud.latest_reviews(self.first, repair=False)
        cards = [c for c, *_ in answers]
        self.assertEqual(cards, list((self.first | self.second | self.third | self.contrast | self.perspective).values()))
        self.assertEqual(sum(c.digest != self.first[c.sid].digest for c in cards), 69)
        self.assertEqual(Counter(r[2] for r in answers), {"ядро":564, "риск":387, "потеря":49})
        self.assertEqual((sum(c.beats for c in cards), sum(c.labels for c in cards),
                          sum(len(c.words) for c in cards)), (36057, 1558, 22351))

        updated = pud.revisions({c.sid:c for c in cards}, pud.REPAIR)
        self.assertEqual(len(updated), 51)
        self.assertEqual({c.position for c in updated.values()},
                         {c.position for c, _, code, _ in answers if code == "потеря"} | {524,527})
        with self.assertRaises(ValueError):
            pud.revisions(self.first, pud.REPAIR)
        for sid, c in updated.items():
            self.assertEqual(set(pud.tokenize(c.form)[1]), set(pud.tokenize(self.first[sid].form)[1]))
        revised = pud.latest_reviews(self.first, through=pud.REPAIR)
        expected = {c.sid:c for c in cards} | updated
        cards = [c for c, *_ in revised]
        self.assertEqual(cards, list(expected.values()))
        self.assertEqual(sum(c.digest != self.first[c.sid].digest for c in cards), 116)
        self.assertEqual(Counter(r[2] for r in revised), {"ядро": 585, "риск": 409, "потеря": 6})
        self.assertEqual([c.position for c, _, code, _ in revised if code == "потеря"],
                         [253, 302, 344, 671, 715, 738])
        self.assertEqual((sum(c.beats for c in cards), sum(c.labels for c in cards),
                          sum(len(c.words) for c in cards)), (36307, 1562, 22520))
        self.assertEqual(sha256(pud.REPAIR.read_text(encoding="utf-8").encode()).hexdigest(),
                         "0f5967eac8d305cab4ae8c35762fc2ccbcf007ee1c40b628def7d536cbc67f84")
        self.assertEqual(sha256(pud.REPAIR_BACK.read_text(encoding="utf-8").encode()).hexdigest(),
                         "3708caa8dc145245a77bd25669b8c9f4362689032b6da2cb3c9e3e7133359625")
        for sid, code, digest, *_ in pud.read(pud.REPAIR_BACK, pud.BACK_HEADER):
            self.assertEqual((code, digest), (updated[sid].digest[:16], updated[sid].digest))

        with self.assertRaises(ValueError):
            pud.latest_reviews(self.first, through=pud.THIRD)
        with self.assertRaises(ValueError):
            pud.latest_reviews(self.first, repair=False, through=pud.FOCUS)
        before = {c.sid: c for c in cards}
        focus = pud.revisions(before, pud.FOCUS)
        self.assertEqual(list(focus), [c.sid for c, _, code, _ in revised if code == "потеря"])
        focused = pud.latest_reviews(self.first, through=pud.FOCUS)
        self.assertEqual([c for c, *_ in focused], list((before | focus).values()))
        self.assertEqual(Counter(r[2] for r in focused), {"ядро": 586, "риск": 412, "потеря": 2})
        self.assertEqual([c.position for c, _, code, _ in focused if code == "потеря"], [715, 738])
        bound = pud.latest_reviews(self.first, through=pud.BINDING)
        final = pud.latest_reviews(self.first)
        binding = pud.revisions(before | focus, pud.BINDING)
        self.assertEqual(list(binding), [c.sid for c, _, code, _ in focused if code == "потеря"])
        self.assertEqual(Counter(r[2] for r in final), {"ядро": 587, "риск": 413})
        cards = [c for c, *_ in final]
        self.assertEqual([c for c, *_ in bound], list((before | focus | binding).values()))
        self.assertEqual(sum(c.digest != self.first[c.sid].digest for c, *_ in bound), 116)
        ordered = pud.revisions(before | focus | binding, pud.REPEAT)
        self.assertEqual([c.position for c in ordered.values()], [84, 260])
        self.assertEqual(cards, list((before | focus | binding | ordered).values()))
        self.assertEqual((sum(c.beats for c in cards), sum(c.labels for c in cards),
                          sum(len(c.words) for c in cards)), (36377, 1562, 22564))
        self.assertEqual(len(cards), 1000)
        self.assertEqual(sum(c.digest != self.first[c.sid].digest for c in cards), 118)

        def run(*flags):
            return subprocess.run([sys.executable, "-X", "utf8", str(Path(pud.__file__)), *flags],
                                  capture_output=True, timeout=30, encoding="utf-8", check=True).stdout

        issued = run("--latest", "--blind", "all")
        self.assertEqual(issued.splitlines(), ["code\tform\treading"] + [
            f"{c.digest[:16]}\t{c.form}\t" for c in sorted(cards, key=lambda x: x.digest)])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "answers.tsv"
            path.write_text(issued.replace("\t\n", "\tновое чтение\n"), encoding="utf-8")
            returned = run("--latest", "--collect", str(path)).splitlines()
            self.assertEqual(returned[0].split("\t"), pud.BACK_HEADER.split())
            for c, line in zip(sorted(cards, key=lambda c: c.position), returned[1:], strict=True):
                self.assertEqual(line.split("\t"), [c.sid, c.digest[:16], c.digest, "новое чтение", "", ""])
            with self.assertRaises(ValueError):
                pud.collect(list(self.first.values()), path)

    def test_apply_every_edit_without_picking_winners(self):
        latest = {}
        earlier = self.first | self.second | self.third | self.contrast | self.perspective
        repair = pud.revisions(earlier, pud.REPAIR)
        focus = pud.revisions(earlier | repair, pud.FOCUS)
        binding = pud.revisions(earlier | repair | focus, pud.BINDING)
        ordered = pud.revisions(earlier | repair | focus | binding, pud.REPEAT)
        for deck, answers, counts in [(self.first, pud.REVIEWS, (530, 374, 96)),
                                       (self.second, pud.RETEST, (550, 377, 73)),
                                       (self.third, BACK, (552, 377, 71)),
                                       (self.contrast, FOLLOW_UP, (556, 382, 62)),
                                       (self.perspective, pud.PERSPECTIVE_BACK, (564, 387, 49)),
                                       (repair, pud.REPAIR_BACK, (585, 409, 6)),
                                       (focus, pud.FOCUS_BACK, (586, 412, 2)),
                                       (binding, pud.BINDING_BACK, (587, 413, 0)),
                                       (ordered, pud.REPEAT_BACK, (587, 413, 0))]:
            latest.update({c.sid: status for c, _, status, _ in pud.reviews(deck, answers, require_all=True)})
            self.assertEqual(len(latest), 1000)
            observed = Counter(latest.values())
            self.assertEqual(tuple(observed[k] for k in ("ядро", "риск", "потеря")), counts)
            self.assertEqual(sum(observed.values()), sum(counts))
