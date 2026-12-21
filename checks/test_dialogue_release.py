import io
import re
import unittest
from dataclasses import replace

from dialogue_release import (ARCHIVE, CANDIDATES, DIALOGUES, blind, build, compare, costs,
                              fingerprint, polar, report)
from sense_frequency import TOKEN, dialogues


class DialogueReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.deck = build()

    def test_candidate_snapshot(self):
        self.assertEqual(len(self.deck), 100)
        self.assertEqual(sum(len(s.trials) for s in self.deck), 24)
        self.assertEqual(sum(len(s.pending) for s in self.deck), 21)
        self.assertEqual(sum(bool(s.pending) for s in self.deck), 17)
        flags = [flag for pair in self.deck for flag in pair.permits if flag not in ("—", "+")]
        self.assertEqual(len(flags), 18)
        self.assertEqual(len(set(" ".join(flags).split()) - {"+"}), 16)
        self.assertEqual(sum(polar(s.a, s.b) is not None for s in self.deck), 46)
        # Revisit both sides before changing the pinned release comparison.
        self.assertEqual(fingerprint(self.deck),
                         "223bec46680510c267a3281e966392752a6f7ad4e179e87fbd9680f1acb16346")

    def test_whole_dialogues(self):
        source = dialogues(DIALOGUES.read_text(encoding="utf-8-sig"))
        candidate = (TOKEN.findall(turn) for pair in self.deck for turn in (pair.a, pair.b))
        self.assertEqual(costs(source), (696, 849, 1650))
        self.assertEqual(costs(candidate), (725, 885, 1711))

    def test_archived_paraphrases(self):
        text = ARCHIVE.read_text(encoding="utf-8-sig")
        results = compare(self.deck, io.StringIO(text), archive=True)
        self.assertEqual(set(results), {pair.code for pair in self.deck})
        self.assertEqual(results[self.deck[59].code][1], "Я перестаю бояться.")
        changed = [replace(self.deck[0], a="и ки."), *self.deck[1:]]
        with self.assertRaises(ValueError):
            compare(changed, io.StringIO(text), archive=True)
        lines = text.splitlines()
        swapped = lines.copy()
        one, two = (line.split("\t", 1) for line in lines[1:3])
        swapped[1], swapped[2] = one[0] + "\t" + two[1], two[0] + "\t" + one[1]
        with self.assertRaises(ValueError):
            compare(self.deck, io.StringIO("\n".join(swapped)), archive=True)
        shuffled = "\n".join([lines[0], *reversed(lines[1:])])
        self.assertEqual(compare(self.deck, io.StringIO(shuffled), archive=True), results)
        for invalid in (lines[1:], lines[:-1], lines + [lines[1]],
                        [lines[0], lines[1].split("\t")[0] + "\t\t ", *lines[2:]]):
            with self.assertRaises(ValueError):
                compare(self.deck, io.StringIO("\n".join(invalid)), archive=True)
        with self.assertRaises(ValueError):
            compare(self.deck, io.StringIO(text))

    def test_review_labels(self):
        review = CANDIDATES.with_name("Сверка диалогов.md").read_text(encoding="utf-8-sig")
        with ARCHIVE.open(encoding="utf-8-sig") as file:
            readings = compare(self.deck, file, archive=True)
        changed = {f"{p.number:03d}{side}" for p in self.deck
                   for side, source, answer in zip("АБ", (p.ru_a, p.ru_b), readings[p.code], strict=True)
                   if source != answer}
        self.assertEqual(len(changed), 104)
        rows = re.findall(r"^\| ([А-Яа-яёЁ ]+) \| (\d+) \| ([0-9АБ ]+) \|$", review, re.M)
        self.assertEqual(len({name for name, _, _ in rows}), 7)
        labels = []
        for name, count, turns in rows:
            self.assertEqual(len(turns.split()), int(count), name)
            labels.extend(turns.split())
        self.assertCountEqual(labels, changed)

    def test_closed_turn(self):
        for number, expected in {
                5: "и пи ас а.", 18: "и ри вэн.", 29: "а тал ки лан и.",
                35: "и мил ну.", 46: "и ро мон сула.", 50: "и би ас а.",
                52: "и ли нэм.", 53: "и нэм.", 56: "а тим и.",
                58: "и ми тэ а ри тоу эт.", 64: "и ро ло а.",
                68: "тумлу и ли роки.", 75: "и ли му ло ил куа а.",
                76: "а му лу ил бу куа и.", 93: "и бис бис."}.items():
            pair = self.deck[number - 1]
            self.assertEqual(polar(pair.a, pair.b), expected)
        for number in (17, 43, 59, 66, 78, 98):
            pair = self.deck[number - 1]
            self.assertIsNone(polar(pair.a, pair.b))

    def test_consent_and_breaks(self):
        pair = self.deck[58]
        self.assertEqual(pair.b, "а тал вэл и, малэ.")
        self.assertEqual(polar(pair.a, "ла, малэ."), "а тал вэл и.")
        self.assertEqual(polar(pair.a, "ли, малу."), "а ли тал вэл и.")
        self.assertIsNone(polar(pair.a, "малэ."))
        self.assertIsNone(polar(pair.a, "ла.", intact=False))
        self.assertIsNone(polar("и тал пум а эм? " + pair.a, "ла."))
        self.assertIsNone(polar("и тал вэл а", "ла."))
        self.assertIsNone(polar(pair.a, "ла"))
        self.assertIsNone(polar(pair.a, "ла,"))

    def test_no_hidden_trials(self):
        source = DIALOGUES.read_text(encoding="utf-8-sig")
        overlay = CANDIDATES.read_text(encoding="utf-8-sig")
        for before, after in (("002Б", "002А"), ("005Б", "035Б"), ("| лав |", "| — |"),
                              ("а тал вэл и, малэ.", "а тал вэл и, мэмиам.")):
            with self.subTest(before=before), self.assertRaises(ValueError):
                build(source, overlay.replace(before, after))
        for before, after in (("Проба А · уже", "—"), ("ми ил эм?", "тун ил эм?")):
            with self.assertRaises(ValueError):
                build(source.replace(before, after), overlay)

    def test_blind_comparison(self):
        sheet = blind(self.deck)
        self.assertNotIn(self.deck[0].ru_a, sheet)
        self.assertNotIn("Проба", sheet)
        lines = sheet.splitlines()
        self.assertEqual(len(lines), 101)
        # Synthetic transport test, never a back-translation.
        filled = [lines[0]] + [line.rstrip("\t") + "\tнеясно\tтоже неясно" for line in lines[1:]]
        readings = compare(self.deck, io.StringIO("\n".join(filled)))
        self.assertEqual(len(readings), 100)
        self.assertIn("неясно", report(self.deck[0], readings))
        for invalid in (lines, filled[:-1], filled + [filled[2]],
                        [lines[0], filled[1].replace("\t", "\tа ", 1), *filled[2:]]):
            with self.assertRaises(ValueError):
                compare(self.deck, io.StringIO("\n".join(invalid)))
