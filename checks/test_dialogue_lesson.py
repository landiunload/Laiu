"""Воспроизводим листы с вопросами без переводов, ключей и разборов."""
from collections import Counter
from hashlib import sha256
import re
import unittest

import dialogue_practice as practice
import dialogue_release
import pud_laiu as corpus
from repetition_lesson import lesson
import study


INTRO = ("В каждой строке новая сцена. Два близких человека. Сперва говорит А, потом Б. При смене "
         "говорящего роли я и ты меняются. В обращении к одному собеседнику подлежащее ты можно "
         "опустить. Порядок слов в сообщении — подлежащее, действие, время, дополнение. Признак "
         "перед существительным.")
PROMPTS = [
    ["8bfd5b0ab3fe08f11466ba2d77ed563915a976ebde23997bcc81240ccf6dabf3",
     "9982aaf2c8696edfe0ba4dacf9c9aced1fc6a4832b2fd24206c710ff26236bfb"],
    ["4ba879942d6d77788f3d5323fcec8377719fa1a2ecb087385363f90768ca8f6b",
     "225d217368007134f648b0c855078deda200989ab84d641e5f54e009333060b4"],
]


def digest(s):
    return sha256(s.encode()).hexdigest()


def handout(deck, notes):
    items = {}
    for pair in deck:
        q, right, other, _ = notes[pair.number-1][2]
        code = digest("\t".join((pair.code, q, right, other)))[:16]
        flipped = int(code[-1], 16) % 2
        fields = [pair.a, pair.b, q, *([other, right] if flipped else [right, other])]
        items[code] = (pair.number, fields, str(1 + flipped))
    return items


def guide(deck, taught):
    stock = corpus.inventory()
    words = {w for x in deck for side in (x.a, x.b) for w in re.findall(corpus.WORD, side)}
    glosses = {w: stock[w]["d"] if w in stock else practice.TRIALS[w] for w in words}
    text = INTRO + "\n\n" + "".join(f"{w}\t{glosses[w]}\n" for w in sorted(glosses))
    return text + ("\n" + lesson() + "\n" if taught else "")


class DialogueLesson(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.deck = practice.build(dialogue_release.build(), practice.edits())
        cls.notes = study.review(cls.deck)

    def test_exact_translations_and_questions(self):
        self.assertEqual(len({q for _, _, (q, *_) in self.notes}), 100)
        self.assertEqual(digest(study.REVIEW.read_text(encoding="utf-8")),
                         "dc262bbb7d17a0f6db949cd9a528af5bba728b983ffee16c862060610dd14fb7")
        stock = corpus.inventory().keys() | practice.TRIALS.keys()
        for pair, (_, _, (_, _, _, why)) in zip(self.deck, self.notes, strict=True):
            for token in re.findall("«([^»]+)»", why):
                if re.fullmatch(r"[аэиоупбтквсмнрл ]+", token.lower()):
                    self.assertLessEqual(set(token.lower().split()), stock, pair.number)

    def replay(self, filename, checksum, taught):
        path = corpus.CORPUS / filename
        self.assertEqual(digest(path.read_text(encoding="utf-8")), checksum)
        replies = list(corpus.read(path, "packet scene code choice why"))
        self.assertEqual(len(replies), 117)
        unknown = []
        for i in range(2):
            subset = [p for p in self.deck if p.number % 2 == i or p.pending]
            guide_text = guide(subset, taught)
            self.assertEqual(len(guide_text), 2329 if taught else 2029)
            self.assertEqual(digest(guide_text), PROMPTS[taught][i])
            selection = [r for r in replies if r[0] == str(1+i)]
            cards = handout(subset, self.notes)
            self.assertEqual(len(cards), 58 + i)
            for code, (_, number, key, answer, why) in zip(sorted(cards), selection, strict=True):
                scene, fields, expected = cards[code]
                self.assertEqual((number, key), (f"{scene:03d}", code))
                self.assertLessEqual(len(why), 180)
                self.assertIn(answer, {"1", "2", "?"})
                if answer != expected:
                    unknown.append((i+1, scene, answer))
                self.assertEqual(fields[2+int(expected)], self.notes[scene-1][2][1])
        self.assertEqual(Counter(int(r[1]) for r in replies),
                         {p.number: 2 if p.pending else 1 for p in self.deck})
        return sorted(unknown)

    def test_without_aspect_lesson(self):
        self.assertEqual(self.replay("dialogue-lesson-back.tsv",
            "0a87c45bf01182e92fdcb9b48fd18169d00bff23c81edfe3efb6fc1876a70c4f", False),
            [(1, 7, "?"), (2, 7, "?"), (2, 93, "?")])

    def test_with_aspect_lesson(self):
        self.assertEqual(self.replay("dialogue-lesson-taught.tsv",
            "49143e5456c2f63b6595978b1542bbfe09ec2bdd27707741fad8e9a337223e19", True), [])
