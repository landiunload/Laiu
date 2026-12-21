import unittest

from expression import graph, say, unfold
from expression_scope import Layer, MODES, QUESTIONS, extract, matrix, read


class Scope(unittest.TestCase):
    def test_speech(self):
        text = "о мит ло тэ у та тэ а ки лу эт эт"
        msg = read(text)
        self.assertEqual(msg.render(), text)
        self.assertEqual(unfold(graph(msg.thought)), msg.thought)
        self.assertEqual(extract(msg.thought)[0], (Layer("о", "мит", "ло"), Layer("у", "та")))
        with self.assertRaises(ValueError):
            msg.answer(True)

    def test_matrix(self):
        self.assertEqual(matrix(), 21632)
        frames = {read(f"а {verb} тэ у но эт").thought for verb in MODES}
        self.assertEqual(len(frames), 12)

    def test_bias(self):
        for end in QUESTIONS:
            msg = read("о ли мит ло тэ а но эт " + end)
            self.assertEqual(msg.answer(False), "ли")
            self.assertEqual(msg.answer(True), "ла")
            self.assertIsNone(msg.answer(None))
            with self.assertRaises(ValueError):
                msg.answer(1)

    def test_affect_is_not_confidence(self):
        a = read("мэн о тэ и тэпо ааму тэ а нэм ооу тэ у ли но эт эт эт")
        b = read("и тэпо ааму тэ мэн о тэ а нэм ооу тэ у ли но эт эт эт")
        self.assertNotEqual(a, b)
        layers, target = extract(a.thought)
        self.assertEqual([x.operator for x in layers], ["мэн", "тэпо", "нэм"])
        self.assertEqual([(x.confidence, x.intensity) for x in layers],
                         [("", ""), ("ааму", ""), ("", "ооу")])
        self.assertEqual(say(target), "у ли но")

    def test_boundary(self):
        for bad in ("а но", "мэн о тэ у ки эт эм", "о та ааму тэ а ки эт",
                    "о мит тэ и но эм эт", "о мит тэ а но эт эм ли", "а ра тэ и но эт эм эм",
                    "и ра тэ а но на и ки эт", "и ра тэ а но эт" + " " * 2048):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                read(bad)
