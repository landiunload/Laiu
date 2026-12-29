"""Check the phoneme schedule and the MP3 shipped for every public example."""
import base64
import hashlib
import unittest

import neural_voice as voice
import pronunciation
import release


class NeuralSpeech(unittest.TestCase):
    def test_quantity_and_boundaries(self):
        for v in voice.VOWELS:
            self.assertEqual(voice.phonemes(v * 3), "ˈ" + v.translate(voice.IPA) + "ːː")
            self.assertEqual(voice.phonemes(v + " " + v).count("ˈ"), 2)
            phones, frames, *_ = voice.schedule(v * 3 + " ки.")
            self.assertNotIn("ːː", phones)
            mark = phones.index("ː")
            self.assertEqual(frames[mark:mark+2], [2 * voice.BEAT, voice.BEAT])
            self.assertEqual(len(frames), len(phones) + 2)
            bounds = [voice.schedule(v * n + " ки.")[2:] for n in (1, 2, 3)]
            self.assertEqual([b - a for (_, a), (_, b) in zip(bounds, bounds[1:])], [3000, 3000])
        phones, frames, *_ = voice.schedule("ви вэви.")
        self.assertEqual([frames[j + 1] for j, c in enumerate(phones) if c == "v"], [3, 3, 3])
        self.assertEqual(voice.phonemes("боа"), "bˈoˈa")
        self.assertEqual(voice.phonemes("рэ"), "ɾˈɛ")
        for text in ("", "word", "А", "а/и", " и", "а" * 151):
            with self.assertRaises(ValueError):
                voice.schedule(text)

    def test_natural_breaks_keep_alignment(self):
        for text in ("ла. на эм?", "вимун, на мил.", "ла. а мэло и эм?", "иии! нэпу, и."):
            _, _, start, end = voice.schedule(text)
            pieces = list(voice.segments(text))
            self.assertGreater(len(pieces), 1)
            position = 0
            for i, (part, trim, release, pause) in enumerate(pieces):
                _, _, left, right = voice.schedule(part)
                self.assertEqual(trim, (1 if part[0] in voice.VOWELS else 2) * voice.FRAME if i else 0)
                self.assertEqual(release, voice.FRAME if i + 1 < len(pieces) else 0)
                if i + 1 < len(pieces):
                    self.assertGreaterEqual(pause, 10 * voice.FRAME)
                position += right - left - trim - release + pause
            self.assertEqual(position, end - start)

    def test_answer_onset(self):
        for reply in ('ла, малэ.', 'ли, малу.'):
            text = 'ми нэпу эм? ' + reply
            question, answer, courtesy = voice.segments(text)
            self.assertEqual(answer[1], 0)
            self.assertEqual(question[3], 10 * voice.FRAME)
            self.assertEqual(courtesy[1], 2 * voice.FRAME)
            _, _, start, end = voice.schedule(text)
            duration = 0
            for part, trim, release, pause in (question, answer, courtesy):
                _, _, a, b = voice.schedule(part)
                duration += b - a - trim - release + pause
            self.assertEqual(duration, end - start)

    def test_neural_banks(self):
        pins = {
            "сулааа": "c2097c6dbd3e72f63db9e44f0691e5ecd9c4459d40495bcc9c519cf8a95d4a24",
            "иииу": "84d1edb39f0efad74e38835b7d38131b3a53ed84fa343166d2a175f9b2b0ba28",
            "и ки.": "465d299ea5af01e0d793d03db41c9879f5a9172c4d7f1605da89bb467c281b5c",
            "ии ки.": "d93e97d3fb1a65ff70560941bde0d07d3fd7e89f28f302719938e7160c06be70",
        }
        total = 0
        for group, keys in voice.banks().items():
            path = pronunciation.ROOT / "Звучание" / (group + ".js")
            bank = pronunciation.read_bank(group, path.read_text(encoding="utf-8-sig"))
            self.assertEqual(set(bank), keys)
            total += len(bank)
            for form, encoded in bank.items():
                sample = base64.b64decode(encoded, validate=True)
                if form in pins:
                    self.assertEqual(hashlib.sha256(sample).hexdigest(), pins.pop(form))
                _, _, start, end = voice.schedule(form)
                expected = (end - start) / 24000 + 3100 / 22050
                # 48 kbps mono. The MP3 encoder adds delay and whole-frame padding.
                self.assertTrue(expected < len(sample) / 6000 < expected + .09, form)
        self.assertEqual(total, 5237)
        self.assertFalse(pins)
        self.assertEqual(sum(map(len, release.materials().values())), 4514)
