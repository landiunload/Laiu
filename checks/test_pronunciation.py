"""Study audio must cover both scripts without leaking answers into blind trials."""
import base64
import json
import unittest

import grammar_reference
import pronunciation as audio
import study
import trial_lexicon


class Pronunciation(unittest.TestCase):
    def test_inventory(self):
        banks = audio.materials()
        self.assertEqual({name: len(lines) for name, lines in banks.items()},
                         {"words": 851, "course": 398, "trials": 1815})
        self.assertEqual(len(set.union(*banks.values())), 3064)
        lessons = banks["words"] | banks["course"]
        self.assertTrue({"и ки.", "ии ки.", "мэли"} <= lessons)
        _, data = study.build()
        turns = [line for scene in data["scenes"] for line, *_ in scene]
        quotes = [row[0].text.lower() for group in grammar_reference.collect().values() for row in group]
        self.assertEqual((len(turns), len(quotes)), (200, 138))
        self.assertTrue(set(turns + quotes) <= lessons)
        dictionary = trial_lexicon.build()
        self.assertTrue(set(dictionary["entries"]) <= banks["words"] | banks["trials"])
        lines = {line for e in dictionary["entries"].values()
                 for line in (e.get("example", [None])[0], e.get("usage", {}).get("text")) if line}
        self.assertEqual(len(lines), 154)
        self.assertTrue(lines <= lessons | banks["trials"])
        self.assertTrue({line for _, a, b, *_ in dictionary["comparisons"] for line in (a, b)}
                        <= lessons | banks["trials"])

    def test_clip_errors(self):
        clip = audio.read_bank("words")["мэли"]
        raw = base64.b64decode(clip)
        encode = lambda data: base64.b64encode(data).decode()
        pair = json.dumps(["мэли", clip])
        line = '"мэли":' + json.dumps(clip)
        invalid = ["[" + pair + "]", "{" + line + "," + line + "}", "null",
                   json.dumps({"и": False}), json.dumps({"и": "!"}),
                   json.dumps({"и": encode(raw[:-1])}), json.dumps({"и": encode(raw + b"bad")}),
                   json.dumps({"и": encode(raw[:157] + b"\0" * (len(raw) - 157))})]
        for index, value in enumerate(invalid):
            with self.subTest(case=index), self.assertRaises(ValueError):
                audio.read_bank("words", audio.PREFIX + value + ");\n")
        with self.assertRaises(ValueError):
            audio.read_bank("words", audio.PREFIX + " {});alert(1);\n")
        with self.assertRaises(ValueError):
            audio.check({"Звучание/words.js": (audio.PREFIX + "{});\n").encode()})
