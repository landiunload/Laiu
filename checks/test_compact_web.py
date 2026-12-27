"""Compare the deployed speech algorithm with both Python parser results."""
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import unittest

import compact_speech as speech
from expression_persons import CLEAR, PEOPLE


def javascript(texts):
    # Load the same unmodified script as the page, in a single process per batch.
    program = """
        globalThis.window = {};
        require('./compact_speech.js');
        const [grammar, texts] = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
        const convert = window.speechCodec(grammar);
        const rows = texts.map(text => {
            const result = convert(text);
            if (result === undefined) throw new Error('Expected explicit null on refusal');
            return result;
        });
        process.stdout.write(JSON.stringify(rows));
    """
    grammar = dict(clear=CLEAR, verbs=speech.VERBS, nouns=speech.NOUNS, times=speech.TIMES)
    result = subprocess.run(["node", "-e", program], cwd=Path(__file__).parent, check=True,
                            timeout=30, input=json.dumps([grammar, texts], ensure_ascii=False),
                            encoding="utf-8", stdout=subprocess.PIPE)
    return json.loads(result.stdout)


class CompactWeb(unittest.TestCase):
    def compare(self, texts):
        for text, actual in zip(texts, javascript(texts), strict=True):
            short = speech.shorten(text)
            expected = None if short is None else dict(short=short, expanded=speech.expand(short))
            self.assertEqual(actual, expected, text)

    def test_all_noun_pairs(self):
        texts = []
        for who, verb, tense, pair in product(PEOPLE, speech.VERBS, speech.TIMES,
                                              permutations(speech.NOUNS, 2)):
            head = " ".join(filter(None, (CLEAR[who], verb, tense)))
            texts.append(" на ".join(f"{head} {obj}" for obj in pair))
        self.compare(texts)

    def test_pronouns_tense_and_boundaries(self):
        texts = [
            "ии пи уу на пи оо", "   ИЛА\tПИ ар на\nила пи ну.  ",
            "имэ мэло лу там на мэло лу тив на ии мэло лу ти.",
            "омэ ро ар на ро ну на ро тив на ро там", "омэ ро ар на ро ну на ро тив на ро там на ро ти",
            "авэ рэл умэ на рэл омэ", "авэ рэл лу умэ на рэл лу омэ",
            "ила пи ло там на пи тив", "ила пи там на а пи тив",
            "ила пи там на ли пи тив", "ила ли пи там на ли пи тив",
            "ила пи там на пи ар", "ила ро мон на ро тив", "ила пи там на пи там",
            "ила пи там на ро тив", "ила пи там эу пи тив", "ила пи там на пи тив бу",
            "ила пи там на тив", "ила пи там на пи тив?", "ила пи там на пи тив..",
            "ила пи там на пи тив.".ljust(160), "ила пи там на пи тив.".ljust(161),
            "", "на", None, 2, {}, "constructor пи там на пи тив",
        ]
        for first, last in permutations(dict.fromkeys((*PEOPLE, *CLEAR.values())), 2):
            texts.append(f"инэ мил {first} на мил {last}")
        self.compare(texts)


if __name__ == "__main__":
    unittest.main()
