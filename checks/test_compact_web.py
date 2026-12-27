"""Compare the deployed speech algorithm with both Python parser results."""
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import unittest

import compact_speech as speech
from expression_persons import CLEAR, PEOPLE


def javascript(texts, *, actions=False, expand=False):
    # Load the same unmodified script as the page, in a single process per batch.
    program = """
        globalThis.window = {};
        require('./compact_speech.js');
        const [grammar, texts, actions, expand] = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
        const codec = window.speechCodec(grammar);
        const convert = expand ? codec.expand : actions ? codec.actions : codec;
        const rows = texts.map(text => {
            const result = convert(text);
            if (result === undefined) throw new Error('Expected explicit null on refusal');
            if (!expand && result && codec.expand(result.short) !== result.expanded)
                throw new Error('Mismatched expansion for ' + text);
            return result;
        });
        process.stdout.write(JSON.stringify(rows));
    """
    grammar = dict(clear=CLEAR, verbs=speech.VERBS, nouns=speech.NOUNS, times=speech.TIMES)
    result = subprocess.run(["node", "-e", program], cwd=Path(__file__).parent, check=True,
                            timeout=30, input=json.dumps([grammar, texts, actions, expand], ensure_ascii=False),
                            encoding="utf-8", stdout=subprocess.PIPE)
    return json.loads(result.stdout)


class CompactWeb(unittest.TestCase):
    def compare(self, texts, *, actions=False):
        shorten = speech.shorten_actions if actions else speech.shorten
        expand = speech.expand_actions if actions else speech.expand
        for text, actual in zip(texts, javascript(texts, actions=actions), strict=True):
            short = shorten(text)
            expected = None if short is None else dict(short=short, expanded=expand(short))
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

    def test_action_lists(self):
        cases = [
            "ила пи лу ар на ила пи лу ну на ила ро лу там на ила ро лу тив.",
            "имэ мэло лу там на имэ мэло лу тив на имэ ро лу мон.",
            "ИИ\tмэло там на мэло тив на ии мэло ти на ро мон.",
            "ила пи лу ар на пи лу ну на рэл лу омэ на рэл лу ир",
            "ила пи лу ар на пи лу ну на рэл лу умэ на рэл лу ир",
            "ила пи лу ар на пи лу ну на ро лу омэ", "ила пи лу ар на пи лу ну на ро лу ар",
            "ила пи лу ар на пи лу ну на ро ло там", "ила пи лу ар на пи лу ну на ро там",
            "ила пи лу ар на пи лу ну на инэ ро лу там", "ила пи лу ар на пи лу ну на ли ро лу там",
            "ила пи лу ар на пи лу ну на ро лу там бу", "ила пи лу ар на пи лу ну на ро лу там?",
            "ила пи лу ар на пи лу ну на пи лу там", "ила пи ар на пи ну на ро там",
            None, 12, "", "на",
        ]
        for sample in (speech.action_samples, speech.three_predicates):
            cases.extend(speech._render(row) for row in sample())
        self.compare(cases, actions=True)

    def test_written_expansion_without_source(self):
        examples = [
            "ИЛА пи ар на ну.", " ила тэ пи лу ар на ну на ро там на тив эт . ",
            "имэ тэ мэло там на тив на ти на ро мон эт.", "ии пи уу на оо",
            "имэ тэ пи лу ар на ну на ро тив на мэло там эт.",
            "ила тэ пи лу ар на ну на рэл омэ на ир эт",  # clear only in writing
            "ила тэ пи лу ар на ну на ро тив", "ила тэ пи лу ар на ну на ро тив эт ну",
            "ила тэ пи лу ар на ну на ро ло тив эт", "ила тэ пи лу ар на ну на ли ро тив эт",
            "ила тэ пи лу ар на ну на ро тив эт эм?", "ила пи ар на ила пи ну",
            "ила тэ пи на ро эт там", "ила мил там на там", "ила пи ар на ну бу",
            "ила пи ар на ну.".ljust(161), "", None, 2, {},
        ]
        for text, actual in zip(examples, javascript(examples, expand=True), strict=True):
            self.assertEqual(actual, speech.expand(text) or speech.expand_actions(text), text)


if __name__ == "__main__":
    unittest.main()
