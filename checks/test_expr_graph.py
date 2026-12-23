"""Cross-check the independent browser reader on actual Python graphs."""
import json
import subprocess
import unittest

from expr_graph import TARGET, render
from expression import graph, parse, say, unfold
from expression_trial import CARDS


class GraphTest(unittest.TestCase):
    def test_gallery(self):
        self.assertEqual(TARGET.read_text(encoding="utf-8"), render())

    def test_speech(self):
        texts = [s for pair in CARDS for s in pair] + [
            "о мит ло тэ у та тэ а ки лу эт эт",
            "ии лэ ро на тим тэ ааа ки лу эт", "а ми тэ и но на и но эт",
            "и лэ мэу на нэм тэ а лэ та на ро тэ и ру ло эт эт",
            "и ми тэ тэ и но на у ки эт эна о ру лу эт",
            "о мэу лу ааму на ло ооу тэ и ли ру лэ эт",
            "и тим тэ ли нэпо эт на и рис тэ нэпо эт",
            "и лэ нэм на мэу тэ а роки лу эт",
        ]
        rows = [graph(parse(text)) for text in texts]
        bad = [
            [], [["на", [], [0, 0]]], [["action", ["и", "", "но", "лэ"], [0]]],
            [["action", ["и", "", "но", "лэ"], []], ["danger", [], []]],
            [["event", [], []]], [["danger", [], []], ["joint", [], [0, 0]]],
            [["action", ["а", "", "но", "лу"], []], ["trace", [], [0]]],
            [["action", ["<script>", "", "но", ""], []]],
            [["action", ["и", "", "но", ""], []], ["stance", ["а", "", "та", "", "", "", "ло"], [0]]],
            [["danger", [], []], ["danger", [], []], ["на", [], [0, 1]]],
            [["danger", [], []], ["action", ["и", "", "но", ""], []], ["на", [], [1, 0]]],
            [["danger", [], []]] + [["на", [], [i, i]] for i in range(10)],
        ]
        for item in bad:
            with self.assertRaises(ValueError):
                unfold(item)
        script = """
        global.window = {};
        require('./expr-gallery.js');
        require('./expr-reader.js');
        const {read, speak} = window.exprReader;
        const {rows, bad} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
        for (const item of bad) require('node:assert').throws(() => read(item));
        console.log(JSON.stringify(rows.map(item => {
          const root = read(item);
          return [speak(root, false), speak(root, true)];
        })));
        """
        raw = subprocess.check_output(["node", "-e", script], cwd=TARGET.parent,
                                      input=json.dumps(dict(rows=rows, bad=bad)).encode())
        results = json.loads(raw)
        self.assertEqual(len(results), len(rows))
        for text, forms in zip(texts, results):
            original = parse(text)
            self.assertEqual(forms, [say(original), say(original, True)])
            for form in forms:
                self.assertEqual(parse(form), original)
