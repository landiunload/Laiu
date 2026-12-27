"""Question order is independent of reply order. Read the actual edited text again."""
import json
from itertools import permutations
import subprocess
import unittest

from test_input_talk import ROOT, SCRIPT, sources

# Every expectation includes the perspective of the person actually answering.
ITEMS = (
    ("эмбо а ри?", "ин там.", "и ри ин там."),
    ("эмкуа а ки лу?", "куа тив.", "и ки лу куа тив."),
    ("эмэн а му лу ил куа и?", "эн у.", "и му лу ил эн у куа а."),
    ("эмлу а ки?", "тумлу.", "тумлу и ки."),
    ("эмкивэ а ки ло ин тив?", "китивэ.", "и китивэ ки ло ин тив."),
    ("эмки ти а пи?", "коти ти.", "и пи коти ти."),
    ("эмки ир пи ти?", "кити ир.", "кити ир пи ти."),
    ("эмси а пи ти?", "ти сули.", "и пи ти сули."),
    ("эмси а пи там?", "там сула.", "и пи там сула."),
)
ASK = "Mia → Lia: "
GAP = "\nRin → Lia: эмас а ми?\nLia → Rin: мэлут."
BACK = "\nLia → Mia: "
PROGRAM = SCRIPT.split("const results =")[0] + """
const view=result=>result.turns.at(-1).rows.map(r=>[r.reading,r.expanded||r.text,r.target||null]);
const results=cases.map(text=>{
  const parsed=talk.read(text,'group',true);
  const back=talk.read(parsed.shorter,'group',true,false);
  const trace=t=>t.turns.map(b=>b.rows.map(r=>[r.reading,r.expanded||r.text,r.target]));
  if(JSON.stringify(trace(parsed))!==JSON.stringify(trace(back))) throw Error(text+' => '+parsed.shorter);
  return [view(parsed),parsed.shorter.split('\\n').at(-1),parsed.saved];
});
process.stdout.write(JSON.stringify(results));
"""


def parse(texts):
    payload = json.dumps(dict(sources=sources(), cases=texts), ensure_ascii=False)
    output = subprocess.run(["node", "-e", PROGRAM], cwd=ROOT, input=payload, timeout=90,
                            stdout=subprocess.PIPE, encoding="utf-8", check=True)
    return json.loads(output.stdout)


class InterleavedAnswers(unittest.TestCase):
    def test_order_and_independent_consumption(self):
        cases = {}
        for (q, short, full), (second, other, expanded) in permutations(ITEMS, 2):
            start = ASK + q + " " + second + GAP + BACK
            one, two = ["ok", full, [1, 1]], ["ok", expanded, [1, 2]]
            cases[start + other + " " + short] = [two, one]
            cases[start + short + BACK + other] = [two]
            cases[start + other + GAP + BACK + short] = [one]
            cases[start + other + GAP + BACK + other] = [["context", other, None]]
            cases[start + other + " " + short + GAP + BACK + short] = [["context", short, None]]
            cases[start + other + " " + other] = [two, ["context", other, None]]
        self.assertEqual(len(cases), 432)
        for text, (got, _, _) in zip(cases, parse(list(cases)), strict=True):
            self.assertEqual(got, cases[text], text)

    def test_adjacent_competition_and_explicit_targets(self):
        cases = []
        for same in ("ин там.", "там.", "и ри ин там."):
            cases.append(ASK + "эмбо а ри?" + BACK + same + " ин тив.")
        for questions in ("эмбо а ри? эмлу а ки?", "эмлу а ки? эмбо а ри?"):
            cases.append(ASK + "эмбо о ри?\n" + ASK + questions + BACK + "ин там.")
        for answer in ("#1 ин тив. куа там.", "#1 ин тив. и ки лу куа там."):
            cases.append(ASK + "эмбо а ри? эмкуа а ки лу?" + BACK + answer + GAP + BACK + "куа тив.")
        for text, (rows, _, _) in zip(cases, parse(cases), strict=True):
            self.assertEqual(rows[-1], ["context", text.split()[-2] + " " + text.split()[-1], None], text)

    def test_markers_and_changes_of_scene(self):
        place = ASK + "эмбо а ри?"
        count = ASK + "эмки ти а пи?"
        owner = ASK + "эмси а пи ти?"
        refusals = [
            count + GAP + BACK + "коти.", count + GAP + BACK + "коти ир.",
            owner + GAP + BACK + "там сули.", owner + GAP + BACK + "сули.",
            count + " эмки ти о пи?" + GAP + BACK + "коти ти.",
            count + " эмас а пи?" + GAP + BACK + "коти ти.",
            owner + " эмир пи ти?" + GAP + BACK + "ти сули.",
            place + " эмбо о ри?" + GAP + BACK + "ин там.",
            place + " эмлу а ки?" + GAP + BACK + "там.",
            place + " эмлу а ки?" + GAP + "\n" + BACK + "ин там.",
            place + " эмлу а ки?" + GAP + "\nRin → Mia: ин там.",
            place + " эмлу а ки?" + GAP + BACK + "#9 ин там.",
            ASK + "и мит тэ «эмбо а ри? эмлу а ки?» эт." + GAP + BACK + "ин там.",
        ]
        for text, (rows, _, _) in zip(refusals, parse(refusals), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", text)
            self.assertIsNone(rows[-1][2], text)

    def test_quantity_competes_with_object_in_either_order(self):
        for marked, words in (("эмки ти а пи?", "коти ти."), ("эмси а пи ти?", "ти сули.")):
            for q1, q2 in permutations([marked, "эмас о пи?"]):
                start = ASK + q1 + "\n" + ASK + q2 + BACK
                plain, first, second = parse([start + prefix + words for prefix in ("", "#1 ", "#2 ")])
                self.assertEqual(plain[0], [["context", words, None]], start)
                self.assertEqual(first[0][0][2], [1, 1])
                self.assertEqual(second[0][0][2], [2, 1])
                self.assertNotEqual(first[0][0][1], second[0][0][1])

    def test_quote_has_an_outer_question(self):
        for inner in ("«и ки.»", "«у мит тэ «и ки.» эт.»", "«эмбо а ри?»"):
            slot = "эмбо а мит куа и тэ " + inner + " эт?"
            full = "и мит куа а тэ " + inner + " эт ин там."
            time = "эмлу а мит тэ " + inner + " эт?"
            later = "тумлу и мит тэ " + inner + " эт."
            start = ASK + slot
            answer = BACK + "ин там."
            rival = ASK + "эмбо о ри?\n" + start
            cases = [start + answer, start + GAP + answer, rival + answer,
                     start + answer + GAP + answer, start + BACK + full + GAP + answer,
                     ASK + time + GAP + BACK + "тумлу.",
                     rival + BACK + "#2 ин там.",
                     start + BACK + full.replace(inner, "«о ки.»") + GAP + answer]
            expected = [["ok", full, [1, 1]], ["ok", full, [1, 1]], ["context", "ин там.", None],
                        ["context", "ин там.", None], ["context", "ин там.", None],
                        ["ok", later, [1, 1]], ["ok", full, [2, 1]], ["ok", full, [1, 1]]]
            for text, (rows, _, _), target in zip(cases, parse(cases), expected, strict=True):
                self.assertEqual(rows, [target], text)

    def test_spoken_topic_leaves_sibling_available(self):
        start = ASK + "эмбо а ри? эмкуа а му лу ил?" + BACK + "лэм ил, куа у. "
        for answer in ("ин там.", "и ри ин там."):
            linked, repeated = parse([start + answer, start + answer + BACK + "ин тив."])
            self.assertEqual([r[2] for r in linked[0]], [[1, 2], [1, 1]])
            self.assertEqual(repeated[0], [["context", "ин тив.", None]])

    def test_genuine_full_answer_and_replay(self):
        start = ASK + "эмбо а ри? эмлу а ки?" + GAP + BACK
        text = start + "тумлу и ки. и ри ин там."
        got, short, saved = parse([text])[0]
        self.assertEqual(got, [["ok", "тумлу и ки.", [1, 2]], ["ok", "и ри ин там.", [1, 1]]])
        self.assertEqual(short, "Lia → Mia: тумлу. ин там.")
        self.assertEqual(saved, 4)
        cases = [start + "и ри ин тив." + GAP + BACK + "тумлу.",
                 start + "тумлу." + GAP + BACK + "ин тив."]
        self.assertEqual([x[0] for x in parse(cases)],
                         [[["ok", "тумлу и ки.", [1, 2]]], [["ok", "и ри ин тив.", [1, 1]]]])


if __name__ == "__main__":
    unittest.main()
