"""What can two people recover from the scene they actually share?"""
import json
import subprocess
import unittest

from test_input_talk import ROOT, SCRIPT, sources

PROGRAM = SCRIPT.split('const talk =')[0] + """
const results=cases.map(([text,sites,focus,mode])=>{
  const ctx=window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact,
    fixedSites:()=>sites,fixedFocus:()=>focus});
  const result=ctx.read(text,mode,true);
  const trace=t=>t.turns.map(b=>b.rows.map(r=>
    [r.reading,r.expanded||r.text,r.target||null,r.anchor||null]));
  const back=ctx.read(result.shorter,mode,true,false);
  if(JSON.stringify(trace(result))!==JSON.stringify(trace(back))) throw Error(text+' => '+result.shorter);
  return [trace(result).at(-1),result.shorter.split('\\n').at(-1),result.beats,result.saved];
});
process.stdout.write(JSON.stringify(results));
"""

S = "Mia → Lia: "
Q = "Lia → Mia: "
GAP = ["Rin → Lia: эмас а ми?", "Lia → Rin: мэлут."]
SITE = S + "и ри ин тэлонив."
OBJECT = S + "то ри мулом пува."
PLACE = Q + "эмбо а пи ви вэви?"
THING = Q + "эмас а ми?"
HERE = S + "тоу."
THIS = S + "то."


def run(cases):
    payload = json.dumps(dict(sources=sources(), cases=cases), ensure_ascii=False)
    result = subprocess.run(["node", "-e", PROGRAM], cwd=ROOT, input=payload, timeout=100,
                            stdout=subprocess.PIPE, encoding="utf-8", check=True)
    return json.loads(result.stdout)


def group(*turns, sites=True, focus=True):
    return ["\n".join(turns), sites, focus, "group"]


class SituationTest(unittest.TestCase):
    def test_return_and_reverse_order(self):
        cases = []
        expected = []
        for obj in ["мулом пува", "ви вэви", "пува", "мэлут"]:
            for site in ["ин тэлонив", "ин суна", "ин ви тив", "ин мэпон"]:
                for gap in ([], GAP):
                    for reverse in (False, True):
                        start = [S + "и ри " + site + ".", S + "то ри " + obj + ".",
                                 Q + "эмбо а пи ви вэви? эмас а ми?", *gap]
                        answers = [["то.", "и ми " + obj + ".", [3, 2], 2],
                                   ["тоу.", "и пи ви вэви " + site + ".", [3, 1], 1]]
                        if reverse:
                            answers.reverse()
                        short = S + " ".join(x[0] for x in answers)
                        full = S + " ".join(x[1] for x in answers)
                        for text in (short, full):
                            cases.append(group(*start, text))
                            expected.append(([["ok", *x[1:]] for x in answers], short))
        self.assertEqual(len(cases), 128)
        for c, (rows, short, _, _), (want, brief) in zip(cases, run(cases), expected, strict=True):
            self.assertEqual(rows, want, c)
            self.assertEqual(short, brief, c)

    def test_unavailable_information(self):
        cases = []
        for basis, ask, answer in ((SITE, PLACE, HERE), (OBJECT, THING, THIS)):
            cases.extend([group(ask, answer), group(basis, "", ask, answer),
                          group(basis, ask, ask, answer), group(basis, ask, *GAP, "Rin → Lia: " + answer[len(S):]),
                          group(basis.replace("Mia → Lia", "Mia → Rin"), ask, answer),
                          group(basis.replace("Mia → Lia", "Lia → Mia"), ask, answer),
                          group(basis, basis.replace("Mia → Lia", "Mia → Rin"), ask, answer),
                          group(basis, S + "и ки куа тив.", ask, answer),
                          group(basis, S + "тумлу и ки.", ask, answer),
                          group(S + "и мит тэ «" + basis[len(S):] + "» эт.", ask, answer),
                          group(basis.replace("ри ", "ри ло "), ask, answer),
                          group(basis.replace("ри ", "ли ри "), ask, answer),
                          group(basis, ask, *GAP, answer, *GAP, answer)])
        for c, (rows, _, _, _) in zip(cases, run(cases), strict=True):
            self.assertNotEqual(rows[0][0], "ok", c)
            self.assertIsNone(rows[0][3], c)

    def test_perspective_in_yes_and_no(self):
        cases, expected = [], []
        for basis, question, whole in [(SITE, "а ри тоу эм?", "ри ин тэлонив."),
                                       (OBJECT, "а пи то эм?", "пи мулом пува.")]:
            for word, prefix in (("ла.", "и "), ("ли.", "и ли ")):
                cases.append(group(basis, S + question, Q + word))
                expected.append(["ok", prefix + whole, [2, 1], 1])
        for c, (got, _, _, _), want in zip(cases, run(cases), expected, strict=True):
            self.assertEqual(got, [want], c)

    def test_revision_and_denial_cancel_stale_cues(self):
        cases = [
            group(SITE, PLACE, S + "и ри ин суна. тоу."),
            group(SITE, PLACE, S + "и ки куа тив. тоу."),
            group(OBJECT, THING, S + "то ри ви вэви. то."),
            group(SITE, S + "нуу и ри ин там.", PLACE, HERE),
            group(SITE, S + "и нум нэпу ин тив.", PLACE, HERE),
            group(SITE, Q + "а ри ин тэлонив эм?", S + "ли.", PLACE, HERE),
            group(SITE, Q + "а ри лу ин суна эм?", S + "ла.", PLACE, HERE),
            group(S + "и ри ин суна.", Q + "и ри ин тэлонив.", Q + "а ри тоу эм?",
                  S + "ла.", PLACE, HERE),
        ]
        for c, (rows, _, _, _) in zip(cases, run(cases), strict=True):
            self.assertEqual(rows[-1][0], "context", c)
            self.assertIsNone(rows[-1][3], c)

    def test_explicit_and_implicit_clues_must_agree(self):
        questions = Q + "эмбо а нум нэпу? эмас а ми?"
        rival = Q + "эмбо а пи ви вэви?"
        start = [SITE, OBJECT, questions, rival, *GAP]
        cases = [
            group(*start, S + "#3 тоу. то."),
            group(*start, S + "лэм нэпу, тоу."),
            group(*start, S + "#4 тоу."),
            group(*start, S + "тоу."),
            group(*start, S + "#3 тоу.", S + "#3 тоу."),
            group(*start, S + "#4 то."),
            group(SITE, OBJECT, questions, S + "то. то."),
            group(SITE, OBJECT, questions, S + "тоу. тоу."),
            group(SITE, OBJECT, questions, S + "то. тоу.", S + "тоу."),
        ]
        first, named, fourth, *refusals = run(cases)
        tea = ["ok", "и нум нэпу ин тэлонив.", [3, 1], 1]
        self.assertEqual(first[0], [tea, ["ok", "и ми мулом пува.", [3, 2], 2]])
        self.assertEqual(named[0], [tea])
        self.assertEqual(fourth[0], [["ok", "и пи ви вэви ин тэлонив.", [4, 1], 1]])
        for rows, *_ in refusals:
            self.assertEqual(rows[-1][0], "context")
            self.assertIsNone(rows[-1][3])

    def test_path_preserves_the_preposition(self):
        ask = Q + "эмбо а ки?"
        answer = S + "синэс или."
        full = S + "и ки синэс или."
        cases = [group(ask, answer), group(ask, *GAP, answer), group(ask, *GAP, full),
                 group(ask, *GAP, S + "синэс а."), group(ask, *GAP, S + "или.")]
        results = run(cases)
        for actual, *_ in results[:3]:
            self.assertEqual(actual, [["ok", "и ки синэс или.", [1, 1], None]])
        self.assertEqual(results[2][1], answer)
        for actual, *_ in results[3:]:
            self.assertNotEqual(actual[0][0], "ok")
            self.assertIsNone(actual[0][2])

    def test_renewal_and_optional_shortening(self):
        cases = [group(SITE, S + "и ри ин суна.", PLACE, HERE),
                 group(OBJECT, S + "то ри ви вэви.", THING, THIS),
                 group(SITE, PLACE, HERE, sites=False),
                 group(OBJECT, THING, THIS, focus=False),
                 group(SITE, PLACE, S + "и пи ви вэви ин тив."),
                 ["и ри ин тэлонив.\nэмбо а пи ви вэви?\nтоу.", True, False, True],
                 group(SITE, S + "и мит тэ «и ри ин там.» эт.", PLACE, HERE)]
        a, b, c, d, e, f, g = run(cases)
        self.assertEqual(a[0][0][1:], ["и пи ви вэви ин суна.", [3, 1], 2])
        self.assertEqual(b[0][0][1:], ["и ми ви вэви.", [3, 1], 2])
        self.assertEqual(c[0][0][1], "и пи ви вэви тоу.")
        self.assertEqual(d[0][0][0], "context")
        self.assertNotEqual(e[1], HERE)
        self.assertEqual(f[0][0][1:], ["и пи ви вэви ин тэлонив.", [2, 1], 1])
        self.assertEqual(g[0][0][1:], ["и пи ви вэви ин тэлонив.", [3, 1], 1])


if __name__ == "__main__":
    unittest.main()
