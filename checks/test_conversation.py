"""Group speech. Compare the live router with Lean, then check what the answer means."""
from itertools import permutations, product
import json
import subprocess
import unittest

from test_input_talk import BUILT, LEAN, READERS, ROOT, polarity, sources, spatial, transfers, typed

NAMES = dict(zip("ABCD", ("Аня", "Лия", "Мия", "Том"), strict=True))
PAIRS = [a + ">" + b for a, b in permutations(NAMES, 2)]
SCRIPT = """
globalThis.window = {};
const {sources,cases} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
for (const [filename,source] of Object.entries(sources))
  require('node:vm').runInThisContext(source,{filename});
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const syntax = window.inputDialogue.prepare(stock,window.inputSyntax.prepare(stock));
const readers = ['Numbers','Relations','Roles','Links','Turns'].map(n=>window['input'+n].prepare(stock));
const complete = window.inputComplete.prepare(stock);
const compact = window.inputShort.prepare(stock);
let shared = false;
const talk = window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact,sharedPlace:()=>shared});
function inspect(scene, out=[]) {
  if (!scene?.turns) throw Error(scene?.error || 'No scene');
  for (const t of scene.turns) {
    const row=t.rows.at(-1);
    out.push([t.speaker,t.listener,t.source,row.reading,row.expanded||null,row.short||null]);
    for (const r of t.rows) for (const quote of r.quotes||[]) {
      if (quote.scene) inspect(quote.scene,out);
    }
  }
  return out;
}
const results=cases.map(([text,speech=false,offer=false,place=false])=>{
  shared=place;
  const scene=talk.read(text,'group',speech,offer);
  return [inspect(scene), offer ? scene.shorter : null];
});
process.stdout.write(JSON.stringify(results));
"""


def group(cases):
    data = json.dumps({"sources": sources(), "cases": cases}, ensure_ascii=False)
    proc = subprocess.run(["node", "-e", SCRIPT], input=data, encoding="utf-8",
                          cwd=ROOT, timeout=90, stdout=subprocess.PIPE, check=True)
    return json.loads(proc.stdout)


def sources_in_lean(records):
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                           "../checks/route.lean"], cwd=LEAN, timeout=90, encoding="utf-8",
                          capture_output=True, input="\n".join(records))
    if proc.returncode:
        raise AssertionError(proc.stdout + proc.stderr)
    return [list(map(int, row.split())) for row in proc.stdout.splitlines()]


def labels(code):
    return [NAMES[code[0]], "" if len(code) == 1 else NAMES[code[2]]]


def line(code, body="и ки ло.", arrow="→"):
    if code == "/":
        return ""
    speaker, listener = labels(code)
    heading = f"{speaker} {arrow} {listener}" if listener else speaker
    return heading + ": " + ("жжж." if "!" in code else body)


@unittest.skipUnless((BUILT / "ConversationRoute.olean").exists(), "Build Lean first")
class Routes(unittest.TestCase):
    def test_matrix(self):
        # Exhaust three valid turns over four labels, including broadcasts.
        # Also interrupt every pair transition with a failed turn or a reset.
        turns = [*PAIRS, *NAMES]
        cases = [*product(turns, repeat=3),
                 *product(PAIRS, [p.replace(">", "!") for p in PAIRS], PAIRS),
                 *((a, "/", b, b[::-1]) for a, b in product(PAIRS, repeat=2))]
        expected = sources_in_lean([" ".join(c) for c in cases])
        actual = group([["\n".join(line(code) for code in c)] for c in cases])
        self.assertEqual(len(cases), 5968)
        for case, refs, (rows, _) in zip(cases, expected, actual, strict=True):
            for code, ref, row in zip((s for s in case if s != "/"), refs, rows, strict=True):
                self.assertEqual(row[:3], [*labels(code), ref], case)
                if "!" in code:
                    self.assertNotEqual(row[3], "ok", case)
                else:
                    self.assertEqual(row[3], "ok", case)

    def test_quote_boundaries(self):
        # Same labels inside and outside. The words of the two questions
        # are different, so a cross-boundary reading would change the answer.
        quote = "«Лия → Аня: эмбо а ри?\nАня → Лия: там.»"
        cases = [
            ("A>B C>D [ B>A A>B ] B>A",
             f"Аня → Лия: эмкуа а ки лу?\nМия → Том: и мит тэ {quote} эт.\nЛия → Аня: тив.",
             ["ok", "и ки лу куа тив."]),
            ("A>B [ B>A A>B ] B!A",
             f"Аня → Лия: {quote}\nЛия → Аня: тив.", ["context", None]),
            ("A>B [ A>B ] B!A",
             "Аня → Лия: и мит тэ «Аня → Лия: эмбо а ри?» эт.\nЛия → Аня: тив.",
             ["context", None]),
            ("A>B C!D [ B!A ] B>A",
             "Аня → Лия: эмбо а ри?\nМия → Том: «Лия → Аня: тив.»\nЛия → Аня: там.",
             ["ok", "и ри ин там."]),
            ("A>B C>D [ A>B [ B>A ] B>A ] B>A",
             "Аня → Лия: эмбо а ри?\nМия → Том: «Аня → Лия: «Лия → Аня: а ки эм?»\n"
             "Лия → Аня: и ки.»\nЛия → Аня: там.", ["ok", "и ри ин там."]),
        ]
        expected = sources_in_lean([record for record, _, _ in cases])
        actual = group([[text, True] for _, text, _ in cases])
        for (record, text, reply), refs, (rows, _) in zip(cases, expected, actual, strict=True):
            codes = [s for s in record.split() if s not in ("[", "]")]
            for code, ref, row in zip(codes, refs, rows, strict=True):
                self.assertEqual(row[:3], [*labels(code), ref], text)
            self.assertEqual(rows[-1][3:5], reply, text)
            if quote in text:
                self.assertEqual(rows[-2][3:5], ["ok", "и ри ин там."], text)
            if "B!A ]" in record:
                self.assertEqual(rows[-2][3:5], ["context", None], text)


class GroupAnswers(unittest.TestCase):
    def test_explicit_listener(self):
        cases = [
            ("Аня → Лия: эмкуа ки лу?", "ok", "эмкуа а ки лу?"),
            ("Аня: эмкуа ки лу?", "outside", None),
            ("Аня: а ки эм?", "context", None),
            ("Аня: и ки куа а.", "context", None),
            ("Аня → аНя: и ки.", "outside", None),
            ("Аня: а мит тэ «Лия → Мия: и ки.» эт.", "context", None),
            ("Аня: и мит тэ «Лия → Мия: а ки эм?» эт.", "ok", None),
        ]
        rows = group([[text, True, True] for text, _, _ in cases])
        for (text, status, expanded), (turns, _) in zip(cases, rows, strict=True):
            self.assertEqual(turns[0][3:5], [status, expanded], text)
            if status != "ok":
                self.assertIsNone(turns[0][5], text)

    @unittest.skipUnless(all((BUILT / f"{m}.olean").exists() for m in READERS), "Build Lean first")
    def test_typed_replies(self):
        # Carry over the complete two-person comparison. A second pair
        # inserts its own question between the intended question and reply.
        cases = [*spatial(), *transfers(), *polarity()]
        texts = []
        for family, questions, reply, _ in cases:
            first = [line("A>B", " ".join(q+"?" for q in questions))] if questions else []
            text = "\n".join([*first, line("C>D", "эмбо а ри?", "->"), line("B>A", reply+".")])
            texts.append([text, False, False, family == "modalShared"])
        expected = typed(cases)
        for case, forms, (rows, _) in zip(cases, expected, group(texts), strict=True):
            self.assertEqual(bool(forms), case[-1], case)
            _, _, source, status, expanded, _ = rows[-1]
            if forms:
                self.assertEqual((source, status), (1, "ok"), case)
                self.assertIn(expanded, forms, case)
            else:
                self.assertEqual((status, expanded), ("context", None), case)

    def test_speaker_and_interruptions(self):
        cases = [
            ("Аня → Лия: эмкуа ки лу?", "и ки лу куа тив.", "тив."),
            ("Аня: эмкуа ки лу?", None, "тив."),
            ("Аня → Лия: эмбо а ри?\nАня → Лия: эмкуа а ки лу?", "и ки лу куа тив.", "тив."),
            ("Аня → Лия: эмбо а ри?\nМия: малу.", "и ри ин тив.", "тив."),
            ("Аня → Лия: эмбо а ри?\nАня: малу.", None, "тив."),
            ("Аня → Лия: эмбо а ри?\nМия → Аня: эмкуа а ки лу?", None, "тив."),
            ("Аня → Лия: эмбо а ри?\nЛия → Мия: эмкуа а ки лу?", None, "тив."),
            ("Аня → Лия: эмбо а ри?\nЛия → Аня: жжж.", None, "тив."),
            ("Аня → Лия: эмбо а ри?\n", None, "тив."),
            ("Аня → Лия: эмбо а ри? эмкуа а ки лу?", None, "тив."),
            ("Аня → Лия: эмбо а ри? эмкуа а ки лу?", "и ки лу куа тив.", "куа тив."),
        ]
        texts = [[prev + "\n" + line("B>A", reply)] for prev, _, reply in cases]
        for case, (rows, _) in zip(cases, group(texts), strict=True):
            full = case[1]
            self.assertEqual(rows[-1][3:5], ["ok" if full else "context", full], case)

    def test_replay(self):
        text = ("Аня → Лия: эмбо а ри?\nМия -> Том: эмкуа а ки лу?\n"
                "Лия → Аня: и ри ин тив.\nТом -> Мия: и ки лу куа там.")
        (initial, shorter), = group([[text, False, True]])
        self.assertEqual([r[5] for r in initial[-2:]], ["тив.", "там."])
        (after, _), = group([[shorter]])
        self.assertEqual([r[:3] for r in initial], [r[:3] for r in after])
        self.assertEqual([r[4] for r in after[-2:]], ["и ри ин тив.", "и ки лу куа там."])


if __name__ == "__main__":
    unittest.main()
