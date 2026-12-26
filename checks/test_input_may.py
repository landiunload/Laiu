"""MAY. Two modalities vs one world for two movements, plus corpus boundary checks."""
from itertools import product
from hashlib import sha256
import subprocess
import unittest

import pud_laiu as pud

ROOT = pud.ROOT
BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/MayFrame.olean"
STOCK = pud.inventory()
PERSONS = {w: d.get("alias", w) for w, d in STOCK.items()
           if d.get("theme") == "Местоимения" and d["group"] in ("Местоимения", "Ясные формы")}

JS = """
global.window = {};
for (const name of ['Атлас/data','Письмо/input_check','Письмо/input_links']) require('./'+name+'.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const main = window.inputLinks.prepare(stock);
const parse = window.inputLinks.prepareMay(stock);
for (const line of require('node:fs').readFileSync(0,'utf8').trimEnd().split(/\\r?\\n/)) {
  const tokens = check(line), r = parse(tokens);
  if (!r) {console.log('reject'); continue;}
  if (main(tokens) || r.kind !== 'statement') throw Error(line);
  const words = ts => ts.map(t => stock[t.word].alias || t.word).join(' ');
  const intervals = r.parts.map(([label,i,j]) => tokens.slice(i,j+1));
  if (words(intervals.flat()) !== words(tokens)) throw Error(line);
  const sides = r.parts.flatMap(([label],i) =>
    ['Первое событие','Второе событие'].includes(label) ? [words(intervals[i])] : []);
  const joint = r.parts[0][0] === 'Общая возможность';
  if (!r.notes.some(s => s.includes(joint ? 'один вариант' : 'по отдельности'))) throw Error(line);
  console.log([joint?'joint':'each',...sides,words(tokens)].join('|'));
}
"""


def run(cmd, rows, cwd):
    result = subprocess.run(cmd, input="\n".join(rows) + "\n", cwd=cwd,
                            encoding="utf-8", capture_output=True, timeout=100)
    if result.returncode:
        raise AssertionError((result.stderr + result.stdout)[:800])
    return result.stdout.splitlines()


def lean(rows):
    return run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                "../checks/input_may.lean"], rows, ROOT / "Lean")


def samples():
    assert len(PERSONS) == 19
    def pairs(a, b):
        left = " ".join(PERSONS.get(w, w) for w in a.split())
        right = " ".join(PERSONS.get(w, w) for w in b.split())
        for scope, template in [("joint", "эли тэ {} на {} эт"), ("each", "эли {} на эли {}")]:
            yield template.format(a, b), "|".join((scope, left, right, template.format(left, right)))
        for template in ("эли {} на {}", "эли тэ {} на {}",
                         "эли тэ {} на эли {} эт", "эли {} на ли эли {}"):
            yield template.format(a, b), "reject"

    for p, q in product(PERSONS, repeat=2):
        yield from pairs(p + " ки лу", q + " ли роки ло")
    for v, time, phase, role in product(("ки", "ру", "роки"), ("", " ло", " лэ", " лу"),
                                        ("", "ли ", "тиа ", "ли нэо "), ("", " эн ти", " куа там", " ин тив")):
        yield from pairs("а " + phase + v + time + " ка" + role, "о ру лэ")
    for bad in ("а тэ у ки эт", "а нум ил", "а ли ли ки", "а ки куа а", "а ки эм", "ки", "тэр ки"):
        yield "эли тэ о ки на " + bad + " эт", "reject"
        yield "эли о ки на эли " + bad, "reject"


class Possibility(unittest.TestCase):
    @unittest.skipUnless(BUILT.is_file(), "Build Lean first")
    def test_blind_readings(self):
        source = pud.CORPUS / "may-readings.tsv"
        self.assertEqual(sha256(source.read_text(encoding="utf-8").encode()).hexdigest(),
                         "e3bf2405bab7f813f216bce4a7b4285541451c3062a1f1f2bcc128f491e8afe7")
        rows = list(pud.read(source, "form base_sign base_reading guided_sign guided_reading"))
        texts = [row[0] for row in rows]
        self.assertEqual(len(set(texts)), 12)
        actual = run(["node", "-e", JS], texts, ROOT)
        self.assertEqual(actual, lean(texts))
        groups = {"joint": [], "each": [], "reject": []}
        for (text, base, _, guided, _), output in zip(rows, actual, strict=True):
            scope = output.split("|")[0]
            groups[scope].append(text)
            if scope == "reject":
                self.assertEqual((base, guided), ("не следует", "неясно"))
            else:
                target = "да" if scope == "joint" else "не следует"
                self.assertEqual((base, guided), (target, target))
        for key, totals in [("joint", (5, 63, 111)), ("each", (5, 63, 106)), ("reject", (2, 21, 36))]:
            words = "".join(groups[key]).replace(" ", "")
            self.assertEqual((len(groups[key]), sum(c in pud.VOWELS for c in words), len(words)), totals)

    def test_equal_events_distinct_scope(self):
        cases = dict(samples())
        self.assertEqual(len(cases), 3332)
        self.assertEqual(sum(r != "reject" for r in cases.values()), 1106)
        for text, value in zip(cases, run(["node", "-e", JS], cases, ROOT), strict=True):
            self.assertEqual(value, cases[text], text)

    @unittest.skipUnless(BUILT.is_file(), "Build Lean first")
    def test_typed_readings(self):
        cases = dict(samples())
        for text, value in zip(cases, lean(cases), strict=True):
            self.assertEqual(value, cases[text], text)

    @unittest.skipUnless(BUILT.is_file(), "Build Lean first")
    def test_scope_boundaries_only(self):
        deck = pud.build()
        cards = pud.revisions(deck, pud.CORPUS / "pud-stance.tsv")
        inputs, expected = [], []
        for c in cards.values():
            ws = [w for w in pud.TOKEN.findall(c.form) if w != " "]
            ws = ["name" if w.startswith("‹") else w for w in ws]
            inputs.append("# " + " ".join(ws))
            spans, stack = [], []
            for i, w in enumerate(ws):
                if w == "тэ":
                    stack.append(i)
                elif w == "эт":
                    start = stack.pop()
                    if start and ws[start-1] == "эли":
                        spans.append((len(stack), start-1, i))
            self.assertEqual(stack, [])
            self.assertEqual([s[0] for s in spans], {66:[2], 208:[0], 479:[0]}.get(c.position, []))
            if c.position == 66:
                self.assertEqual(ws[spans[0][2]+1:], ["эт", "эм", "эт", "."])
            if c.position in (208, 479):
                self.assertEqual(ws[spans[0][2]+1:][:2], [".", "эна" if c.position == 208 else "им"])
            expected.append("|".join(["ranges"] + ["%d:%d:%d" % s for s in sorted(spans, key=lambda x:x[1])]))
        self.assertEqual(lean(inputs), expected)


if __name__ == "__main__":
    unittest.main()
