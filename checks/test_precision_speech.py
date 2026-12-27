"""Independent contrasts and cross-language agreement on words, scope and years."""
from itertools import product
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest

from expression_persons import CLEAR, PEOPLE
from precision_speech import Clause, Context, Message, parse
from pud_laiu import CORPUS, ROOT, glossary
from sense_frequency import VOWELS, inventory


BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/Precision.olean"
REJECT = (
    "", "эли", "им о ки лу.", "им, о ки лу", "им о ки лу а мит лу",
    "эли им о ки лу, и мит лу", "им о ки лу, эли", "им о ки лу, , и мит лу",
    "мэн тэпоум о ки ло", "тэпоум, о ки ло", "мэн, о ки ло", "о эли ки",
    "эли эли о ки", "о тил лу тил", "о тил тил лу ки", "о тил лу тил ки ки",
    "о тил лу лип ки", "о тил лу ки мит", "о тил лу ки лу", "о ки лу лэ",
    "о лу ки", "ки лу", "о мит лу ин", "о мит лу ин то", "о мит лу ин воу тумо",
    "о мит лу ин то во тумо", "о мит лу ин то тумо ин во тумо",
    "о мит лу ин китик тумо", "о мит лу ин ит тумо", "о мит лу ин ит нэ тумо",
    "о мит лу ин ит катики тумо", "о мит лу ин ит ото китик тумо",
    "о мит лу ин ит китик китик тумо", "о мит лу ин ит китик нэ тумо",
    "о мит лу ин ит китик тумо эт", "о мит лу ин ит китик", "о мит лу ин ит ото нулэс",
    "о мит лу ин ит тумо тумо", "им о ки лу, мэн тэпоум эли и ки", "о тил лу бла",
)

# The Lean driver projects typed fields before and after transfer. No sentence
# or expected reading is included in it.
DRIVER = """
import Laiu.Precision
open Laiu.Precision

def ctx : Context
  | .near => [⟨2026,by decide⟩]
  | .far => [⟨2024,by decide⟩, ⟨2025,by decide⟩]

def what : Clause → String
  | .simple p a t => String.intercalate "/" [p.word,a.word,t.words.headD "","","plain"]
  | .modal f =>
    let scope := match f.scope with
      | .modal => "modal"
      | .action => "action"
      | .plain => "plain"
    String.intercalate "/" [f.who.word,f.act.word,f.time.words.headD "",f.op.word,scope]

def inspect (ws : Words) : String := Id.run do
  let some m := parse ws | return "-"
  let date := match m.year with
    | .absent => ""
    | .point .near => "то"
    | .point .far => "во"
    | .named y => toString y.val
  let year := match expand ctx ws with
    | none => "?"
    | some msg => String.intercalate " " msg.year.words
  return String.intercalate "|" [what m.claim, (m.condition.map what).getD "",
    toString m.estimate, toString m.possible, date, year, toString (assertedAction m).isSome]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect (row.trimAscii.toString.splitOn " "))
"""


def independent_forms():
    """Enumerate verb tails independently of the Python and Lean renderers."""
    aliases = dict(zip(PEOPLE, PEOPLE))
    aliases.update(zip(CLEAR.values(), PEOPLE))
    for (form, person), verb, tense in product(aliases.items(), ("ки", "мит", "киран"), ("", " ло", " лэ", " лу")):
        yield f"{form} {verb}{tense}", Clause(person, verb, tense.strip())
        for op in ("ми", "лип", "тал", "тил", "мэру"):
            for scope, body in (("plain", verb), ("modal", f"{op} {verb}"), ("action", f"{verb} {verb}")):
                yield f"{form} {op}{tense} {body}", Clause(person, verb, tense.strip(), op, scope)


def combinations():
    for guard, source, possible, action, year in product(
            ("", "им а мит лу, ", "им эмэ лип ло ки ки, "),
            ("", "мэн тэпоум, "), ("", "эли "),
            ("о ки ло", "и тил лу киран", "и тил лу тил киран", "и тил лу киран киран"),
            ("", " ин то тумо", " ин во тумо", " ин ит китик китим ото тумо", " ин ит кати тумо")):
        yield guard + source + possible + action + year


def projection(c):
    return "/".join([c.who, c.verb, c.tense, c.mode, c.continuation])


def description(msg):
    full = msg.expand(Context(frozenset({2026}), frozenset({2024, 2025})))
    year = "?" if full is None else full.render().removesuffix(".").partition(" ин ")[2]
    return "|".join([projection(msg.claim), projection(msg.condition) if msg.condition else "",
                     str(msg.estimate).lower(), str(msg.possible).lower(), str(msg.year or ""),
                     "ин " + year if year not in ("?", "") else year,
                     str(msg.asserted_action() is not None).lower()])


class PrecisionSpeech(unittest.TestCase):
    def test_orders(self):
        forms = dict(independent_forms())
        self.assertEqual(len(forms), 3648)
        for text, body in forms.items():
            parsed = parse(text)
            self.assertEqual(parsed, Message(body), text)
            self.assertEqual(parse(parsed.render()), parsed)
        for text in REJECT:
            self.assertIsNone(parse(text), text)

    def test_minimal_pairs(self):
        self.assertEqual(parse("о ки лу.").asserted_action(), (Clause("о", "ки", "лу"), None))
        for text in ("эли о ки лу.", "мэн тэпоум, о ки лу.", "им а мит лу, о ки лу.", "о тил лу ки."):
            self.assertIsNone(parse(text).asserted_action())
        expected = Message(Clause("и", "киран", "лу", "тил", "modal"), Clause("о", "ки", "ло"),
                           estimate=True, possible=True, year="во")
        self.assertEqual(parse("им о ки ло, мэн тэпоум, эли и тил лу тил киран ин во тумо."), expected)
        self.assertEqual(parse("и тил лу киран киран").claim.continuation, "action")
        self.assertEqual(parse("и тил лу киран").claim.continuation, "plain")
        self.assertIn("тил лу тил киран", (CORPUS / "pud-repeat.tsv").read_text(encoding="utf-8"))

    def test_context_switch(self):
        direct = parse("о мит ло ин ит китик китим ото тумо.")
        self.assertEqual(direct.year, 2025)
        original = Context(frozenset({2026}), frozenset({2025}))
        other = Context(frozenset({2024}), frozenset({2023}))
        short = direct.refer(original, "во")
        self.assertEqual(short.render(), "о мит ло ин во тумо.")
        self.assertEqual(short.expand(original), direct)
        self.assertEqual(short.expand(other).year, 2023)
        self.assertEqual(short.expand(original).expand(other), direct)
        self.assertEqual(direct.refer(original, "то"), direct)
        self.assertIsNone(short.expand(Context()))
        self.assertEqual(parse("и ки ло").expand(Context()), parse("и ки ло"))
        for side in ("то", "во"):
            pair = frozenset({2024, 2025})
            ctx = Context(pair, pair)
            self.assertIsNone(parse(f"о мит ло ин {side} тумо").expand(ctx))
            for n in pair:
                msg = Message(direct.claim, year=n)
                self.assertEqual(msg.refer(ctx, side), msg)
        with self.assertRaises(ValueError):
            direct.refer(original, "воу")
        with self.assertRaises(ValueError):
            short.refer(original, "то")

    def test_calendar(self):
        for n in range(1, 10000):
            expected = Message(Clause("э", "мит", "ло"), year=n)
            self.assertEqual(parse(expected.render()), expected)
        for invalid in (False, 0, 10000, -2, "2024"):
            with self.assertRaises(ValueError):
                Message(Clause("о", "ки"), year=invalid)

    def test_examples(self):
        note = (CORPUS / "Точность речи.md").read_text(encoding="utf-8")
        rows = re.findall(r"^\| `([^\x60]+\.)` \| [^|]+ \| [^|]+ \| (\d+) \| (\d+) \|$", note, re.M)
        self.assertGreaterEqual(len(rows), 10)
        stock = inventory().keys() | glossary().keys()
        for text, count, beats in rows:
            self.assertEqual(parse(text).render(), text)
            words = re.findall(r"[а-я]+", text)
            self.assertFalse(set(words) - stock)
            self.assertEqual(len(words), int(count))
            self.assertEqual(sum(c in VOWELS for c in text), int(beats))

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.Precision")
    def test_lean(self):
        cases = dict.fromkeys((text for text, _ in independent_forms()))
        cases.update(dict.fromkeys(combinations()))
        self.assertEqual(len(cases), 3888 - 4)
        for text in cases:
            msg = parse(text)
            self.assertIsNotNone(msg, text)
            self.assertEqual(parse(msg.render()), msg)
            cases[text] = description(msg)
        cases.update(dict.fromkeys(REJECT, "-"))
        with TemporaryDirectory() as temp:
            path = Path(temp) / "Probe.lean"
            path.write_text(DRIVER, encoding="utf-8")
            payload = "".join(text.replace(",", " ,") + "\n" for text in cases)
            run = subprocess.run(["lake", "env", "lean", "--run", str(path)], cwd=ROOT / "Lean",
                                 capture_output=True, timeout=100, encoding="utf-8", input=payload)
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (text, want), got in zip(cases.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(got, want, text)
