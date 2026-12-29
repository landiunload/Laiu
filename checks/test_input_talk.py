"""Compare the conversation and story readers with independent Lean readings."""
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
import unittest

import core_input
import standard
from expression_persons import PEOPLE

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu"
READERS = ("SpatialAnswers", "TransferAnswers", "ConditionalReplies", "ModalReplies", "NarrativeSubject")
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
let samePlace = false, confirmed = false;
const talk = window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact,
  sharedPlace:()=>samePlace,sameReferent:()=>confirmed});
const results = cases.map(([text,two=true,offer=false,shared=false,same=false]) => {
  samePlace = shared;
  confirmed = same;
  const result = talk.read(text,two,false,offer);
  if (result.error) throw Error(text+' '+result.error);
  const last = result.turns.at(-1).rows.at(-1);
  confirmed = false;
  const after = offer && last.short ? talk.read(result.shorter,two,false,false).turns.at(-1).rows.at(-1) : {};
  return [last.reading,last.expanded||null,last.short||null,after.expanded||null];
});
process.stdout.write(JSON.stringify(results));
"""


@lru_cache(maxsize=1)
def sources():
    # Project the actual source readers in memory, without writing or
    # importing a previously generated website or a DOM.
    files = core_input.files()
    scripts = {name: files[f"Письмо/{name}.js"].decode("utf-8")
               for name in (*core_input.READERS, *core_input.MODULES) if name != "input_page"}
    return {"Атлас/data.js": standard.atlas().decode("utf-8"), **scripts}


def browser(cases):
    data = json.dumps({"sources": sources(), "cases": cases}, ensure_ascii=False)
    output = subprocess.run(["node", "-e", SCRIPT], input=data, encoding="utf-8",
                            cwd=ROOT, timeout=60, stdout=subprocess.PIPE, check=True)
    return json.loads(output.stdout)


def lean(records):
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                           "../checks/talk_answers.lean"], cwd=LEAN, timeout=90, encoding="utf-8",
                          capture_output=True, input="\n".join(records))
    if proc.returncode:
        raise AssertionError(proc.stdout + proc.stderr)
    return proc.stdout.splitlines()


def typed(cases):
    records = [f"{family}|{';'.join(questions)}|{reply.replace(',', '')}"
               for family, questions, reply, _ in cases]
    return [() if s == "-" else tuple(form.replace(" ,", ",") + "." for form in s.split("|"))
            for s in lean(records)]


def words(*items):
    return " ".join(filter(None, items))


def spatial():
    # Location, goal and origin cannot be substituted for each other.
    for (q, role), actor, verb, time, place, marker in product(
            (("эмбо", "ин"), ("эмкуа", "куа"), ("эмэн", "эн")), ("а", ""),
            ("ки", "ру", "роки"), ("", "ло", "лэ", "лу"), ("тив", "там", "ти"),
            ("", "ин", "куа", "эн")):
        yield "spatial", [words(q, actor, verb, time)], words(marker, place), marker in ("", role)
    for actor, time, answer in product(("а", "", "у", "о"), ("", "ло", "лэ", "лу"), ("тив", "ин там")):
        yield "spatial", [words("эмбо", actor, "ри", time)], answer, True
    for first, second, answer, accepted in [
            ("эмбо а ри", "эмкуа ки лу", "тив", False),
            ("эмбо а ри", "эмкуа ки лу", "куа тив", True),
            ("эмбо а ри", "эмкуа ки лу", "ин тив", True),
            ("эмкуа а ки лу", "эмкуа ки лу", "тив", True),
            ("эмкуа а ки лу", "эмкуа ки ло", "куа тив", False),
            ("эмбо а ри", "эмбо о ри", "тив", False)]:
        yield "spatial", [first, second], answer, accepted


def transfers():
    # Only the role carried over from the question changes perspective.
    # A new pronoun is already in the respondent's frame of reference.
    for (head, other), actor, known, focus, reply in product(
            (("эмкуа", "эн"), ("эмэн", "куа")), ("а", ""), ("и", "а", "о", "ила", "ии", "аа", "инэ", "ааа"),
            ("", "бу"), ("и", "а", "у")):
        question = words(head, actor, "ролу му лу ил", other, known, focus)
        yield "transfer", [question], reply, known in ("и", "а", "о", "ила")
    for (head, expected, other), verb, body, person, marker in product(
            (("эмкуа", "куа", "эн"), ("эмэн", "эн", "куа")), ("кэ", "му"),
            ("а VERB лу ил", "VERB ло ка вус", "а ролу VERB лу ил OTHER о",
             "бу а VERB лу ил", "а бу VERB лу ил", "а VERB лу ил бу"),
            ("а", "у"), ("", "куа", "эн")):
        question = words(head, body.replace("VERB", verb).replace("OTHER", other))
        yield "transfer", [question], words(marker, person), marker in ("", expected)


def polarity():
    for actor, negative, action, particle, reply in product(
            ("и", "а", "ила", "о", "у", "ии", "аа", "инэ", "ааа"), ("", "ли"),
            ("ки", "ру лу куа тив", "роки ло ка ин там", "тиа ки лэ эн ти"),
            ("эм", "лам", "лим"), ("ла", "ли")):
        yield "polar", [words(actor, negative, action, particle)], reply, actor not in ("ии", "аа", "инэ", "ааа")
    for actor, question, correction in product(
            ("а", "и", "ила", "аа"), ("ки лу куа тив эм", "ли роки ло ка ин там лам", "ру лим"),
            ("ру", "ли ру", "ру лу", "роки куа ти", "ли ки ло ка ин там", "ки ин тив", "ки ка",
             "тиа ки", "ли нэо ру куа там", "тиа ки лу")):
        yield "correction", [words(actor, question)], correction, actor != "аа"
    for question, reply in product(
            ("ли ки эм", "ки лу куа тив лим", "ила ролу ки лу эм", "а ки ки эм",
             "а му лу ил куа и эм", "и ли му лу вус куа а лам", "и му лу ил бу куа а эм"),
            ("ла", "ли", "ла, малу", "ли, малу")):
        yield "agreement", [question], reply, not (" бу " in question and reply.startswith("ли"))
    for actor, outer, modal, inner, particle, reply in product(
            ("а", "", "и"), ("", "ли"), ("ми", "лип", "тал", "тил", "мэру"), ("ки", "ли ки", "нум лэ"),
            ("эм", "лам", "лим"), ("ла", "ли")):
        yield "modal", [words(actor, outer, modal, inner, particle)], reply, True
    for q, reply in product(("а ми бис и эм", "а лип лу ки эм", "и ми ло нум лэ эм",
                             "а тил ли ки эм", "а тал кэ ил лам"), ("ла", "ли")):
        yield "modal", [q], reply, True
    for shared, actor, place, reply in product((False, True), ("а", ""), ("тоу", "воу"), ("ла", "ли")):
        yield "modalShared" if shared else "modal", [words(actor, "ми ри", place, "эм")], reply, shared
    for family, reply in (("polar", "ла"), ("modal", "ли"), ("transfer", "а"), ("spatial", "тив")):
        yield family, [], reply, False


class TalkAnswers(unittest.TestCase):
    @unittest.skipUnless(all((BUILT / f"{m}.olean").exists() for m in READERS), "Build Lean first")
    def test_typed_replies(self):
        cases = [*spatial(), *transfers(), *polarity()]
        texts = [words(*(q+"?" for q in questions)) + ("\n" if questions else "") + reply + "."
                 for _, questions, reply, _ in cases]
        expected = typed(cases)
        actual = browser([[text, True, False, family == "modalShared"]
                          for text, (family, *_) in zip(texts, cases, strict=True)])
        for case, want, (status, full, *_) in zip(cases, expected, actual, strict=True):
            with self.subTest(case=case):
                # Whether a reading is required is independent of either reader.
                # Two unrecognised answers can never count as a positive match.
                self.assertEqual(bool(want), case[-1])
                if want:
                    self.assertIn(full, want)
                else:
                    self.assertIsNone(full)
                self.assertEqual(status, "ok" if want else "context")

    def test_context_boundaries(self):
        cases = [
            ("а ки эм?\nла.", False), ("эмбо а ри?\nтив.", False),
            ("а ки эм?\n\nла.", True), ("эмкуа ки лу?\n\nкуа тив.", True),
            ("эмбо а ри?\nмалу.\nтив.", True), ("а ки эм? и ки.\nла.", True),
            ("а ки эм? а ру эм?\nла.", True), ("а ки эм? а ли ки эм?\nли.", True),
            ("эмбо а ри? эмбо аа ри?\nтив.", True), ("эмбо а ри? эмкуа аа ки лу?\nтив.", True),
            ("а ки лу эм? аа ки лу эм?\nроки.", True),
            ("а ки лу эм? а ки ло эм?\nроки.", True),
            ("эмкуа а му лу ил? эмэн а кэ ло ил?\nа.", True),
            ("эмбо а ри?\nли.", True), ("а ми ки эм?\nтив.", True), ("ла, малу.", True),
            ("а ки эм?\nмалу.\nла.", True), ("а ки эм?\n\nла, малу.", True),
            ("«а ки эм?»\nла.", True), ("а ки эм?\nла.\nли.", True),
        ]
        for case, (status, full, short, _) in zip(cases, browser(cases), strict=True):
            with self.subTest(case=case):
                self.assertEqual((status, full, short), ("context", None, None))

    def test_speaker_and_known_roles(self):
        cases = {
            "эмэн а му лу ил куа и?\nу.": "и му лу ил эн у куа а.",
            "эмкуа а му лу ил эн и?\nу.": "и му лу ил эн а куа у.",
            "эмкуа а му лу ил? эмэн а кэ ло ил?\nкуа а.": "и му лу ил куа а.",
            "эмкуа а му лу ил? эмэн а кэ ло ил?\nэн а.": "и кэ ло ил эн а.",
            "ми ли ки эм?\nли.": "и ли ми ли ки.",
            "ли ми ки эм?\nли.": "и ми ки.",
            "а ли ки лу лам?\nла.": "и ли ки лу.",
        }
        for text, (status, full, *_) in zip(cases, browser([[s] for s in cases]), strict=True):
            self.assertEqual((status, full), ("ok", cases[text]), text)

    def test_suggest_replay(self):
        pairs = [
            ("эмкуа а ки лу?", "и ки лу куа тив.", "тив."),
            ("эмбо а ри? эмкуа а ки лу?", "и ки лу куа тив.", "куа тив."),
            ("эмбо а ри?", "и ри ин тив.", "тив."),
            ("эмкуа а му лу ил?", "и му лу ил куа а.", "а."),
            ("эмэн а му лу ил куа о?", "и му лу ил эн у куа о.", "у."),
            ("эмкуа а му лу ил эн о?", "и му лу ил эн о куа у.", "у."),
            ("а ки лу куа тив эм?", "и нэо ру лу куа там.", "нэо ру куа там."),
            ("а ки лу эм?", "и ли тиа ру лу куа там.", "ли тиа ру куа там."),
            ("эмбо а ри?", "арун, и ри ин тив.", "арун, тив."),
        ]
        texts = [[q+"\n"+full, True, True] for q, full, _ in pairs]
        for pair, (status, _, short, back) in zip(pairs, browser(texts), strict=True):
            self.assertEqual((status, short, back), ("ok", pair[2], pair[1]), pair)

    def test_feeling_must_still_be_spoken(self):
        (status, _, short, back), = browser([["а мил и эм?\nи мил а.", True, True]])
        self.assertEqual((status, short, back), ("ok", "мил.", "и мил а."))

    def test_move_to_me_keeps_speaker_and_pet_name(self):
        for verb in ("ки", "роки"):
            plain = f"а мо {verb} куа и."
            clause = f"и {verb} куа а."
            labels = ("пипулун", "вимун")
            for name in labels:
                full = f"ла, {name}, {clause}"
                short = f"ла, {name}, {verb}."
                yes, reply, other, alone, broken = browser([
                    [plain + "\n" + full, True, True],
                    [plain + "\n" + short, True, True],
                    [plain + "\nли, " + name + ", " + clause, True, True],
                    [plain + "\n\n" + short, True, True],
                    [plain + "\nла, " + name + " " + verb + ".", True, True],
                ])
                self.assertEqual(yes, ["ok", None, short, full])
                self.assertEqual(reply[:2], ["ok", full])
                self.assertEqual(other, ["ok", None, None, None])
                for row in (alone, broken):
                    self.assertIsNone(row[1])

    def test_how_is_not_how_often(self):
        q = "эмти а вэл и?\n"
        answers = ("мулому.", "нутану.", "и вэл а нутану.", "ну та ну.", "му ло му.", "мулом у.")
        soft, rare, full, other, *broken = browser([[q + answer, True, True] for answer in answers])
        self.assertEqual(soft[:2], ["ok", "и вэл а мулому."])
        self.assertEqual(rare[:3], ["outside", None, None])
        self.assertEqual(full[:3], ["ok", None, None])
        # Without word breaks, these alternatives can sound identical.
        self.assertEqual(answers[1], answers[3].replace(" ", ""))
        self.assertEqual(other[:3], ["ok", None, None])
        for text, row in zip(answers[4:], broken, strict=True):
            self.assertEqual(answers[0], text.replace(" ", ""))
            self.assertEqual(row[:3], ["outside", None, None])

    def test_how_keeps_the_adverb_ending_in_an_isolated_reply(self):
        q = "эмти а ки лу?\n"
        full, clause, word, root = browser([[q + answer, True, True] for answer in
                                          ("и ки лу лику.", "и ки лу лик.", "лику.", "лик.")])
        self.assertEqual(full, ["ok", None, "лику.", "и ки лу лику."])
        for row in (clause, word):
            self.assertEqual(row[:2], ["ok", "и ки лу лику."])
        self.assertEqual(root[1:3], [None, None])

    def test_how_only_recovers_a_single_opening_exchange(self):
        q = "Mia → Lia: эмти а вэл лу и?"
        a = "Lia → Mia: мулому."
        texts = [q + "\n" + a, q + "\nLia → Rin: мулому.", q + "\nRin → Mia: мулому.",
                 q + "\nLia → Mia: #1 мулому.", q + "\n\n" + a, q + "\nLia → Mia: мали.\n" + q + "\n" + a,
                 q + "\nLia → Mia: «мулому.»"]
        direct, *blocked = browser([[s, "group", True] for s in texts])
        self.assertEqual(direct[:2], ["ok", "и вэл лу а мулому."])
        for text, row in zip(texts[1:], blocked, strict=True):
            self.assertEqual(row[1:3], [None, None], text)

    def test_permission_only_answers_the_first_speaker(self):
        q = "Mia → Lia: и тал ру куа а эм?"
        a = "Lia → Mia: ла. тал."
        group = [q + "\n" + a, q + "\nLia → Rin: ла. тал.", q + "\nRin → Mia: ла. тал.",
                 q + "\nLia → Mia: #1 ла. тал.", q + "\n\n" + a, q + "\nLia → Mia: мали.\n" + q + "\n" + a]
        direct, *blocked = browser([[s, "group", True] for s in group])
        self.assertEqual(direct[:2], ["ok", "а тал ру куа и."])
        for text, row in zip(group[1:], blocked, strict=True):
            self.assertEqual(row[1:3], [None, None], text)
        for verb in ("ки", "ру", "роки"):
            opening = f"пувалун, и тал {verb} куа а эм?\n"
            full = f"ла, вимун, а тал {verb} куа и!"
            answer = "ла, вимун, тал!"
            ready, decoded, quote = browser([[opening + s, True, True] for s in (full, answer, "«" + answer + "»")])
            self.assertEqual(ready, ["ok", None, answer, full])
            self.assertEqual(decoded[:2], ["ok", full])
            self.assertEqual(quote[1:3], [None, None])

    def test_joint_invitation_keeps_the_pause_and_people(self):
        for question in ("а ми ки эм?", "ми ки эм?", "и тал ки лан а эм?"):
            forms = ["ла, ила мо!", "ла ила мо!", "ла, иламо!", "ла, илам о!", "ла, илам оо!",
                     "ла, илам мо!", "ла, ил ам о!", "ила мо!", "ла, ила!"]
            good, *bad = browser([[question + "\n" + form, True, True] for form in forms])
            self.assertEqual(good[:2], ["ok", "ла, ила мо ки!"])
            for fragment, row in zip(forms[1:], bad, strict=True):
                self.assertNotEqual(row[0], "ok", fragment)
                self.assertIsNone(row[1], fragment)

    def test_sight_needs_the_same_visible_subject(self):
        for question in ("пи ну эм?", "арун, пи ну эм?"):
            forms = ["ла. ну сим!", "ла. ар сим!", "ла. сим ну!", "ла ну сим!",
                     "ла. ну ин тив!", "ла. ну куа тив!", "ла. ну сим эм?"]
            rows = browser([[question + "\n" + form, True, True] for form in forms])
            self.assertEqual(rows[0][:2], ["ok", "ну ри сим!"])
            self.assertEqual(rows[4][:2], ["ok", "ну ри ин тив!"])
            for index in (1, 2, 3, 5, 6):
                self.assertNotEqual(rows[index][0], "ok", forms[index])
                self.assertIsNone(rows[index][1], forms[index])

    def test_presence_is_current_and_local(self):
        for opening, short, full in [
            ("а мо ри лан и рэв пур.", "ри тоу.", "и ри тоу."),
            ("а тун лу и эм?", "ла, ри тоу.", "ла, и ри тоу."),
        ]:
            cases = [[opening + "\n" + short, True, True, shared] for shared in (True, False)]
            cases.append([opening + "\n" + full, True, True, False])
            accepted, unknown, keep = browser(cases)
            self.assertEqual(accepted[:2], ["ok", full])
            self.assertNotEqual(unknown[0], "ok")
            self.assertIsNone(unknown[1])
            self.assertIsNone(keep[2])

    def test_story_topic_requires_a_new_answer(self):
        # The request assigned the storyteller. It did not supply the topic,
        # so a third turn may still accept or reject the proposed topic.
        opening = "а мо мит мэра куа и.\n"
        for topic in ("ну", "вумипо", "випуна"):
            short = f"лэм {topic} эм?"
            full = "и мит мэра куа а " + short
            cases = [opening + question + "\n" + answer for question, answer in product((short, full), ("ла.", "ли."))]
            rows = browser([[s, True, True] for s in cases])
            self.assertEqual([r[:2] for r in rows], [
                ["ok", f"а мит мэра куа и лэм {topic}."], ["ok", f"а ли мит мэра куа и лэм {topic}."]] * 2)
        held = browser([["мо мит мэра куа и.\nи мит мэра куа а лэм " + w + " эм?", True, True]
                        for w in ["ир", "ил", "ти", "вубан", "мибом"]])
        for row in held:
            self.assertEqual(row[:3], ["ok", None, None])

    def test_suggestions_keep_corrections(self):
        # A local grammatical contraction may still be safe, but stripping
        # the answer down to a slot would silently accept the wrong premise.
        pairs = [
            ("эмкуа а ки лу?", "и ки ло куа тив."),
            ("эмкуа а ки лу?", "о ки лу куа тив."),
            ("эмкуа а ки лу? эмкуа а ки ло?", "и ки ло куа тив."),
            ("эмбо а ри? эмбо о ри?", "и ри ин тив."),
            ("эмэн а му лу ил куа о?", "и му лу ил эн у куа и."),
            ("эмкуа а му лу ил?", "и му ло ка ил куа а."),
            ("эмкуа а му лу ил?", "и му лу вус куа а."),
            ("а ми ли ки эм?", "и ми ки."),
            ("а мил и эм?", "и мил о."),
            ("а мил и эм?", "и мил ло а."),
        ]
        texts = [[q+"\n"+full, True, True] for q, full in pairs]
        for pair, (status, _, short, back) in zip(pairs, browser(texts), strict=True):
            self.assertEqual(status, "ok", pair)
            if short:
                self.assertEqual(back, pair[1], pair)
                self.assertIn(short.split()[0], ("и", "о"), pair)


@unittest.skipUnless((BUILT / "NarrativeSubject.olean").exists(), "Build Lean first")
class Narrative(unittest.TestCase):
    def test_motion(self):
        # All 13 × 13 subject transitions with independent polarity, phase,
        # verb, tense and result. Lean parses each complete second sentence.
        cases = [(p, q, words(neg, phase, verb, tense, result))
                 for p, q, neg, phase, verb, tense, result in product(
                     PEOPLE, PEOPLE, ("", "ли"), ("", "тиа", "нэо"), ("ки", "ру", "роки"),
                     ("", "ло", "лэ", "лу"), ("", "ка"))]
        refs = lean([f"motion|{p} ки ло .|{q} {body} ." for p, q, body in cases])
        full = browser([[f"{p} ки ло. {q} {body}.", False, True, False, True]
                        for p, q, body in cases])
        withheld, bare, shortened = [], {}, set()
        for (p, q, body), ref, row in zip(cases, refs, full, strict=True):
            actor, compact, reading = ref.replace(" .", ".").split("|")
            status, expanded, offer, back = row
            text = f"{p} ки ло. {q} {body}."
            explicit = f"{q} {body}."
            self.assertEqual(actor, p if p in ("у", "о", "э") else "-", text)
            self.assertEqual(compact, f"{body}." if actor == q else explicit, text)
            self.assertEqual((status, expanded), ("ok", None), text)
            if compact != explicit:
                withheld.append(text)
            if offer:
                # Another contraction (e.g. of phase) may keep the subject.
                # A competing reading may also suppress the suggestion.
                self.assertEqual(back, explicit, text)
                if offer.split()[0] != q:
                    self.assertEqual(offer, compact, text)
                    shortened.add(q)
            # Readers cannot know q. Dropping it must yield the same reading
            # for all 13 originals, even when it would change the referent.
            key = f"{p} ки ло. {body}."
            expected = ("context", None) if actor == "-" else ("ok", reading)
            self.assertEqual(bare.setdefault(key, expected), expected, text)
        self.assertEqual((len(cases), len(withheld), len(bare)), (24336, 432, 1872))
        self.assertEqual(shortened, {"у", "о", "э"})

        # No confirmation from the writer. Independent contractions are fine.
        rows = browser([[text, False, True] for text in withheld])
        for text, (status, _, offer, back) in zip(withheld, rows, strict=True):
            self.assertEqual(status, "ok", text)
            if offer:
                self.assertEqual(offer.split()[0], text.split()[0], text)
                self.assertEqual(back, text.split(". ")[1], text)
        rows = browser([[text, False] for text in bare])
        for (text, expected), (status, expanded, _, _) in zip(bare.items(), rows, strict=True):
            self.assertEqual((status, expanded), expected, text)

    def test_context(self):
        # The source supplies only the current paragraph to Lean. JS must
        # locate its boundary in the original text, including blank lines.
        cases = [
            ("о ки ло.", "о нум нэпу.", True),
            ("о ки ло.", "о ли роки лу.", True),
            ("о ки ло. о нум нэпу.", "о пи мулом пува.", True),
            ("о ки ло. у ки лу.", "у ли роки лу.", True),
            ("о сэ пи ло.", "о ли роки лу.", True),
            ("о ки куа а.", "о ли роки лу.", False),
            ("о ки куа авэ.", "о ли роки лу.", False),
            ("о сэ пи ло рэн ир.", "о ли роки лу.", False),
            ("о ки эм?", "о ли роки лу.", False),
            ("а мо ки.", "о ли роки лу.", False),
            ("о ки ло.\n", "о ли роки лу.", False),
            ("о ки ло.\n\n", "о ли роки лу.", False),
            ("о ки ло.", "а мо ки.", False),
        ]

        def tokens(text):
            return text.rsplit("\n", 1)[-1].replace(".", " .").replace("?", " ?")

        refs = lean([f"story|{tokens(prev)}|{tokens(full)}" for prev, full, _ in cases])
        writing = browser([[prev+" "+full, False, True, False, True] for prev, full, _ in cases])
        listening = browser([[prev+" "+full.split(" ", 1)[1], False] for prev, full, _ in cases])
        for case, ref, written, heard in zip(cases, refs, writing, listening, strict=True):
            prev, full, safe = case
            _, compact, reading = ref.replace(" .", ".").split("|")
            self.assertEqual(compact != full, safe, case)
            self.assertEqual(written[0], "ok", case)
            if safe:
                self.assertEqual(written[2:], [compact, full], case)
                self.assertEqual(heard[:2], ["ok", reading], case)
            else:
                self.assertIsNone(written[2], case)
                self.assertEqual(reading, full.split(" ", 1)[1], case)
                self.assertIsNone(heard[1], case)
                if reading != "мо ки.":
                    self.assertEqual(heard[0], "context", case)


if __name__ == "__main__":
    unittest.main()
