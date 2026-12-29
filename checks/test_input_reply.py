"""Independent turn readings, canonical boundaries and replay of both dialogue sets."""
from itertools import product
import json
import re
import subprocess
import unittest

import core_dialogues
import study
from test_core_standard import cuts, heard
from test_input_echo import ROOT, stock
from test_input_talk import SCRIPT, browser as conversation, sources

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/ShortReply.olean"
NODE = r"""
const assert = require('node:assert/strict');
const {stock,cases} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
globalThis.window = {};
for (const name of ['input_check','short_seams','input_reply']) require('./Письмо/'+name+'.js');
const scan=window.inputCheck.prepare(stock,{});
let shared=false;
const {read,suggest}=window.inputReply.prepare(stock,{sharedPlace:()=>shared});
const tokens=s=>Object.freeze(scan(s).map(Object.freeze));
const beats=s=>(s.match(/[аиоуэ]/giu)||[]).length;
const result=cases.map(([first,second,here=false,full=second])=>{
  shared=here;
  const before=tokens(first), now=tokens(second);
  const a=read(before,now), b=suggest(before,now);
  if(a){
    assert.equal(b,null,second);
    assert.ok(a.notes.length && a.notes.every(t=>window.inputReply.labels[t]),second);
    assert.ok(!tokens(a.restored).some(t=>t.error),a.restored);
    if(a.personal) assert.equal(read(before,now,false),null,second);
  }
  if(b){
    assert.equal(b.saved,beats(second)-beats(b.short),second);
    assert.ok(b.saved>0,second);
    const restored=read(before,tokens(b.short));
    assert.equal(restored?.restored,full,first+' / '+second);
    if(restored.personal){
      const fallback=suggest(before,now,false);
      if(b.short===full.replace(/а тал (ки|ру|роки) куа и/u,'тал') && b.short.includes('ла. ')){
        // The earlier one-word omission still works outside a fresh pair.
        assert.deepEqual(fallback,{short:full.replace('а тал ','тал '),saved:1});
        assert.equal(read(before,tokens(fallback.short),false)?.restored,full);
      } else assert.equal(fallback,null,second);
    }
  }
  return [a?.restored??null,b?.short??null,b?.saved??0];
});
process.stdout.write(JSON.stringify(result));
"""


def surface(cases):
    data = json.dumps({"stock": stock(), "cases": cases}, ensure_ascii=False)
    result = subprocess.run(["node", "-e", NODE], input=data, encoding="utf-8", cwd=ROOT,
                            check=True, timeout=60, stdout=subprocess.PIPE)
    return json.loads(result.stdout)


def formal(cases):
    words = stock()
    nouns = (w for w, entry in words.items() if entry["group"] == "Существительные")
    agents = (w for w, entry in words.items() if entry.get("op") == "-ур")
    qualities = (w for w, entry in words.items() if entry["group"] == "Прилагательные")
    plurals = (w for w, entry in words.items() if entry.get("op") == "-ам")
    records = ["@plurals|" + " ".join(plurals) + "|0",
               "@topics|" + " ".join(nouns) + "|" + " ".join(words),
               "@sight|" + " ".join(agents) + "|" + " ".join(qualities)]
    for question, reply, shared in cases:
        # A nickname stays in the opening turn. Lean compares the clause;
        # the letter-for-letter replay below checks the address and punctuation.
        name, comma, clause = question.partition(", ")
        if comma and words.get(name, {}).get("op") == "-ун":
            question = clause
        spoken = reply.rstrip(".?!").replace(",", " ,").replace(".", " .")
        records.append(f"{question.rstrip('?')}|{spoken}|{int(shared)}")
    executable = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/reply.lean"]
    result = subprocess.run(executable, cwd=ROOT / "Lean", encoding="utf-8", capture_output=True,
                            timeout=90, input="\n".join(records))
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return [s.replace(" ,", ",").replace(" .", ".") + answer[-1] if s != "-" else None
            for s, (_, answer, _) in zip(result.stdout.splitlines(), cases, strict=True)]


def phrase(*parts):
    return " ".join(x for x in parts if x)


def comparisons():
    # The formal reader handles the core vocabulary, without the acoustic
    # rejection step. Choose seams without collisions in this matrix.
    for who, time in product(["", "и", "а", "о", "у", "ила"], ["", "ло", "лэ", "лу"]):
        for verb in ["пи", "би", "бис", "ко", "ми", "нум", "ву"]:
            q = phrase(who, verb, time, "ар эм?")
            for answer in ["ли, ну.", "ли. там.", "ли, ну бу.", "ли, о.", "ла, ну."]:
                yield q, answer, False
        for verb in ["ки", "ру", "роки"]:
            plain = phrase(who, verb, time, "эм?")
            yield plain, "ли, о.", False
            yield plain, "ли, омэ.", False
            yield plain, "ли, а.", False
            yield phrase(who, verb, time, "сиу эм?"), "ли, носу.", False
            for source, target in [("лоло", "лулу"), ("аруу", "нуу"), ("тумло", "тумлу")]:
                yield phrase(source, plain), f"ли. {target}.", False
                yield phrase(who, verb, time, source, "эм?"), f"ли, {target}.", False
        yield phrase(who, "би", time, "ас и эм?"), "ла, бис а.", False
        yield phrase(who, "би", time, "ас и эм?"), "ли, бис а.", False
    for shared in (False, True):
        for q in ["то ри ари эм?", "ил ри нар эм?", "там ри ул эм?"]:
            for word in ["ну", "пар", "сим"]:
                yield q, "ли. " + word + ".", shared
    for answer in ["ли, тумлэ нуу.", "ли. тумло аруу.", "ли, тумлу нуу.", "ли, нуу."]:
        yield "тумлу а роки эм?", answer, False


def extensions():
    for who, verb, inner, neg, move, tense, stop in product(
            ["а", "и", "о"], ["нэм", "ро"], ["а", "у", "о"], ["", "ли"],
            ["ру", "роки", "но"], ["", "ло", "лу"], ["", "эт"]):
        yield f"эмас {who} {verb}?", phrase("тэ", inner, neg, move, tense, stop) + ".", False
    for topic, item, answer, shared in product(["то", "во"], ["там", "ти", "тив"],
                                              ["сули", "сула", "сулила", "сулии", "и"], [False, True]):
        yield f"эмси {topic} ри {item}?", answer + ".", shared
    for earlier, next_action, cue in product(["ву", "но", "ки", "ру"], ["нум", "роки", "ву"],
                                             ["", "ла.", "ли,"]):
        yield f"ми {earlier} эм?", phrase(cue, "ми", next_action) + ".", False
    for v, role, place in product(["ки", "ру", "роки"], ["ин", "куа", "эн"], ["ти", "там", "тив"]):
        yield f"ми {v} эм?", f"ла, {role} {place}.", False
    for p, target in product(["о", "у", "и", "а"], ["тив", "там", "ти"]):
        yield f"та тэ эмбо {p} ри эт эм?", f"ин {target}.", False
    for t, item, target in product(["ло", "лу"], ["ил", "вус"], ["ил", "вус"]):
        yield f"а му {t} {item} куа и эм?", f"ла. эмбо {target}?", False
    for v, target in product(["ки", "ру", "роки"], ["и", "а"]):
        yield f"и тал {v} куа а эм?", f"ла. тал {v} куа {target}.", False
    for t, shared, place in product(["ло", "лэ", "лу"], [True, False], ["тоу", "воу"]):
        yield f"а ри {t} {place} эм?", f"ла. ри {t} {place}.", shared
    for role, noun in product(["ин", "лав", "бо"], ["там", "тив", "или"]):
        yield "а ри ин там сула эм?", f"ли, {role} {noun}.", False


def anchors():
    for asked, actor, verb, t, p, obj in product(
            ["а", "о", "у"], ["и", "о", "у"], ["пи", "би", "бис"],
            ["ло", "лэ", "лу"], ["там", "ти", "тив"], ["мон", "ну"]):
        yield f"эмас {asked} {verb} {t}?", f"луа {actor} ри {t} ин {p}, {obj}.", False
    for actor, item, cue in product(["", "а", "о"], ["ил", "вус"], ["ла.", "ли.", "ла,"]):
        yield phrase(actor, "сум", item, "эм?"), f"{cue} мо кэ.", False
    for actor, v, w in product(["", "а", "о"], ["мит", "ки", "ру", "роки"], ["мит", "ки", "ру", "роки"]):
        yield phrase(actor, "мо ролу", v) + ".", f"ла. ролу {w} лу.", False
    for t, v, w in product(["ло", "лу"], ["ки", "ру", "роки"], ["ки", "ру", "роки"]):
        yield f"а {v} {t} эм?", f"ми {w}.", False
        for end in ["", " эт"]:
            yield f"и мэу тэ а {v} {t}{end}.", f"лулу {w}.", False
    for topic, adj, noun, shared in product(["то", "во"], ["ви", "сим"], ["ти", "там", "тив"], [False, True]):
        yield f"{topic} ри {adj} {noun} эм?", f"ла, {adj} {noun}.", shared
    for actor, adj, v, own in product(["", "а", "о"], ["вэн", "сим"], ["ки", "ру", "роки"], ["сули", "сула"]):
        yield phrase(actor, "ри", adj, "эм?"), f"ла. ми {v} куа там {own}.", False


def mentions():
    for who, kind, value in product(["", "а", "о"], ["ил", "вус"], ["нар", "пар", "ви"]):
        yield phrase(who, "мо му", kind, "куа и."), f"ми {value} эм?", False
    for verb, time, owner, answer in product(["пи", "би", "ро", "ми", "нум", "ву"],
                                             ["", "ло", "лэ", "лу"],
                                             ["", "сули", "сула", "сулила"],
                                             ["пар", "нар", "сули", "сула", "сулила", "ил"]):
        yield phrase("а", verb, time, "нар ил", owner, "эм?"), f"ли, {answer}.", False
    for verb, whose, said in product(["пи", "би", "ро", "ми"], ["сули", "сула", "сулила"],
                                    ["сули", "сула", "сулила"]):
        yield f"{verb} мон {whose} эм?", f"ла. {said} ри сим.", False
    for topic, owner, said, where, shared in product(["то", "во"], ["сули", "сула", "сулила"],
                                                    ["сули", "сула", "сулила"], ["тоу", "воу"], [False, True]):
        yield f"{topic} ри там {owner} эм?", f"ли, {said} ри {where}.", shared
    for verb, t, owner in product(["пи", "ми", "нум", "ро"], ["", "ло", "лу"], ["", "сули"]):
        body = phrase(verb, t, "нар ил", owner)
        yield f"и {body}.", "на и.", False
        for sign in ["ла", "ли"]:
            yield f"а {body} эм?", f"{sign}. на эм?", False


def everyday():
    # Atlas entries outside the small formal noun inventory. Preserve each
    # lexical item even if only its property is audible in the reply.
    for verb, item, first, other in [
        ("нум", "нэпу", "пар", "нар"),
        ("ми", "нэпу", "нар", "пар"),
        ("ву", "пува", "пар", "мулом"),
        ("пи", "рутис", "ви", "ва"),
        ("пи", "нупо", "ол", "ул"),
        ("ми", "пува", "мулом", "пар"),
    ]:
        body = phrase(verb, first, item)
        yield f"а {body} эм?", f"ли, {other}.", f"ли, и {verb} {other} {item}."
        yield f"и {body}.", "на и.", f"на и {body}."
        yield f"а {body} эм?", "ла. на эм?", f"ла. а {body} эм?"
        yield f"а {body} эм?", "ли. на эм?", f"ли. а {body} эм?"


def self_reports():
    # A time on the answer concerns knowledge or memory rather than the event.
    for q, v, t in product([
            "эмбо у ри?", "эмбо ри?", "эмбо тив ри?", "эмбо там?", "эмбо о ки ло?",
            "эмкуа а ки лу?", "эмэн ру?", "эмлу а роки лу?", "эмлу ила пи лу наа?",
            "эмлу ила ролу пи лу наа?", "эмир ру лу?", "эмас а пи ло?", "эмас а би?", "эмас а ми?",
            "а та эм?", "а ки лу эм?", "эмбо а ли ки?", "эмас о пи ви там?",
            "эмлу у пи лу наа?", "эмлу ила ролу пи лу?", "эмлу ила ки лу ка?"],
            ["та", "ро", "тим"], ["", "ло", "лэ", "лу"]):
        yield q, phrase("ли", v, t) + ".", False
    for actor, v, t, answer in product(["", "и", "а", "ила", "о"], ["ки", "ру", "роки", "ко"],
                                       ["ло", "лу", "лу ка"], ["мэу.", "нэм."]):
        yield phrase(actor, v, t, "эм?"), answer, False
    for v, t, answer in product(["ки", "ру", "роки", "ко"], ["ло", "лу"], ["мэу.", "нэм."]):
        yield f"ила лип {t} {v} ка эм?", answer, False
    for verb, outer, inner, person, end, response in product(
            ["ра", "мэу", "тим", "нэм", "ро"], ["", "ли"], ["", "ли"], ["а", "и", "о"],
            ["", "эт"], ["тим а.", "рэл а."]):
        yield phrase("и", outer, verb, "тэ", person, inner, "роки лу", end) + ".", response, False
    for actor, command, shared in product(["", "а", "о"], ["ри", "ри ри"], [False, True]):
        yield phrase(actor, "мо", command, "тоу."), "ри тоу.", shared
    for actor, verb, shared, cue in product(["", "а", "о"], ["бис", "бис бис", "бис и"],
                                           [False, True], ["ла", "ли"]):
        yield phrase(actor, verb, "эм?"), cue + ", ри тоу.", shared


def contact():
    # The first predicate inherits tense. The second keeps its own polarity
    # and time, including the unsafe лу + а seam.
    for who, action, when, heard, detail in product(
            ["", "а", "о"], ["пи", "би", "бис"], ["", "ло", "лэ", "лу"],
            ["би", "бис", "пи"], ["", "эна ли тим а", "эна ли тим ло а", "эна ли рэл а",
                                "эна ли нэм а", "эна ли тим лу а", "эна ли тим и", "эна тим а"]):
        question = phrase(who, action, when, "" if action == "бис" else "ас", "и эм?")
        yield question, phrase(heard, "а", detail) + ".", False
    for old, new, actor, closing in product(
            ["ки", "ру", "роки", "но", "нум", "ву"], ["ки", "ру", "роки", "но", "нум", "ву"],
            ["а", "и", "о"], ["", " эт"]):
        yield f"и мэу тэ а {old} лу{closing}!", f"мэу тэ {actor} {new} лу{closing}!", False


def pair_edges():
    """Only the live dyad, with one verb and explicit direction."""
    for action in ["пи", "би", "бис", "мил", "та", "ко"]:
        for question in (f"эмир {action} эмир?", f"эмир {action} а?", f"эмир {action} эмас?"):
            for short in ("ила наа.", "ила сии.", "ии наа.", "наа."):
                yield question, short, False
        for who, link, patient in product(["", "и", "а", "о"], ["", "ас"], ["и", "а", "у"]):
            yield phrase(who, action, link, patient, "эм?"), "ила наа.", False
    for who, date, item, to, stop, tense in product(
            ["", "а", "о"], ["", "ло", "лэ", "лу"], ["вус", "ил", "ти"],
            ["и", "а"], ["ли,", "ли.", "ла,"], ["", "ло", "лэ", "лу"]):
        yield phrase(who, "му", date, item, "куа", to, "эм?"), phrase(stop, "а кэ", tense) + ".", False


def warm_pairs():
    # Keep the mismatches in the same inventory as the positives.
    for who, verb, date, obj, reply in product(
            ["", "а", "и", "о"], ["мил", "мэло", "тим", "рэл", "ро"],
            ["", "ли", "ло", "лу"], ["и", "а", "о"], ["same", "other", "yes"]):
        q = phrase(who, "ли" if date == "ли" else "", verb, date if date != "ли" else "", obj, "эм?")
        other = "мэло" if verb == "мил" else "мил"
        yield q, {"same": verb, "other": other, "yes": "ла, " + verb}[reply] + ".", False
    for adj, item, to, short in product(["ал", "сим", "ви", "нар"], ["мэмиам", "мэми"], ["а", "и", "о"],
                                         ["на мэмиам!", "на мэми!", "на и!", "на куа а!"]):
        yield f"{adj} {item} куа {to}!", short, False


def invitation_pairs():
    for who, kind, verb, role, start in product(
            ["", "а", "и"], ["ми", "тал"], ["ки", "ру", "роки", "ву", "но", "нум"],
            ["", "лан а", "лан и"], ["ла,", "ла.", "ли,", ""]):
        yield phrase(who, kind, verb, role, "эм?"), phrase(start, "ила мо!"), False


TOPICS = ["ну", "ар", "ти", "там", "тив", "ир", "сок", "ил"]


def story_topics():
    for who, request, listener, topic, suffix in product(
            ["", "а", "и"], ["мо", ""], ["и", "а", "о"],
            TOPICS, ["эм?", ".", "лам?"]):
        opening = phrase(who, request, "мит мэра куа", listener) + "."
        question = f"лэм {topic}" + ("." if suffix == "." else " " + suffix)
        yield opening, question, False


def sight_reports():
    # Keep both the subject and the place marker audible, even after "yes".
    for who, verb, topic, cue, rest in product(
            ["", "а", "и"], ["пи", "би"], ["ну", "коур", "вумипо", "пипу", "ар"],
            ["ла,", "ла.", "ли,", ""], ["сим", "ал", "ин тив", "куа тив", "воу", "ло сим"]):
        yield phrase(who, verb, topic, "эм?"), phrase(cue, topic, rest) + ".", False


def sight_inventory():
    for word, entry in stock().items():
        if entry["group"] == "Существительные" or entry.get("op") == "-ур":
            yield f"пи {word} эм?", f"ла, {word} ин там.", False
        if entry["group"] == "Прилагательные":
            yield "пи тив эм?", f"ла. тив {word}.", False


def presence_reports():
    for who, verb, person, mark, here in product(
            ["", "а", "и"], ["тун", "тун лу", "тун ло", "пум лу"], ["и", "о"],
            ["ла,", "ли,", ""], [False, True]):
        yield phrase(who, verb, person, "эм?"), phrase(mark, "ри тоу."), here
    for who, marker, person, when, mark, here in product(
            ["", "а", "о"], ["лан", "куа"], ["и", "а"], ["", "рэв пур", "рэв там"],
            ["", "ла,"], [False, True]):
        yield phrase(who, "мо ри", marker, person, when) + ".", phrase(mark, "ри тоу."), here


def speech(cases):
    # Keep the regular reader setup, enable quotation analysis, and inspect
    # which question each statement actually closed.
    setup, marker, _ = SCRIPT.partition("const results = cases.map")
    if not marker:
        raise AssertionError("Missing conversation reader setup")
    script = setup + """
    const turns=cases.map(([text,mode=true,place=false])=>{
      samePlace=place;
      const scene=talk.read(text,mode,true,true);
      return scene.turns.flatMap(t=>t.rows.map(r=>
        [r.reading,r.expanded||null,r.short||null,r.kind,r.target||null]));
    });
    process.stdout.write(JSON.stringify(turns));
    """
    data = json.dumps({"sources": sources(), "cases": cases}, ensure_ascii=False)
    output = subprocess.run(["node", "-e", script], input=data, encoding="utf-8", cwd=ROOT,
                            check=True, timeout=60, stdout=subprocess.PIPE)
    return json.loads(output.stdout)


class TestInputReply(unittest.TestCase):
    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_formal_matrix(self):
        self.matrix(list(comparisons()), 1630, 886)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_extensions(self):
        # The four-word confirmation remains readable even when the editor
        # can now offer the single modal in an opening pair.
        preferred = {(f"и тал {v} куа а эм?", f"ла. тал {v} куа и."): "ла. тал." for v in ("ки", "ру", "роки")}
        self.matrix(list(extensions()), 818, 702, preferred)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_adjacent_turns(self):
        self.matrix(list(anchors()), 666, 219)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_qualified_objects(self):
        self.matrix(list(mentions()), 774, 306)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_self_reports(self):
        self.matrix(list(self_reports()), 676, 308)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_contact(self):
        self.matrix(list(contact()), 1080, 370)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_pair_matrix(self):
        self.matrix(list(pair_edges()), 1080, 72)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_warm_matrix(self):
        self.matrix(list(warm_pairs()), 816, 12)

    def test_warm_replies(self):
        pairs = [
            ("мил и эм?", "мил.", "и мил а."),
            ("арун, мэло и эм?", "вимун, мэло.", "вимун, и мэло а."),
            ("нулун, а рэл и эм?", "рэл, арун!", "и рэл а, арун!"),
            ("тим и эм?", "тим.", "и тим а."),
            ("а ро и эм?", "ро.", "и ро а."),
            ("арун, ал мэмиам куа а!", "на мэмиам!", "ал мэмиам куа а!"),
            ("сим мэмиам куа а!", "нулун, на мэмиам!", "нулун, сим мэмиам куа а!"),
            ("вимун, сим мэмиам куа а.", "на мэмиам, арун.", "сим мэмиам куа а, арун."),
        ]
        self.check_cost(pairs, [47, 26, 45])

    def test_warm_spoken_name(self):
        pairs = [
            ("мэмилун, мил и эм?", "мэралун, мил.", "мэралун, и мил а."),
            ("мэралун, мэло и эм?", "мэло, мэмилун.", "и мэло а, мэмилун."),
            ("ал мэмиам куа а!", "мэмилун, на мэмиам!", "мэмилун, ал мэмиам куа а!"),
            ("мил и эм?", "пувалун, мил.", "пувалун, и мил а."),
        ]
        self.check_cost(pairs, [23, 20, 29])
        for (q, short, full), rows in zip(pairs, speech([(q + "\n" + s,) for q, s, _ in pairs]), strict=True):
            kind = "statement" if q.endswith("?") else "wish"
            self.assertEqual(rows[-1][:4], ["ok", full, None, kind], (q, short))
        self.check_pairs([("ал мэмиам куа а!", "Мэмилун, на мэмиам!", "Мэмилун, ал мэмиам куа а!")])
        refused = [
            ("мил и эм?", "мэмилун мил."), ("мил и эм?", "мил мэмилун."),
            ("мил и эм?", "мэмилун, мил, мэралун."), ("мил мэмилун эм?", "мил."),
            ("мил и эм?", "и мил мэмилун."), ("мэмилун мил и эм?", "мил."),
        ]
        for pair, row in zip(refused, surface(refused), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    def test_warm_boundaries(self):
        # Independent of the grammar, try every word and every possible
        # first cut after vowel/consonant length and pauses are lost.
        profiles = {}
        for word in stock():
            profiles.setdefault(re.sub(r"(.)\1+", r"\1", word), set()).add(word)
        readings = []
        for word in ("мил", "мэло", "тим", "рэл", "ро"):
            self.assertEqual(profiles[word], {word})
            for cut in range(1, len(word) + 1):
                for left in profiles.get(word[:cut], ()):
                    # Identical sounds at a seam can coalesce. Include the
                    # case where the second word disappears completely.
                    for start in (cut, cut - 1):
                        for right in profiles.get(word[start:], ()):
                            readings.append((word, left, right))
        self.assertCountEqual(readings, [
            ("мил", "ми", "ил"), ("мил", "мии", "ил"), ("тим", "ти", "им"),
            ("мэло", "мэло", "о"), ("мэло", "мэло", "оо"), ("ро", "ро", "о"), ("ро", "ро", "оо"),
        ])
        self.assertEqual(profiles["на"], {"на", "наа"})
        scenes = [f"{v} и эм?\n{a} {b}." for v, a, b in readings]
        scenes.append("ал мэмиам куа а!\nнаа мэмиам!")
        for text, row in zip(scenes, conversation([[s, True, True] for s in scenes]), strict=True):
            self.assertEqual(row[:2], ["outside", None], text)

    def test_warm_standalone(self):
        # A command needs «мо». A word out of context cannot supply the two roles.
        cases = [[v + end, True, True] for v in ("мил", "мэло", "тим", "рэл", "ро", "на мэмиам")
                 for end in (".", "!")]
        for case, row in zip(cases, conversation(cases), strict=True):
            self.assertNotEqual(row[0], "ok", case)
            self.assertIsNone(row[1], case)
        commands = [f"мо {v}!" for v in ("мил", "мэло", "тим", "рэл", "ро")]
        for full, row in zip(commands, conversation([[s, True] for s in commands]), strict=True):
            self.assertEqual(row[:2], ["ok", "а " + full])

    def test_warm_retain_full(self):
        blocked = [
            ("мил и эм?", "и мил о."), ("мил и эм?", "и ли мил а."), ("мил и эм?", "и мил ло а."),
            ("мил и эм?", "ла. и мил а."), ("мил и эм?", "и мил а бу."), ("мил и эм?", "мо мил!"),
            ("мил и эм?", "мил?"), ("мил и лам?", "мил."), ("мил и лим?", "мил."),
            ("мил ас и эм?", "мил."), ("мэло и эм?", "мо мэло."), ("мил и эм?", "мил а."),
            ("мил и эм? мэло и эм?", "мил."), ("мил и эм?", "мил. мил."),
            ("мил и эм?", "нулун, мил, арун."), ("мил и эм?", "«мил»."),
            ("ал мэмиам куа а!", "сим мэмиам куа а!"), ("сим мэмиам куа а!", "ал мэмиам куа а!"),
            ("ал мэмиам куа а!", "наа мэмиам!"), ("ал мэмиам куа а!", "на мэмиам куа и!"),
            ("ал мэмиам куа а!", "на мэмиам?"), ("ал мэмиам куа а эм?", "на мэмиам!"),
        ]
        for pair, row in zip(blocked, surface(blocked), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_invitation_matrix(self):
        self.matrix(list(invitation_pairs()), 432, 48)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_story_topic_matrix(self):
        self.matrix(list(story_topics()), 432, 10)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_all_other_story_topics(self):
        # The eight examples in the matrix above already cover this frame.
        cases = [("а мо мит мэра куа и.", f"лэм {w} эм?", False)
                 for w, entry in stock().items() if entry["group"] == "Существительные" and w not in TOPICS]
        self.matrix(cases, 769, 563)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_sight_reports(self):
        self.matrix(list(sight_reports()), 720, 48)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_sight_inventory(self):
        self.matrix(list(sight_inventory()), 962, 884)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_presence_reports(self):
        self.matrix(list(presence_reports()), 288, 5)

    def test_sight_and_presence_cost(self):
        samples = [
            ("вимун, пи вумипо эм?", "ла, вумипо сим!", "ла, вумипо ри сим!", False),
            ("пи пипу эм?", "ла, пипу ин тив.", "ла, пипу ри ин тив.", False),
            ("пи вилум эм?", "ла, вилум ин тив.", "ла, вилум ри ин тив.", False),
            ("пи випуна эм?", "ла, випуна ин там.", "ла, випуна ри ин там.", False),
            ("а пи пипу эм?", "ла, пипу мэли.", "ла, пипу ри мэли.", False),
            ("арун, тун и эм?", "ла, ри тоу.", "ла, и ри тоу.", True),
            ("тун лу и эм?", "ла, ри тоу, нулун.", "ла, и ри тоу, нулун.", True),
            ("вимун, а мо ри лан и рэв пур.", "ри тоу, арун.", "и ри тоу, арун.", True),
        ]
        replay = conversation([[q + "\n" + full, True, True, here] for q, _, full, here in samples])
        for (q, short, full, _), row in zip(samples, replay, strict=True):
            self.assertEqual(row, ["ok", None, short, full], (q, full))
        beats = [sum(len(re.findall("[аиоуэ]", pair[i])) for pair in samples) for i in range(3)]
        self.assertEqual(beats, [43, 41, 49])

    def test_sight_and_presence_boundaries(self):
        blocked = [
            ("пи ар эм?", "ла, ар сим."), ("пи ну эм?", "ла, ар сим."),
            ("пи ти эм?", "ла, ти ин тив."), ("пи ти эм?", "ла, ти ри ин тив."),
            ("пи вубан эм?", "ла, вубан нар."), ("пи вубан эм?", "ла, вубан ри нар."),
            ("пи ну эм?", "ла, ну ин тив эм?"), ("пи ну эм?", "ла, ну ли сим."),
            ("пи ну эм?", "ла, ну ри сим бу."), ("пи ну эм?", "ла, ну ри ло сим."),
            ("пи ну эм?", "ла, сим ну."), ("пи ну эм?", "ла ну сим."),
            ("пи ну эм?", "ла, ну сим на ар сим."), ("пи ну эм?", "ла, ну ло сим."),
            ("пи ну эм?", "ла, ну ри ин тив сула."), ("пи ну эм?", "ла, а ри сим."),
            ("пи ну эм?", "ла, ну ри ин тив бу."), ("пи ну эм?", "ла, ну ри куа тив."),
            ("пи ну лам?", "ла, ну сим."), ("пи ло ну эм?", "ла, ну сим."),
            ("пи ну на ар эм?", "ла, ну сим."), ("пи ну эм? пи ар эм?", "ла, ну сим."),
            ("а тун лу и эм?", "ла, ри тоу."), ("а тун лу и эм?", "ла, и ри тоу."),
            ("а тун лу и эм?", "ла, и ри лу тоу.", True), ("а тун лу и эм?", "ри тоу.", True),
            ("а мо ри лан и рэв пур.", "ри тоу."), ("а мо ри лан и рэв пур.", "и ри тоу."),
            ("а мо ри лан и рэв пур.", "и ри тоу рэв пур.", True),
            ("а мо ри лан и рэв пур.", "ла, ри тоу.", True),
        ]
        for pair, row in zip(blocked, surface(blocked), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    def test_proposal_kind_and_turn(self):
        pairs = [
            ("а ми ки эм?", "ла, ила мо!", "ла, ила мо ки!", "directive"),
            ("и тал ру лан а эм?", "ла, ила мо.", "ла, ила мо ру.", "directive"),
            ("мо мит мэра куа и.", "лэм ну эм?", "и мит мэра куа а лэм ну эм?", "question"),
        ]
        for q, short, full, kind in pairs:
            first = "Mia → Lia: " + q
            second = "Lia → Mia: " + short
            cases = [first + "\n" + second, first + "\n\n" + second,
                     first + "\nLia → Rin: " + short, first + "\nRin → Lia: мали.\n" + second,
                     first + "\nRin → Lia: мали.\nLia → Mia: #1 " + short]
            good, *bad = speech([(text, "group") for text in cases])
            self.assertEqual(good[-1][:4], ["ok", full, None, kind], q)
            for text, scene in zip(cases[1:], bad, strict=True):
                self.assertIsNone(scene[-1][1], text)
                self.assertNotEqual(scene[-1][0], "ok", text)

    def test_opening_proposals(self):
        examples = [
            ("а ми ки эм?", "ла, ила мо!", "ла, ила мо ки!"),
            ("и тал ки лан а эм?", "ла, ила мо.", "ла, ила мо ки."),
            ("и тал ки эм?", "ла, ила мо.", "ла, ила мо ки."),
            ("а мо мит мэра куа и.", "лэм ну эм?", "и мит мэра куа а лэм ну эм?"),
        ]
        self.check_cost(examples, [22, 15, 25])
        transfer = [
            ("вимун, ми роки эм?", "ла, ила мо, нулун!", "ла, ила мо роки, нулун!"),
            ("и тал ру лан а эм?", "ла, арун, ила мо.", "ла, арун, ила мо ру."),
            ("ми нум эм?", "ла, ила мо.", "ла, ила мо нум."),
            ("и тал ву эм?", "ла, ила мо!", "ла, ила мо ву!"),
            ("мо мит мэра куа и.", "лэм тив эм?", "и мит мэра куа а лэм тив эм?"),
            ("а мо мит мэра куа и.", "лэм сок эм?", "и мит мэра куа а лэм сок эм?"),
            ("мо мит мэра куа и.", "лэм ари эм?", "и мит мэра куа а лэм ари эм?"),
            ("а мо мит мэра куа и.", "лэм ар эм, пувалун?", "и мит мэра куа а лэм ар эм, пувалун?"),
        ]
        self.check_cost(transfer, [49, 36, 69])

    def test_proposal_limits(self):
        refused = [
            ("а ми нум эм?", "ла, ила мо ву."), ("а ми ки эм?", "ла, а мо ки!"),
            ("и тал ки эм?", "ла, ила ки."), ("и тал ки эм?", "ла, ила мо ки лан о."),
            ("и тал ки эм?", "ла, ила мо ки лу!"), ("а ми ки эм?", "ила мо!"),
            ("ми ки эм?", "ла ила мо!"), ("а ми ки эм?", "ла, ила мо?"),
            ("а ми ки эм?", "ли, ила мо!"), ("а ми ки эм?", "ла, ила ми!"),
            ("а ми ки эм?", "ла, ила мо. а ки."), ("а ми ки эм? и тал ру эм?", "ла, ила мо!"),
            ("а ми ли ки эм?", "ла, ила мо!"), ("а ми ки ло эм?", "ла, ила мо!"),
            ("и тал ру лан о эм?", "ла, ила мо!"), ("а ми ки куа тив эм?", "ла, ила мо!"),
            ("и тал ру куа а эм?", "ла, ила мо!"), ("а ми ву ил эм?", "ла, ила мо!"),
            ("а мо мит мэра куа и.", "лэм ир эм?"), ("а мо мит мэра куа и.", "лэмир эм?"),
            ("мо мит мэра куа и.", "лэм мэми эм?"), ("мо мит мэра куа и.", "лэм ну лам?"),
            ("мо мит мэра куа и.", "лэм ну эм."), ("мо мит мэра куа и.", "ла, лэм ну эм?"),
            ("мо мит мэра куа и.", "а мит мэра куа и лэм ну эм?"),
            ("мо мит мэра куа и.", "и мит мэра куа о лэм ну эм?"),
            ("мо мит мэра куа и лэм тив.", "лэм ну эм?"), ("и мит мэра куа а.", "лэм ну эм?"),
            ("мо мит мэра куа а.", "лэм ну эм?"), ("мо мит мэра куа и.", "лэм ну бу эм?"),
        ]
        for pair, row in zip(refused, surface(refused), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    def test_pair_edges(self):
        pairs = [
            ("вимун, эмир би эмир?", "ила наа, нулун.", "ила би наа, нулун."),
            ("эмир бис эмир?", "вимун, ила наа.", "вимун, ила бис наа."),
            ("та и эм?", "ила наа.", "ила та наа."),
            ("и пи ас а эм?", "ила наа!", "ила пи наа!"),
            ("а му вус куа и эм?", "ли, а кэ.", "ли, а кэ вус эн и."),
            ("му лэ пува куа и эм?", "ли, а кэ лэ.", "ли, а кэ лэ пува эн и."),
            ("а му ло нэпу куа и эм?", "ли, а кэ ло, арилун.", "ли, а кэ ло нэпу эн и, арилун."),
            ("нулун, а му ло вус куа и эм?", "вимун, ли, а кэ ло.", "вимун, ли, а кэ ло вус эн и."),
        ]
        self.check_cost(pairs, [54, 40, 58])

    def test_pair_scene_and_listener(self):
        for question, reply, full in [
            ("му ло ил куа и эм?", "ли, а кэ ло.", "ли, а кэ ло ил эн и."),
            ("эмир мил эмир?", "ила наа.", "ила мил наа."),
            ("мил и эм?", "мил.", "и мил а."),
            ("ал мэмиам куа а!", "на мэмиам!", "ал мэмиам куа а!"),
        ]:
            q = "Mia → Lia: " + question
            a = "Lia → Mia: " + reply
            turns = [
                q + "\n" + a,
                q + "\nLia → Rin: " + reply,
                q + "\n\n" + a,
                q + "\nRin → Lia: мали.\n" + a,
                q + "\nRin → Lia: мали.\nLia → Mia: #1 " + reply,
            ]
            first, *blocked = speech([(text, "group") for text in turns])
            self.assertEqual(first[-1][:2], ["ok", full])
            for text, scene in zip(turns[1:], blocked, strict=True):
                self.assertIsNone(scene[-1][1], text)
                self.assertNotEqual(scene[-1][0], "ok", text)

    def test_pair_edges_do_not_drop_roles(self):
        bad = [
            ("му ло ил куа и эм?", "ли, а кэ."), ("му ло ил куа и эм?", "ли, а кэ лу."),
            ("му лу ил куа и эм?", "ли, а кэ лу."),  # кэ лу → кэ элу
            ("му ло ил куа и эм?", "ли, а кэ ло вус эн и."),
            ("му ло ил куа и эм?", "ли, а кэ ло ил эн у."),
            ("а му ло ил куа и эм?", "ли а кэ ло."), ("му ло ил куа и эм?", "а кэ ло."),
            ("му ло ил куа и эм?", "ли, кэ ло."), ("му ло ил куа и эм?", "ли, и кэ ло."),
            ("му ло ил куа и эм?", "ли, а кэ ло эм?"),
            ("му ло ил куа а эм?", "ли, а кэ ло."), ("и му ло ил куа а эм?", "ли, а кэ ло."),
            ("а му ло ил сули куа и эм?", "ли, а кэ ло."), ("му ло нар ил куа и эм?", "ли, а кэ ло."),
            ("а му ло ил бу куа и эм?", "ли, а кэ ло."), ("му ло ил на вус куа и эм?", "ли, а кэ ло."),
            ("ли му ло ил куа и эм?", "ли, а кэ ло."), ("му ло ил куа и эм?", "ла, а кэ ло."),
            ("кэ ло вус эн и эм?", "ли, а му ло."),  # а му → ааму
            ("а мил и эм?", "ила пи наа."), ("а мил и эм?", "ила мил сии."),
            ("мил и эм?", "ила на а."), ("мил и эм?", "ила наа эм?"), ("мил и эм?", "наа."),
            ("мил и эм?", "ила."), ("мил и эм?", "ила сии."), ("мил и эм?", "ли, ила наа."),
            ("ли мил и эм?", "ила наа."), ("мил и лим?", "ила наа."), ("а мил у эм?", "ила наа."),
            ("о мил а эм?", "ила наа."), ("мил ло и эм?", "ила наа."), ("мил и эм?", "ила мил ло наа."),
            ("эмир мил эмир?", "ии наа."), ("эмир мил эмир?", "ила наау."),
            ("эмир мил эмир? эмир пи эмир?", "ила наа."), ("а мил и эм?", "ила наа. и пи а."),
        ]
        for pair, row in zip(bad, surface(bad), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    def test_contact_examples(self):
        pairs = [
            ("вимун, би ас и эм?", "бис а.", "и бис а."),
            ("пи ло ас и эм?", "би а, нулун.", "и би ло а, нулун."),
            ("а би ло ас и эм?", "би а эна ли тим а.", "и би ло а эна ли тим а."),
            ("бис ло и эм?", "бис а эна ли тим ло а.", "и бис ло а эна ли тим ло а."),
            ("а пи ас и эм?", "пи а эна ли нэм а!", "и пи а эна ли нэм а!"),
            ("бис и эм?", "вимун, би а эна ли рэл а.", "вимун, и би а эна ли рэл а."),
            ("нулун, и мэу тэ а роки лу!", "арун, мэу тэ а роки лу!", "арун, и мэу тэ а роки лу!"),
            ("и мэу тэ а нум лу эт.", "мэу тэ а нум лу эт.", "и мэу тэ а нум лу эт."),
        ]
        self.check_cost(pairs, [47, 53, 64])

    def check_cost(self, pairs, expected):
        self.check_pairs(pairs)
        replay = conversation([[q + "\n" + full, True, True] for q, _, full in pairs])
        for (q, short, full), row in zip(pairs, replay, strict=True):
            self.assertEqual(row, ["ok", None, short, full], (q, full))
        beats = [sum(len(re.findall("[аиоуэ]", pair[i])) for pair in pairs) for i in range(3)]
        self.assertEqual(beats, expected)  # opening, short reply, full reply

    def test_personal_boundaries(self):
        blocked = [
            ("бис и эм?\n\nби а эна ли тим а.",),
            ("и мэу тэ а но лу эт!\n\nмэу тэ а но лу эт!",),
            ("пи ас и эм? бис и эм?\nби а эна ли тим а.",),
            ("пи ас и эм?\nи ки.\nбис и эм?\nби а эна ли тим а.",),
            ("и мит тэ «а бис и эм?» эт.\nби а эна ли тим а.",),
            ("и мит тэ «и мэу тэ а но лу эт!» эт.\nмэу тэ а но лу эт!",),
            ("Mia → Lia: бис и эм?\nLia → Rin: би а эна ли тим а.", "group"),
            ("Mia → Lia: бис и эм?\nLia → Mia: #1 би а эна ли тим а.", "group"),
            ("эмбо у ри?\n\nли та.",),
            ("а ки лу эм?\n\nмэу.",),
            ("эмбо о ри? эмбо у ри?\nли та.",),
            ("эмбо о ри?\nи мэу.\nэмбо у ри?\nли та.",),
            ("эмбо у ри?\nли, та.",),
            ("а ки лу эм?\nли та.",),
            ("а та эм?\nли та.",),
            ("и мит тэ «эмбо а ри?» эт.\nли та.",),
            ("«эмбо а ри?»\nли та.",),
            ("и мит тэ «а ки лу эм?» эт.\nмэу.",),
            ("эмбо у ри?\n«ли та.»",),
            ("Mia → Lia: эмбо у ри?\nLia → Rin: ли та.", "group"),
            ("Mia → Lia: эмбо у ри?\nRin → Lia: эмбо о ри?\nLia → Mia: ли та.", "group"),
            ("Mia → Lia: а ки лу эм?\nLia → Mia: #1 мэу.", "group"),
        ]
        for case, rows in zip(blocked, speech(blocked), strict=True):
            self.assertEqual(rows[0][0], "ok", case)
            self.assertNotEqual(rows[-1][0], "ok", case)
            self.assertEqual(rows[-1][1:3], [None, None], case)
        # Reporting ignorance does not fill the missing location. Both
        # spellings leave the same role available for the eventual answer.
        cases = [(f"эмбо у ри?\n{answer}\nи мэу.\nин тив.",) for answer in ["и ли та.", "ли та."]]
        for rows in speech(cases):
            self.assertEqual(rows[1][3:], ["statement", None])
            self.assertEqual(rows[3], ["ok", "у ри ин тив.", None, "reply", [1, 1]])
        directive, question, personal = speech([
            ("ила ки лу эм?\nмо мэу.",), ("а ки лу эм?\nмэу эм?",),
            ("Mia → Lia: а ки лу эм?\nLia → Mia: мэу.", "group")])
        self.assertEqual(directive[-1], ["ok", "а мо мэу.", None, "directive", None])
        self.assertEqual(question[-1], ["ok", "а мэу эм?", None, "question", None])
        self.assertEqual(personal[-1], ["ok", "и мэу.", None, "statement", None])

    def test_addressed_contrast(self):
        complete = [
            "вимун, и би а эна ли тим а.",
            "вимун, и би а эна у ли тим а.",
            "и би а эна ли тим а, нулун.",
        ]
        short = ["вимун, би а эна ли тим а.", None, "би а эна ли тим а, нулун."]
        rows = speech([("бис и эм?\n" + answer,) for answer in complete])
        for result, option in zip(rows, short, strict=True):
            self.assertEqual(result[-1], ["ok", None, option, "contrast", None])
        bad = ["вимун, и би эна ли тим а.", "вимун, и би а эна ли тим.",
               "вимун, и би а эна нулун, ли тим а.", "вимун, и би а эна ли тим а?"]
        for answer, result in zip(bad, speech([(s,) for s in bad]), strict=True):
            self.assertNotEqual(result[0][0], "ok", answer)

    def test_everyday(self):
        cases = list(everyday())
        actual = surface([(q, fragment) for q, fragment, _ in cases])
        replay = conversation([[q + "\n" + full, True, True] for q, _, full in cases])
        for (q, fragment, full), read, row in zip(cases, actual, replay, strict=True):
            self.assertEqual(read, [full, None, 0], (q, fragment))
            self.assertEqual(row, ["ok", None, fragment.split(". ")[-1], full.split(". ")[-1]], q)
        def beats(text):
            return len(re.findall("[аиоуэ]", text))

        self.assertEqual(sum(beats(q + full) for q, _, full in cases), 302)
        self.assertEqual(sum(beats(q + short) for q, short, _ in cases), 203)

    def test_partial_question(self):
        source = "мо му вус куа и."
        full = "а ми пар вус эм?"
        pairs = [(source, "а ми пар эм?"), (source, "ми пар вус эм?", False, full)]
        self.assertEqual(surface(pairs), [[full, None, 0], [None, "ми пар эм?", 1]])
        self.assertEqual(conversation([[source + "\nми пар вус эм?", True, True]]),
                         [["ok", full, "ми пар эм?", full]])

    def matrix(self, cases, count, successes, preferred=None):
        oracle = formal(cases)
        self.assertEqual(len(cases), count)
        self.assertEqual(sum(x is not None for x in oracle), successes)
        self.assertEqual(sum(x is None for x in oracle), count - successes)
        for case, expected, (actual, _, _) in zip(cases, oracle, surface(cases), strict=True):
            self.assertEqual(expected, actual, case)
        accepted = [(q, short, full, shared) for (q, short, shared), full in zip(cases, oracle) if full]
        replay = conversation([[q + "\n" + full, True, True, shared] for q, _, full, shared in accepted])
        for (q, short, full, _), reply in zip(accepted, replay, strict=True):
            proposal = (preferred or {}).get((q, short), short)
            self.assertEqual(reply, ["ok", None, proposal.split(". ")[-1], full.split(". ")[-1]], q)
        print(f"ShortReply · {len(cases)} pairs compared with Lean, "
              f"{len(accepted)} replays and {oracle.count(None)} refusals")

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_motion_acceptance(self):
        cases = []
        for who, verb, goal, mark, echo in product(
                ("", "а", "и", "ила"), ("ки", "роки", "ру", "но"),
                ("куа и", "куа а", "куа тив", "эн и"), ("ла.", "ла,", "ли.", ""), ("ки", "роки", "ру")):
            cases.append((phrase(who, "мо", verb, goal) + ".", phrase(mark, echo) + ".", False))
        self.matrix(cases, 768, 8)

    def test_movement_and_names(self):
        pairs = [
            ("пувалун, мо ки куа и!", "ла. ки, арун!", "ла. и ки куа а, арун!"),
            ("арун, мо роки куа и.", "ла. вимун, роки.", "ла. вимун, и роки куа а."),
            ("вэлукулун, мо ки куа и!", "ла, ки, арун!", "ла, и ки куа а, арун!"),
            ("мо роки куа и.", "ла, пипулун, роки.", "ла, пипулун, и роки куа а."),
            ("мэралун, а мо ки куа и.", "пипулун, ла. ки.", "пипулун, ла. и ки куа а."),
            ("а мо роки куа и!", "ла, роки!", "ла, и роки куа а!"),
            ("нулун, а мо ки куа и!", "ла, вимун, ки.", "ла, вимун, и ки куа а."),
            ("вимун, а мо роки куа и.", "ла. роки, арилун.", "ла. и роки куа а, арилун."),
        ]
        self.assertEqual([sum(len(re.findall("[аиоуэ]", pair[i])) for pair in pairs)
                          for i in range(3)], [64, 37, 69])
        self.check_pairs(pairs)
        for (q, short, full), row in zip(pairs, conversation([[q + "\n" + full, True, True]
                                                             for q, _, full in pairs]), strict=True):
            self.assertEqual(row, ["ok", None, short.split(". ")[-1], full.split(". ")[-1]], q)
        # When both pauses and length disappear, «ла ру» can also
        # be «ла аруу». Keep the actor and goal audible in this case.
        self.assertIn("аруу", stock())
        self.assertEqual(re.sub(r"(.)\1+", r"\1", "ла" + "аруу"), "лару")
        blocked = [
            ("а мо ру куа и.", "ла. ру."), ("а мо ру куа и.", "ла. и ру куа а."),
            ("а мо ки куа и.", "ла. роки."), ("а мо ки куа и.", "ки."),
            ("а мо ки куа и.", "ла ки."), ("а мо ки куа и.", "ли, ки."),
            ("а мо ки куа и.", "ла. и ки."), ("а мо ки куа и.", "ла. и ки куа о."),
            ("а мо ки куа и.", "ла. и ки лу куа а."), ("а мо ки куа и.", "ла. и ли ки куа а."),
            ("а мо ки куа и.", "ла. и ки куа а бу."), ("а мо ки куа и.", "ла. о ки куа а."),
            ("а мо ки куа и.", "ла. и роки куа а."), ("а мо ки куа и.", "ла. мо ки куа а!"),
            ("а мо ки куа и.", "ла. ки эм?"), ("а мо ки куа и. а мо но.", "ла. ки."),
            ("а мо ки куа и.", "ла. ки. ки."), ("а мо ки куа и.", "ла. арилун ки."),
            ("а мо ки куа и.", "ла. ки, арун, вимун."), ("а мо ки куа и эм?", "ла. ки."),
            ("а мо ки лу куа и.", "ла. ки."), ("а мо ки куа и бу.", "ла. ки."),
            ("а мо ки тоу.", "ла. ки."), ("мо ки.", "ла. ки."),
        ]
        for pair, row in zip(blocked, surface(blocked), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_permission_matrix(self):
        cases = []
        for actor, verb, goal, mark, modal in product(
                ("", "и", "а", "ила"), ("ки", "ру", "роки", "но"),
                ("куа а", "куа и", "куа тив", "лан а"), ("ла.", "ла,", "ли.", ""), ("тал", "ми")):
            cases.append((phrase(actor, "тал", verb, goal, "эм?"), phrase(mark, modal) + ".", False))
        self.matrix(cases, 512, 6)

    def test_permission_keeps_who_can_move_where(self):
        pairs = [
            ("и тал ру куа а эм?", "ла. тал.", "ла. а тал ру куа и."),
            ("пувалун, и тал ки куа а эм?", "ла. тал, арун!", "ла. а тал ки куа и, арун!"),
            ("и тал роки куа а эм?", "ла, тал.", "ла, а тал роки куа и."),
            ("и тал ки куа а эм?", "ла, вимун, тал.", "ла, вимун, а тал ки куа и."),
            ("арун, и тал роки куа а эм?", "ла. вимун, тал.", "ла. вимун, а тал роки куа и."),
            ("и тал ру куа а эм?", "ла, тал, арилун!", "ла, а тал ру куа и, арилун!"),
            ("мэралун, и тал ки куа а эм?", "пипулун, ла. тал.", "пипулун, ла. а тал ки куа и."),
            ("пипулун, и тал ру куа а эм?", "ла, арун, тал.", "ла, арун, а тал ру куа и."),
        ]
        self.assertEqual([sum(len(re.findall("[аиоуэ]", pair[i])) for pair in pairs)
                          for i in range(3)], [69, 30, 72])
        self.check_pairs(pairs)
        replay = conversation([[q + "\n" + full, True, True] for q, _, full in pairs])
        for (q, short, full), row in zip(pairs, replay, strict=True):
            self.assertEqual(row, ["ok", None, short.split(". ")[-1], full.split(". ")[-1]], q)
        q = "и тал ру куа а эм?"
        # After loss of boundary and length, «та ал» and «та аал» resemble
        # «тал». Neither can answer this question as a grammatical clause.
        for other in ("та ал", "та аал"):
            self.assertEqual(re.sub(r"(.)\1+", r"\1", other.replace(" ", "")), "тал")
            self.assertEqual(speech([(q + "\nла. " + other + ".",)])[0][-1][:3], ["outside", None, None])
        blocked = [
            (q, "ла. та ал."), (q, "ла. та аал."),
            (q, "ла тал."), (q, "ли. тал."), (q, "тал."), (q, "ла. тал эм?"), (q, "ла. тал лу."),
            (q, "ла. тал. тал."), (q, "ла. и тал ру куа а."), (q, "ла. а тал ки куа и."),
            (q, "ла. а тал ру куа о."), (q, "ла. а тал ру лу куа и."), (q, "ла. а тал ру куа и бу."),
            ("и тал ру куа а.", "ла. тал."), ("и тал ру лу куа а эм?", "ла. тал."),
            ("и ли тал ру куа а эм?", "ла. тал."), ("и тал ру куа а бу эм?", "ла. тал."),
            ("и тал ру куа а эм? и тал ки куа а эм?", "ла. тал."),
        ]
        for pair, row in zip(blocked, surface(blocked), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_manner_matrix(self):
        cases = []
        for actor, (verb, target), tense, answer in product(
                ("а", "и", ""), (("вэл", "и"), ("вэл", "а"), ("мит", ""), ("ки", ""),
                              ("ру", ""), ("роки", ""), ("но", "")), ("", "лэ", "ло", "лу"),
                ("мулому", "ратэс", "носу", "сиу", "лику", "тарону", "тисэку",
                 "нутану", "локу", "тоу", "мулом", "му ло му", "мулом у")):
            cases.append((phrase("эмти", actor, verb, tense, target) + "?", answer + ".", False))
        self.matrix(cases, 1092, 108)

    def test_manner_keeps_action_time_and_address(self):
        pairs = [
            ("эмти а вэл и?", "мулому.", "и вэл а мулому."),
            ("арун, эмти а вэл лу и?", "ратэс, вимун!", "и вэл лу а ратэс, вимун!"),
            ("эмти а вэл лэ и?", "пипулун, лику.", "пипулун, и вэл лэ а лику."),
            ("эмти а роки ло?", "носу.", "и роки ло носу."),
            ("эмти а ки лу?", "сиу.", "и ки лу сиу."),
            ("вимун, эмти а ру?", "мулому, арун.", "и ру мулому, арун."),
            ("эмти а мит ло?", "тисэку.", "и мит ло тисэку."),
            ("эмти а мит?", "тарону.", "и мит тарону."),
        ]
        self.assertEqual([sum(len(re.findall("[аиоуэ]", pair[i])) for pair in pairs)
                          for i in range(3)], [45, 27, 52])
        self.check_pairs(pairs)
        replay = conversation([[q + "\n" + full, True, True] for q, _, full in pairs])
        for (q, short, full), row in zip(pairs, replay, strict=True):
            self.assertEqual(row, ["ok", None, short, full], q)

    def test_manner_word_boundaries(self):
        # Check the words the speaker actually has. Alternative segmentations
        # can become ordinary clauses in a different dialogue.
        common = ("мулому", "ратэс", "носу", "сиу", "лику")
        speech_only = ("тарону", "тисэку")
        words = stock()
        options = common + speech_only
        for adverb in options:
            self.assertEqual([w for w in words if heard(w) == heard(adverb)], [adverb])
        # A standalone lexical entry may answer only with a real manner.
        # Check the whole active dictionary, including new adverbs.
        for question in ("эмти а вэл и?", "эмти а ки лу?", "эмти а мит?"):
            results = surface([(question, w + ".") for w in words])
            accepted = {w for w, row in zip(words, results, strict=True) if row[0]}
            self.assertEqual(accepted, set(options if question == "эмти а мит?" else common))
        exact = cuts(words, options, loss=False)
        reduced = cuts(words, options, loss=True)
        self.assertIn(("му", "ло", "му"), exact["мулому"])
        self.assertIn(("мулом", "у"), exact["мулому"])
        self.assertTrue(all(parts <= reduced[w] for w, parts in exact.items()))
        self.assertEqual([sum(map(len, readings.values())) for readings in (exact, reduced)], [7, 34])
        cases = []
        for word, alternatives in reduced.items():
            verbs = ("мит",) if word in speech_only else ("ки", "ру", "роки", "мит", "вэл")
            for verb, tense, alternative in product(verbs, ("", "лэ", "ло", "лу"), sorted(alternatives)):
                q = phrase("эмти а", verb, tense, "и" if verb == "вэл" else "")
                cases.append((q + "?\n" + " ".join(alternative) + ".",))
        self.assertEqual(len(cases), 456)
        for case, rows in zip(cases, speech(cases), strict=True):
            self.assertEqual(rows[0][0], "ok", case)
            self.assertIn(rows[-1][0], ("context", "outside"), case)
            self.assertEqual(rows[-1][1:3], [None, None], case)

    def test_manner_limits(self):
        q = "эмти а вэл и?"
        blocked = [(q, answer + ".") for answer in (
            "нутану", "локу", "тусому", "вилу", "тумло", "лулу", "тоу", "ааму", "ааму мулому",
            "мулом", "мулом у", "му ло му", "ли мулому", "ла, мулому", "мулому бу", "мулому. мулому",
            "и вэл а нутану", "и вэл ло а мулому", "и ли вэл а мулому", "и вэл о мулому", "а вэл и мулому",
        )] + [(question + "?", "мулому.") for question in (
            "эмти а вэл", "эмти аа вэл и", "эмти а вэл ии", "эмти о вэл и", "эмти а вэл о", "эмти а ли вэл и",
            "эмти а вэл и бу", "эмти а вэл и эм", "эмти а вэл и? эмти а мит", "эмти а ки куа тив",
            "эмти а ролу мит", "эмти а мит носу", "эмти а ри", "эмлу а вэл и", "а вэл и эм",
        )]
        for pair, row in zip(blocked, surface(blocked), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    def test_motion_needs_the_first_pair_of_people(self):
        q = "Mia → Lia: а мо ки куа и."
        a = "Lia → Mia: ла. ки."
        cases = [
            (q+"\n"+a, "group"),
            (q+"\nLia → Rin: ла. ки.", "group"),
            (q+"\nRin → Mia: ла. ки.", "group"),
            (q+"\nLia → Mia: #1 ла. ки.", "group"),
            (q+"\n\n"+a, "group"),
            (q+"\nLia → Mia: мали.\n"+q+"\n"+a, "group"),
            ("и мит тэ «а мо ки куа и.» эт.\nла. ки.",),
            ("а мо ки куа и.\n«ла. ки.»",),
        ]
        direct, *blocked = speech(cases)
        self.assertEqual(direct[-1][:2], ["ok", "и ки куа а."])
        for case, rows in zip(cases[1:], blocked, strict=True):
            self.assertEqual(rows[-1][:3], ["context", None, None], case)

    def test_dialogues_and_replay(self):
        main = core_dialogues.build()[0]
        all_pairs = study.build(core=True)[1]["scenes"]
        for deck, n, gain, prior in [(main, 100, 44, {14,26,32,38,41,68,71,72}),
                                     (all_pairs, 117, 50, {14,26,32,41,68,71,72,108,111})]:
            pairs = [(a[0], b[0], True) for a, b in deck]
            self.assertEqual(len(pairs), n)
            # The owner and the request already have a partial reading.
            # Require both spellings to recover the same independent clause.
            targets = ["то ри тив сулила." if q.startswith("эмси ") else
                       "ла. а мо кэ ил." if raw == "ла. мо кэ ил." else raw for q, raw, _ in pairs]
            offers = surface([(*pair, full) for pair, full in zip(pairs, targets, strict=True)])
            baseline = [offers[i-1] for i in prior]
            self.assertTrue(all(short for _, short, _ in baseline))
            self.assertEqual(sum(saved for _, _, saved in baseline), 18 if n == 100 else 21)
            new = {12,47,49,66,67,79} if n == 100 else {12,18,49,66,67,79,109}
            described = {13,46,73} if n == 100 else {46,73,104}
            personal = {65,69,90,93,98} if n == 100 else {65,69,90,93,116}
            reciprocal = {75, 78} if n == 100 else {75, 78, 112}
            for i in reciprocal:
                self.assertEqual(offers[i-1], [None, "ли, а кэ ло.", 3] if i == 75 else [None, "ила наа.", 1])
            new_replies = {77} if n == 100 else {77, 100}
            self.assertEqual(offers[76], [None, "мил.", 2])
            if n == 117:
                self.assertEqual(offers[99], [None, "на мэмиам!", 3])
            proposals = {10, 29} if n == 100 else {10, 29, 94, 107}
            self.assertEqual(offers[9], [None, "ла, ила мо!", 1])
            self.assertEqual(offers[28], [None, "ла, ила мо.", 1])
            if n == 117:
                self.assertEqual(offers[93], [None, "лэм ну эм?", 7])
                self.assertEqual(offers[106], [None, "ла, ила мо.", 1])
            reports = {37, 84} if n == 100 else {9, 37, 84, 98}
            grant = 59 if n == 100 else 110
            self.assertEqual(offers[grant-1], [None, "ла. тал.", 5])
            approach = 97 if n == 100 else 115
            self.assertEqual(offers[approach-1], [None, "ла. ки.", 4])
            reports.update((approach, 95))
            self.assertEqual(offers[94], [None, "ла. ну сим ариам сим.", 3])
            self.assertEqual(offers[36], [None, "ла. ну сим!", 1])
            self.assertEqual(offers[83], [None, "ла, коур ин тив.", 1])
            if n == 117:
                self.assertEqual(offers[8], [None, "ла, ри тоу.", 1])
                self.assertEqual(offers[97], [None, "ри тоу.", 1])
            contact_turns = {43, n} | reciprocal | new_replies | proposals | reports
            existing = [result for i, result in enumerate(offers, 1)
                        if i not in (new | described | personal | contact_turns) and result[1]]
            self.assertEqual(len(existing), 17 if n == 100 else 19)
            self.assertEqual(sum(saved for _, _, saved in existing), 35 if n == 100 else 40)
            before = [result for i, result in enumerate(offers, 1)
                      if i not in (described | personal | contact_turns) and result[1]]
            self.assertEqual(len(before), 23 if n == 100 else 26)
            self.assertEqual(sum(saved for _, _, saved in before), gain)
            previous = [result for i, result in enumerate(offers, 1)
                        if i not in (personal | contact_turns) and result[1]]
            self.assertEqual(len(previous), 26 if n == 100 else 29)
            self.assertEqual(sum(saved for _, _, saved in previous), gain + 4)
            warm = [result for i, result in enumerate(offers, 1) if i not in contact_turns and result[1]]
            self.assertEqual(len(warm), 31 if n == 100 else 34)
            self.assertEqual(sum(saved for _, _, saved in warm), gain + 9)
            earlier = [r for i, r in enumerate(offers, 1) if i not in reports]
            self.assertEqual(sum(bool(short) for _, short, _ in earlier), 38 if n == 100 else 45)
            self.assertEqual(sum(saved for _, _, saved in earlier), 63 if n == 100 else 81)
            legacy = [r for i, r in enumerate(offers, 1) if i not in reciprocal | new_replies | proposals | reports]
            self.assertEqual(sum(saved for _, _, saved in legacy), gain + 11)
            legacy = [r for i, r in enumerate(offers, 1) if i not in new_replies | proposals | reports]
            self.assertEqual(sum(saved for _, _, saved in legacy), 59 if n == 100 else 66)
            legacy = [r for i, r in enumerate(offers, 1) if i not in proposals | reports]
            self.assertEqual(sum(saved for _, _, saved in legacy), 61 if n == 100 else 71)
            before_approach = [r for i, r in enumerate(offers, 1) if i not in (approach, 95)]
            self.assertEqual(sum(bool(short) for _, short, _ in before_approach), 40 if n == 100 else 49)
            self.assertEqual(sum(saved for _, _, saved in before_approach), 65 if n == 100 else 85)
            self.assertEqual(sum(saved for _, _, saved in offers), 72 if n == 100 else 92)
            replay = conversation([[q + "\n" + full, True, True, shared] for q, full, shared in pairs])
            comparisons = []
            for (q, raw, shared), full, (read, short, _), reply in zip(pairs, targets, offers, replay, strict=True):
                self.assertIsNone(read, (q, full))
                if not short:
                    continue
                self.assertEqual(reply, ["ok", None if full == raw else full.split(". ")[-1],
                                         short.split(". ")[-1], full.split(". ")[-1]], q)
                comparisons.append((q, short, shared))
            expected = [full for full, (_, short, _) in zip(targets, offers, strict=True) if short]
            self.assertEqual(len(expected), 42 if n == 100 else 51)
            if BUILT.is_file():
                self.assertEqual(formal(comparisons), expected)
            separate = surface([(q, raw, False, full) for (q, raw, _), full in zip(pairs, targets, strict=True)])
            previous = [result for i, result in enumerate(separate, 1)
                        if i not in (personal | contact_turns) and result[1]]
            self.assertEqual(len(previous), 21 if n == 100 else 24)
            self.assertEqual(sum(saved for _, _, saved in previous), 41 if n == 100 else 47)
            warm = [result for i, result in enumerate(separate, 1) if i not in contact_turns and result[1]]
            self.assertEqual(len(warm), 24 if n == 100 else 27)
            self.assertEqual(sum(saved for _, _, saved in warm), 44 if n == 100 else 50)
            legacy = [r for i, r in enumerate(separate, 1) if i not in new_replies | proposals | reports]
            self.assertEqual(sum(bool(short) for _, short, _ in legacy), 28 if n == 100 else 32)
            self.assertEqual(sum(saved for _, _, saved in legacy), 50 if n == 100 else 57)
            legacy = [r for i, r in enumerate(separate, 1) if i not in proposals | reports]
            self.assertEqual(sum(bool(short) for _, short, _ in legacy), 29 if n == 100 else 34)
            self.assertEqual(sum(saved for _, _, saved in legacy), 52 if n == 100 else 62)
            earlier = [r for i, r in enumerate(separate, 1) if i not in reports]
            self.assertEqual(sum(bool(short) for _, short, _ in earlier), 31 if n == 100 else 38)
            self.assertEqual(sum(saved for _, _, saved in earlier), 54 if n == 100 else 72)
            before_approach = [r for i, r in enumerate(separate, 1) if i not in (approach, 95)]
            self.assertEqual(sum(bool(short) for _, short, _ in before_approach), 33 if n == 100 else 40)
            self.assertEqual(sum(saved for _, _, saved in before_approach), 56 if n == 100 else 74)
            self.assertEqual(sum(bool(short) for _, short, _ in separate), 35 if n == 100 else 42)
            self.assertEqual(sum(saved for _, _, saved in separate), 63 if n == 100 else 81)
            self.assertEqual({i for i, (a, b) in enumerate(zip(offers, separate, strict=True), 1) if a != b},
                             {9,38,73,74,79,93,98} if n == 100 else {9,73,74,79,93,98,103,108,116})

    def test_personal_cost(self):
        pairs = [
            ("вимун, эмкуа ки лу?", "нулун, ли та.", "нулун, и ли та."),
            ("эмбо о ри ло?", "ли ро, вимун.", "и ли ро, вимун."),
            ("эмас у би ло?", "ли тим.", "и ли тим."),
            ("эмлу а ру лу?", "ли та ло.", "и ли та ло."),
            ("ила ру лу эм?", "мэу, арилун!", "и мэу, арилун!"),
            ("ила лип лу ко ка эм?", "вимун, нэм.", "вимун, и нэм."),
            ("и ли ра тэ а ли роки лу эт.", "тим а.", "и тим а."),
            ("и мэу тэ а но лу.", "вимун, рэл а.", "вимун, и рэл а."),
        ]
        self.check_cost(pairs, [51, 27, 35])

    def test_independent_readings(self):
        pairs = [
            ("мо му вус куа и.", "вимун, ми пар эм?", "вимун, а ми пар вус эм?"),
            ("нулун, ро мон сули эм?", "ла. вимун, сула ри сим!", "ла. вимун, мон сула ри сим!"),
            ("пи ви там сули эм?", "ли, ва.", "ли, и пи ва там сула."),
            ("пи ви там сули эм?", "ли, сули.", "ли, и пи ви там сули."),
            ("пи ло ви там сулила эм?", "ли, ва.", "ли, и пи ло ва там сулила."),
            ("а ми пар ил эм?", "ли, нар, вимун.", "ли, и ми нар ил, вимун."),
            ("а сум вус эм?", "ла. вимун, мо кэ!", "ла. вимун, а мо кэ вус!"),
            ("нулун, мо ролу ру!", "ла. ролу ру лу.", "ла. и ролу ру лу."),
            ("эмас а пи ло?", "луа и ри ло ин там, ну.", "луа и ри ло ин там, и пи ло ну."),
            ("и мэу тэ а ки лу эт.", "вимун, лулу ки.", "вимун, лулу и ки."),
            ("а ру лу эм?", "ми ру!", "и ми ру!"),
            ("эмас и ро?", "тэ о но ло эт.", "а ро тэ о но ло эт."),
            ("эмас а нэм?", "тэ у ли роки лу!", "и нэм тэ у ли роки лу!"),
            ("эмас а нэм?", "тэ у роки лу!", "и нэм тэ у роки лу!"),
            ("эмас о ро?", "вимун, тэ у но ло.", "вимун, о ро тэ у но ло."),
            ("та тэ эмбо о ри эт эм?", "ин там.", "о ри ин там."),
            ("ми нум эм?", "ми но, вимун.", "и ми но, вимун."),
            ("ми ки эм?", "ла, куа там.", "ла, и ми ки куа там."),
            ("ми ру эм?", "ла. ми роки куа тив сулила.", "ла. и ми роки куа тив сулила."),
            ("а му ло вус куа и эм?", "ла. эмбо вус?", "ла. эмбо вус ри?"),
            ("би ас и эм?", "ла, бис а.", "ла, и бис а."),
            ("би ло ас и эм?", "ла, бис а.", "ла, и бис ло а."),
            ("и пи лу ар эм?", "ли, ну.", "ли, а пи лу ну."),
            ("а пи ло ар эм?", "ли, ну, вимун.", "ли, и пи ло ну, вимун."),
            ("ти ри сим эм?", "ли. пар.", "ли. ти ри пар."),
            ("а нум ил эм?", "ли, нэпу.", "ли, и нум нэпу."),
            ("а ки лу эм?", "ли, о.", "ли, о ки лу."),
            ("ки сиу эм?", "ли, вимун, носу.", "ли, вимун, и ки носу."),
            ("а ки лу эм?", "ла. на эм?", "ла. а ки лу эм?"),
            ("ми нум эм?", "ли. на эм?", "ли. а ми нум эм?"),
            ("и но лу.", "на и.", "на и но лу."),
            ("и ки сиу.", "на и.", "на и ки сиу."),
            ("и нум ил.", "на и.", "на и нум ил."),
            ("и ки лулу.", "на и.", "на и ки лулу."),
            ("и нум ло ил.", "вимун, на и!", "вимун, на и нум ло ил!"),
        ]
        self.check_pairs(pairs)

    def check_pairs(self, pairs):
        decoded = surface([(q, short) for q, short, _ in pairs])
        encoded = surface([(q, full) for q, _, full in pairs])
        for (q, short, full), (got, _, _), (_, proposal, saved) in zip(pairs, decoded, encoded, strict=True):
            self.assertEqual(got, full, (q, short))
            self.assertEqual(proposal, short, (q, full))
            self.assertEqual(saved, len(re.findall("[аиоуэ]", full)) - len(re.findall("[аиоуэ]", short)))

    def test_refusal(self):
        bad = [
            ("би ло ас и эм?", "и би а эна ли тим а."),  # would supply a different tense
            ("бис и эм?", "би а эна ли тим."), ("бис и эм?", "би эна ли тим а."),
            ("бис и эм?", "би а эна ли тим лу а."),  # лу а → луа
            ("бис и эм?", "би а эна у ли тим а."), ("бис и эм?", "би а эна ли мил а."),
            ("бис и эм?", "би а эна ли тим а?"), ("бис и эм?", "би а эна ли тим а, арун, вимун."),
            ("бис и эм?", "ли, би а."), ("бис и эм?", "ли. би а эна ли тим а."),
            ("бис и эм?", "ла, би а эна ли тим а."), ("бис и эм?", "ли би а."),
            ("а ли би ас и эм?", "би а."), ("и бис а эм?", "би а."), ("бис о эм?", "би а."),
            ("и ли мэу тэ а но лу эт.", "мэу тэ а но лу эт."),
            ("и мэу тэ а ли но лу эт.", "мэу тэ а но лу эт."),
            ("и мэу тэ а но лу эт.", "мэу тэ а но лу."), ("и мэу тэ а но лу.", "мэу тэ а но лу эт."),
            ("и мэу тэ а но лу эт.", "мэу тэ а но ло эт."),
            ("и мэу тэ а но лу эт.", "мэу тэ а ли но лу эт."),
            ("и мэу тэ а ру лу.", "мэу тэ а ру лу."),  # а ру → аруу
            ("эмбо а ри?", "та."), ("эмбо а ри?", "ли, та."), ("эмбо а ри?", "ли. та."),
            ("эмбо а ри?", "ли ли та."), ("эмбо а ри?", "ли та эм?"),
            ("а пи ил эм?", "ли та."), ("а ли та эм?", "ли та."), ("а та эм?", "ли та."),
            ("эмбо а ри?", "а ли та."), ("эмбо у ри?", "у ли та."),
            ("эмбо у ри?", "ли та тэ а ки эт."), ("эмбо у ри?", "ла. ли та."),
            ("эмлу у ролу пи лу наа?", "ли та."), ("эмбо а ри? эмбо а ки?", "ли та."),
            ("а ки лу эм?", "мо мэу."), ("а ки лу эм?", "мэу эм?"), ("а ки лу эм?", "мэу ки."),
            ("а ки лу эм?", "мэу лулу."), ("а ки лу эм?", "мэу тэ а ки лу эт."),
            ("а ки лу эм?", "ла, мэу."), ("а ки лу эм?", "ли мэу."),
            ("а ки лу эм?", "и мэу лу."), ("а ли ки лу эм?", "мэу."), ("а ки лу лим?", "мэу."),
            ("о ки лу эм?", "мэу."), ("мо ки лу.", "мэу."), ("а мо мэу.", "мэу."),
            ("и ра тэ а ки лу.", "тим и."), ("и ра тэ о ки лу.", "тим а."),
            ("и ли ра тэ а ки лу.", "ли тим а."), ("и ра тэ а ки лу.", "мил а."),
            ("и ли ра тэ а ки лу. и тим а.", "тим а."), ("и ра тэ а ки лу эт эм?", "тим а."),
            ("а мо ри ри тоу.", "ри тоу."), ("а мо ри тоу.", "и ри тоу."),
            ("бис бис эм?", "ла, ри тоу."), ("бис бис эм?", "ла, и ри тоу."),
            ("бис бис эм?", "ли, ри тоу.", True), ("а мо ри воу.", "ри тоу.", True),
            ("мо му ил куа и.", "ми нар."), ("мо му ил куа и.", "а ми нар вус эм?"),
            ("мо му ил куа о.", "ми нар эм?"), ("мо му ил на вус куа и.", "ми нар эм?"),
            ("мо ли му ил куа и.", "ми нар эм?"), ("мо му ил бу куа и.", "ми нар эм?"),
            ("мо му ил куа и. мо му вус куа и.", "ми нар эм?"),
            ("ро мон сули эм?", "ла. сули ри сим."), ("ро мон сули эм?", "ла, сула ри сим."),
            ("ро мон сули эм?", "ла. мон ри сим."), ("ро мон сули эм?", "ла. сула сим."),
            ("ро мон сули эм?", "ла. мон сули ри сим."), ("ро мон сули эм?", "ла. мон сула ри ло сим."),
            ("то ри там сула эм?", "ли, сули ри воу."), ("то ри там сула эм?", "ли, сули ри тоу.", True),
            ("то ри там сула эм?", "ли, сула ри воу.", True), ("то ри там сула эм?", "ли, ри воу.", True),
            ("а пи ви там сули эм?", "ли, и пи ва там сули."),  # both property and owner changed
            ("а пи ви там сули эм?", "ли, сула."),  # «your» still points to the original owner
            ("а пи ви там сули эм?", "ли, и пи ва тив сула."),
            ("а пи ло ви там сули эм?", "ли, и пи лу ва там сула."),
            ("а пи ви там сули эм?", "ли, и пи ва там."), ("а пи ви там сули эм?", "ли, и ли пи ва там сула."),
            ("а пи ви там сулии эм?", "ли, ва."), ("а пи ви там сулааа эм?", "ли, ва."),
            ("а пи ви там сули эм?", "ла. на эм?"), ("и пи ви там сули.", "на и."),
            ("а пи ви там бу эм?", "ли, ва."), ("а ли пи ви там эм?", "ли, ва."),
            ("а пи ви там на ви тив эм?", "ли, ва."), ("а пи ви там эм? а пи ви тив эм?", "ли, ва."),
            ("а ми нар ил эм?", "ли, нар."), ("а ми нар ил эм?", "ли пар."),
            ("а ми нар ил эм?", "ла. а ми пар ил эм?"), ("и нум нар ил.", "на и нум пар ил."),
            ("а ми нар ил лам?", "ла. на эм?"), ("и ли нум нар ил.", "на и."),
            ("му ло ил куа и эм?", "ли, а кэ ло эн и."),  # эн и → эни
            ("а сум ил эм?", "ла. мо кэ вус."), ("сум ил эм?", "ли. мо кэ."),
            ("а ли сум ил эм?", "ла. мо кэ."), ("сум ил бу эм?", "ла. мо кэ."),
            ("а сум ил на вус эм?", "ла. мо кэ."), ("сум ил эм?", "ла, мо кэ."),
            ("сум ил эм? сум вус эм?", "ла. мо кэ."), ("сум ил эм?", "ла. мо му."),
            ("а мо ролу мит.", "ла. ролу мит ло."), ("а мо ролу мит.", "ла. мит лу."),
            ("а мо ли ролу мит.", "ла. ролу мит лу."), ("а мо ки.", "ла. ролу ки лу."),
            ("а мо ролу мит.", "ла. ролу ки лу."), ("а мо ролу мит.", "ли. ролу мит лу."),
            ("эмас а би ло?", "луа и ри ло ин тив мон."), ("эмас а би ло?", "луа и ри лу ин тив, мон."),
            ("эмас а би ло?", "луа у ри ло ин тив, мон."), ("эмас а би ло?", "луа и ри ло ин тив, и пи ло мон."),
            ("эмас а би ло?", "луа и ри ло ин тив, и би лэ мон."), ("эмас а би ло?", "луа и ри ло ин тив, ли мон."),
            ("эмас а би ло?", "луа и ри ло ин тив, мон. ну."), ("эмас а би ло?", "луа и ри ло. ин тив, мон."),
            ("эмас а би ло?", "луа и ри ло ин тив, мон сули."), ("эмас а би ло?", "луа и ри ло ин тив, тэ а но."),
            ("и мэу тэ а роки лу.", "лулу ки."), ("и мэу тэ а роки лу.", "лулу у роки."),
            ("и мэу тэ а роки лу.", "лулу и роки лу."), ("и мэу тэ у роки лу.", "лулу роки."),
            ("и мэу тэ а ли роки лу.", "лулу роки."), ("и мэу тэ а роки ло.", "лулу роки."),
            ("и мэу тэ а роки лу эт. и мэу тэ а ки лу.", "лулу роки."),
            ("а роки лу эм?", "ми ки."), ("а роки лу эм?", "и ми."),
            ("а роки лу эм?", "ла, ми роки."), ("а роки лу эм?", "и ми роки лу."),
            ("и роки лу эм?", "ми роки."), ("а ли роки лу эм?", "ми роки."),
            ("то ри ви там эм?", "ла, ви там."), ("то ри ви там эм?", "ла, сим там.", True),
            ("во ри ви там эм?", "ла, ви ти.", True), ("во ри ви там эм?", "ла, там.", True),
            ("а ри вэн эм?", "ла. ми ру куа там сулии."), ("а ри вэн эм?", "ли. ми ру куа там сули."),
            ("эмас а нэм? эмас а ро?", "тэ у но."),
            ("эмас а нэм?", "тэ а ру лу."),  # а ру → аруу
            ("эмас а нэм?", "тэ у ки лу!"),  # у ки → уки, six
            ("эмас а нэм?", "тэ у ли ли но."), ("эмас а нэм?", "тэ у но эт эт."),
            ("эмас а нэм?", "тэ у но на а ки."), ("эмас а нэм?", "тэ у ли."),
            ("эмас а нэм?", "тэ у но эт. а ки."), ("эмас а ро?", "тэ аа ки."),
            ("эмас а ро?", "ла, тэ а но."), ("эмас а ро?", "о ро тэ а но."),
            ("эмси то ри ти?", "сулила."), ("эмси то ри ти?", "там сулила.", True),
            ("эмси то ри ти?", "сулии.", True), ("эмси то ри ти?", "и.", True),
            ("ми ки эм?", "ла, тив."), ("ми ки эм?", "ла, ин а."),
            ("ми ки эм?", "ла, и ми ру ин тив."), ("ми ки эм?", "ла, и ки ин тив."),
            ("ми ки эм?", "ла, и ми ки ин тив бу."), ("а ли ми ки эм?", "ла, ин там."),
            ("а ми ли ки эм?", "ла, ин там."), ("а ми ки лу эм?", "ла, ин там."),
            ("ми ки эм?", "ла, и ми ки ин там сули."), ("ми ки эм?", "а ми но."),
            ("ми ки эм?", "ми ки."), ("и ми ки эм?", "ми но."),
            ("а ри ин там эм?", "ли, ин тив."),  # same vowel on both sides
            ("та тэ эмбо о ри эт эм?", "тив."), ("та тэ эмбо о ри эт эм?", "куа тив."),
            ("та тэ эмбо о ри эт эм?", "ла, ин тив."), ("та тэ эмбо а ри эт эм?", "ин тив."),
            ("та тэ эмбо о ри эт эм?", "у ри ин тив."), ("та тэ эмбо о ри эт эм?", "о ри воу."),
            ("и тал ру куа а эм?", "ла. тал ру куа а."), ("и тал ру куа а эм?", "ли. тал ру куа и."),
            ("а ри лу тоу эм?", "ла. ри лу тоу."), ("а ри лу тоу эм?", "ла. ри ло тоу.", True),
            ("а му лу ил куа и эм?", "ла. эмбо вус?"), ("а му лу ил куа и эм?", "ла. эмбо ил."),
            ("а му лу ил куа и эм?", "ла, эмбо ил?"), ("а му лу ил куа и эм?", "ли. эмбо ил?"),
            ("", "ли, ну."), ("пи ло ар эм? пи ло ар эм?", "ли, ну."),
            ("пи ло ар эм? и ки.", "ли, ну."), ("пи ло ар эм?", "ли, ну. ну."),
            ("пи ло ар эм?", "ли ну."), ("пи ло ар эм?", "ли, ли ну."),
            ("пи ло ар эм?", "ли, и ли пи ло ну."), ("пи ло ар эм?", "ли, ну?"),
            ("пи ло ар эм?", "ли, и пи ну."), ("пи ло ар эм?", "ли, о пи ло ну."),
            ("пи ло ар эм?", "ли, ил."), ("пи ло ар эм?", "ли, нуу."),
            ("пи ло ар эм?", "ли, и пи ло ил."), ("пи ло ар эм?", "ли, и пи ло бу ну."),
            ("пи ло ар эм?", "ли, и пи ло ну, вимун, нулун."),
            ("пи ло ар бу эм?", "ли, ну."), ("пи ло ар лам?", "ли, ну."),
            ("а ли пи ар эм?", "ли, ну."), ("а ли ли пи ар эм?", "ли, ну."),
            ("а тиа пи ар эм?", "ли, ну."), ("а пи ло ка ар эм?", "ли, ну."),
            ("а ми тэ и пи ар эт эм?", "ли, ну."), ("а пи ас и эм?", "ли, у."),
            ("аа ки эм?", "ли, о."), ("имэ ки эм?", "ли, о."), ("и ки эм?", "ли, а."),
            ("а ки эм?", "ли, и."), ("а ки эм?", "ли, ии."), ("ила ки эм?", "ли, о."),
            ("то ри ари эм?", "ли, ну."), ("аруу а роки лу эм?", "ли, ну."),
            ("лэлэ а ки лэ эм?", "ли, лулу."), ("тумлу а ки лу эм?", "ли. тумло."),
            ("тумло ки эм?", "ли. тумлу."), ("а ки тумло эм?", "ли. тумлу."),
            ("а ми но эм?", "ли, нум."), ("ву ло эм?", "ли, нум ил."),
            ("нэм лап эм?", "ли, ил."), ("мил и эм?", "ла. вимун, и мил а."),
            ("и мил а.", "на и."), ("и мэло а.", "на и."), ("и ли но.", "на и."),
            ("а ву эм?", "на эм?"), ("а ву эм?", "ли, на эм?"), ("а ли ву эм?", "ла. на эм?"),
            ("и ки эм?", "ла. на эм?"), ("о ву эм?", "ла. на эм?"), ("а ки лам?", "ли. на эм?"),
            ("и но ло.", "на и но лу."), ("и ки сиу.", "на и ки носу."),
            ("и ву.", "на и ву ил."), ("и ки.", "на и нум."), ("аруу и ки.", "на и."),
        ]
        for pair, row in zip(bad, surface(bad), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    def test_integrated_boundaries(self):
        for result in conversation([[s, True, True] for s in [
                "пи ар эм? пи ло ар эм?\nли, ну.", "пи ар эм?\n\nли, ну.",
                "пи ар эм?\nли ну.", "а ли пи ар эм?\nли, ну."]]):
            self.assertIsNone(result[1], result)
            self.assertIsNone(result[2], result)


if __name__ == "__main__":
    unittest.main()
