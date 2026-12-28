"""Independent surface cases for the direct-object slot of a short reply.

The actor and carried links in each pair follow the questioner's perspective.
We supply both perspectives up front, including unresolved groups. No JavaScript
output goes into Lean or vice versa. A full answer is linked only if it preserves
the question's frame. Reducing the complete phrase for speech is a separate
decision, also subject to pronunciation and context checks.
"""
from collections import Counter
from itertools import product
import json
import subprocess
import unittest

from test_input_talk import LEAN, ROOT, SCRIPT, sources

# Each source word is paired with its form in a reply. All 13 ordinary
# persons and all 6 distinct clear variants occur, including the 7 with
# no automatic exchange of viewpoint in a two-person conversation.
PERSON = {
    "и": "а", "а": "и", "о": "о", "у": "у", "э": "э", "ила": "ила",
    "ии": None, "инэ": None, "аа": None, "ааа": None, "оо": "оо", "уу": "уу", "ээ": "ээ",
    "имэ": None, "амэ": None, "авэ": None, "омэ": "омэ", "умэ": "умэ", "эмэ": "эмэ",
}
VERBS = ("пи", "би", "бис", "нум", "ву", "ко", "сум", "му", "кэ")
SITES = ("ин", "ба", "бо", "ни", "лав", "нэн", "бэпул", "сапэр", "синэс")
TIMES = ("", " ло", " лэ", " лу")


def cases():
    # question, proposed short answer, whole line to check independently,
    # expected expansion, expected extracted object, decision category
    for v, prep, tense, neg, obj in product(VERBS, SITES, TIMES, ("", " ли"), ("ил", "мулом пува")):
        body = f"{neg} {v}{tense}"
        question = f"эмас а{body} {prep} там"
        full = f"и{body} {obj} {prep} там"
        yield question, obj, full, full, obj, "location"

    # Swapping a participant from the question must never swap an owner
    # newly introduced by the respondent. An unresolved actor or other role
    # blocks a short answer even if the remaining nouns are individually clear.
    for (a, b), (other, switched), (v, marker) in product(
            PERSON.items(), PERSON.items(), (("му", "куа"), ("кэ", "эн"))):
        question = f"эмас {a} {v} ло {marker} {other}"
        obj = "мон сули" if v == "му" else "нар ил"
        full = f"{b or a} {v} ло {obj} {marker} {switched or other}"
        if b and switched:
            yield question, obj, full, full, obj, "transfer"
        else:
            yield question, obj, full, "", "", "unresolved"

    # Simultaneous source, recipient and location. The subject and the
    # possessor of the site belong to the question; the object is new.
    for (owner, switched), v, obj in product(
            PERSON.items(), ("му", "кэ"), ("кити ви ари", "мон сула", "сим ну сули", "ви вэви")):
        q = f"эмас и {v} лу эн у куа а ин тив сул{owner}"
        full = f"а {v} лу {obj} эн у куа и ин тив сул{switched or owner}"
        if switched:
            yield q, obj, full, full, obj, "three links"
        else:
            yield q, obj, full, "", "", "unresolved"

    for v, a, obj in product(VERBS, ("и", "а", "ила"), PERSON):
        q = f"эмас {a} {v} ин тив"
        full = f"{PERSON[a]} {v} {obj} ин тив"
        if v in ("пи", "би", "бис") and not (obj == PERSON[a] and obj in ("и", "а")):
            yield q, obj, full, full, obj, "personal object"
        else:
            yield q, obj, full, "", "", "incompatible person"

    # A missing explicit complement is a valid object-final frame.
    for v, obj in product(VERBS, ("ил", "ви вэви", "нэпу", "мон сула", "кити ти")):
        q = f"эмас ила {v} ло"
        full = f"ила {v} ло {obj}"
        yield q, obj, full, full, obj, "final"

    # Invalid fragments and questions are supplied to both readers.
    for q, obj in product(
            ["эмас а нум ло ин тив", "эмас а му ло куа и", "эмас а кэ ло эн о"],
            ["бу", "ла", "ли", "мо", "эн и", "ин тив", "куа а", "ил нар", "нум", "кити тиам"]):
        yield q, obj, "и пи ил", "", "", "invalid fragment"
    for q in ["эмас а му ло куа", "эмас а му ло куа и куа о", "эмас а кэ ло куа о эн и",
              "эмас а пи ло ин тив ин там", "эмас а пи ло ин", "эмас а му ло бу куа и",
              "эмас а пи ло ин тив бу", "эмас а кэ ло эн у бу куа о"]:
        yield q, "ил", "и пи ил", "", "", "bad frame"

    # These are grammatical statements, but not answers preserving the
    # original question. The last case changes just the new possessive.
    for candidate in ["а му ло мон сули куа а", "и кэ ло мон сули куа а",
                      "и му лу мон сули куа а", "и му ло мон сули эн а",
                      "и му ло мон сули куа и", "и му ло мон сули"]:
        yield "эмас а му ло куа и", "мон сули", candidate, "и му ло мон сули куа а", "", "changed frame"
    yield ("эмас а му ло куа и", "мон сули", "и му ло мон сула куа а", "и му ло мон сули куа а",
           "мон сула", "new owner")


JS = SCRIPT.split("const results =")[0] + r"""
const results=cases.map(([q,fragment,candidate])=>{
  const parse=(text,offer=false)=>{
    const scene=talk.read(q+'?\n'+text+'.',true,true,offer);
    if(!scene || scene.error || scene.turns.length!==2) throw Error(q+' / '+text);
    const [first,second]=scene.turns.map(t=>t.rows[0]);
    const attached=second.target?.[0]===1 && second.target?.[1]===1;
    return {first,second,attached};
  };
  const brief=parse(fragment), full=parse(candidate,true);
  const object=brief.first.reading==='ok' && brief.first.gap==='object';
  const restored=brief.second.expanded;
  if(restored && (!object || !brief.attached || brief.second.reading!=='ok' ||
                  brief.second.kind!=='reply' || !restored.endsWith('.'))) throw Error(q+' / '+fragment);
  return [restored?restored.slice(0,-1):'',full.attached,object,brief.second.reading,full.second.reading,full.second.short||''];
});
process.stdout.write(JSON.stringify(results));
"""


def run(cmd, cwd, payload):
    proc = subprocess.run(cmd, cwd=cwd, input=payload, encoding="utf-8", capture_output=True, timeout=110)
    if proc.returncode:
        raise AssertionError(proc.stdout[-1000:] + proc.stderr[-1000:])
    return proc.stdout


def evaluate(rows):
    triples = [r[:3] for r in rows]
    payload = "\n".join("|".join(row) for row in triples)
    output = run(["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/object_slot.lean"],
                 LEAN, payload)
    lean = [line.split("|") for line in output.splitlines()]
    js = json.loads(run(["node", "-e", JS], ROOT, json.dumps(dict(sources=sources(), cases=triples),
                                                             ensure_ascii=False)))
    return lean, js


class ObjectSlotTest(unittest.TestCase):
    def test_expansion_and_inverse(self):
        rows = list(cases())
        lean, browser = evaluate(rows)
        counts = Counter()
        for row, read, result in zip(rows, lean, browser, strict=True):
            q, answer, candidate, full, inverse, family = row
            expanded, linked, recognised, answer_state, full_state, short = result
            with self.subTest(question=q, answer=answer, candidate=candidate, family=family):
                # Compare each reader with the independent surface expectation.
                # A refusal by both on a valid input is a failure.
                self.assertEqual(read, [full, answer if full else "", inverse])
                self.assertEqual(expanded, full)
                self.assertEqual(linked, bool(inverse))
                self.assertEqual(short, inverse + "." if inverse else "")
                if family != "bad frame":
                    self.assertTrue(recognised)
                if family != "incompatible person":
                    self.assertEqual(full_state, "ok")
                if not full:
                    self.assertNotEqual(answer_state, "ok")
                counts[family] += 1
        self.assertEqual(counts, {"location": 1296, "transfer": 288, "three links": 96, "final": 45,
                                  "personal object": 165, "unresolved": 490, "incompatible person": 348,
                                  "invalid fragment": 30, "bad frame": 8, "changed frame": 6, "new owner": 1})
        self.assertEqual(len(rows), 2773)
        self.assertEqual(sum(bool(r[3]) for r in rows), 1897)
        self.assertEqual(sum(bool(r[4]) for r in rows), 1891)


if __name__ == "__main__":
    unittest.main()
