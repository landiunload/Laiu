"""Cross-check scope, reordering and restored participants in one batch per engine."""
from itertools import product
import json
import re
import subprocess
import unittest

from grammar_reference import CHAPTERS
from sense_frequency import ROOT, inventory


BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu"
WORDS = inventory()
PERSONS = [w for w, d in WORDS.items() if d["group"] in {"Местоимения", "Ясные формы"}]
TOPICS = {"chance", "source", "if", "reason"}
EXAMPLES = {text for _, topics in CHAPTERS for t in topics if t.key in TOPICS
            for text, _ in t.examples}
ROLES = {
    "Источник сведений": "source", "Возможность": "possible", "Невозможность": "impossible",
    "Событие": "event", "Отрицание события": "negative", "Открытое условие": "open",
    "Если бы": "counterfactual", "Следствие": "then", "Основное сообщение": "main",
    "Причина": "cause", "Цель": "goal", "Когда": "when",
}
BAD = (
    "", ".", "и ки", "у ли ки лу.", "эли", "ли эли", "эли у", "эли ки лу", "мэн у, ки",
    "мэн о у ки лу", "эли мэн о, у ки лу", "ли мэн о, эли у ки лу", "мэн о, мэн и, у ки",
    "эли ли у ки", "у эли ки", "ли у эли ки", "эли у ки лу?", "эли у ки лу эм",
    "мэн о, у пи ну.", "мэн ар, у ки.", "эли а ки там", "эли а ки ин ил", "эли и ки. у ки.",
    "«эли и ки»", "эли и ки!", "эли и ки ка ка", "эли у ли ли ки", "ли ли эли а ки",
    "ним та ло, о ки", "ним у та ло у ки", "им у та, и ки, о ки", "им у та, эли ли ки",
    "им у та, эли роки", "им у та, эли", "им у та, ли эли ки", "им у та, эли у ки эм?",
    "луа ар ри боу, ки", "луа ну ри лу, а ки", "луа ар ри боу а ки", "луа а ки,",
    "и ки риа пи ну", "и ки риа, у пи ну", "и ки,, риа о пи ну", "и ки, ран пи ну",
    "и ки, каи пи ну", "и ки каи", "и ки каи а", "и ки каи пи ну риа о ки", "каи и пи ну",
    "и ки каи и сум", "и ки каи эли о ки", "и ки эна о ки", "и ки каи ки ну",
)
EXTRA = (
    "Мэн   омэ,ли эли авэ ли нэо ру ло ка эн ти.",
    "мэн и, эли у ли ки лу.", "мэн и, ли эли у ки лу.", "эли у ли ки лу.",
    "им а ли та ло, эли о роки лу", "ним а ли та ло, ли эли о роки лу",
    "о ки риа у пи ну", "у пи ну риа о ки", "о ки, риа у пи ну",
    "о ки каи у пи ну", "о ки каи пи ну", "им о ки ло, ли роки лу",
    "луа и ки ло, о роки лу", "луа и ки ло, роки лу",
)


def generated():
    for source, actor, stance in product(PERSONS, PERSONS, ("", "эли ", "ли эли ")):
        yield f"мэн {source}, {stance}{actor} ли роки лу."
    for actor, v, t, place in product(PERSONS, ("ки", "ру", "роки"), ("", " ло", " лэ", " лу"),
                                      ("", " куа там", " ин тив", " эн ти")):
        yield f"ли эли {actor} тиа {v}{t} ка{place}"
    for who, link, tail in product(PERSONS, ("им", "ним", "луа"),
                                   ("ли но лу", "о ли нум ил", "имэ ки", "а пи ка ну")):
        yield f"{link} {who} та ло, {tail}"
    for who, link, stance in product(PERSONS, ("им", "ним"), ("эли", "ли эли")):
        yield f"{link} э ли но ло, {stance} {who} ли ру лу."
    for who, body, t, loc in product(PERSONS, ("ну", "ар"), ("", " ло", " лэ", " лу"), ("боу", "ниу")):
        yield f"луа {body} ри{t} {loc}, {who} ки ин тив."
    for who, link in product(PERSONS, (" риа", ", риа", " каи")):
        yield f"{who} ли нум ло ил{link} авэ ли сум лу ил."


def trials():
    rows = EXAMPLES | set(BAD) | set(EXTRA) | set(generated())
    for w in WORDS:
        rows.update((f"о ки каи пи {w}", f"эли {w} ли ру"))
    for text in EXAMPLES:
        # Move any single word or punctuation mark to every other slot.
        # Some changes still yield a sentence. Compare its new reading too.
        tokens = re.findall(r"\w+|\S", text)
        for i, j in product(range(len(tokens)), repeat=2):
            changed = tokens.copy()
            changed.insert(i, changed.pop(j))
            rows.add(" ".join(changed))
    return sorted(rows)


def project(row):
    """Expand only a shared participant explicitly identified in the displayed notes."""
    if not row:
        return ""
    parts, notes = row
    fields = []
    for label, chunk in parts:
        role = ROLES[label]
        ws = chunk.copy()
        if role in ("goal", "then") or (role == "main" and fields):
            i = int(role == "goal")
            if ws[i] not in PERSONS:
                who = parts[0][1][0 if i else 1]
                if not any(f"тот же участник «{who}»" in note or
                           f"тому же участнику «{who}»" in note for note in notes):
                    raise AssertionError(row)
                ws.insert(i, who)
        fields.append(role + ":" + " ".join(WORDS[w].get("alias", w) for w in ws))
    return "|".join(fields)


class InputLinks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        texts = trials()
        out = subprocess.run(["node", "checks/input_links.mjs"], cwd=ROOT, timeout=30,
                             input=json.dumps(texts), encoding="utf-8", capture_output=True)
        if out.returncode:
            raise AssertionError(out.stderr)
        cls.rows = dict(zip(texts, json.loads(out.stdout), strict=True))

    def test_examples_and_scope(self):
        self.assertEqual(len(EXAMPLES), 10)
        for text in EXAMPLES | set(EXTRA) | set(generated()):
            self.assertIsNotNone(self.rows[text], text)
        for text in BAD:
            self.assertIsNone(self.rows[text], text)
        self.assertEqual(project(self.rows["эли у ли ки лу"]), "possible:эли|negative:у ли ки лу")
        self.assertEqual(project(self.rows["ли эли у ки лу"]), "impossible:ли эли|event:у ки лу")
        self.assertEqual(project(self.rows["мэн и, ли эли у ки лу."]),
                         "source:мэн и|impossible:ли эли|event:у ки лу")
        self.assertEqual(project(self.rows["им а ли та ло, эли о роки лу"]),
                         "open:им а ли та ло|possible:эли|then:о роки лу")
        self.assertEqual(project(self.rows["ним а ли та ло, ли эли о роки лу"]),
                         "counterfactual:ним а ли та ло|impossible:ли эли|then:о роки лу")
        self.assertIn("не сказано", " ".join(self.rows["эли у ли ки лу"][1]))

    def test_relation_and_subject(self):
        self.assertEqual(project(self.rows["о ки риа у пи ну"]), "main:о ки|cause:риа у пи ну")
        self.assertEqual(project(self.rows["у пи ну риа о ки"]), "main:у пи ну|cause:риа о ки")
        self.assertEqual(project(self.rows["о ки каи у пи ну"]), "main:о ки|goal:каи у пи ну")
        self.assertEqual(project(self.rows["о ки каи пи ну"]), "main:о ки|goal:каи о пи ну")
        self.assertEqual(project(self.rows["луа и ки ло, роки лу"]), "when:луа и ки ло|main:и роки лу")
        self.assertIn("Достигнута ли цель, неизвестно", " ".join(self.rows["о ки каи пи ну"][1]))

    @unittest.skipUnless(all((BUILT / f"{m}.olean").is_file() for m in ("ModalChoice", "IfClause", "ClauseLink")),
                         "Build Lean first (lake build)")
    def test_independent_lean_roles(self):
        data = "".join(" ".join(re.findall(r"\w+|\S", t.lower())) + "\n" for t in self.rows)
        out = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                              "../checks/input_links.lean"], cwd=ROOT / "Lean", input=data,
                             encoding="utf-8", capture_output=True, timeout=120)
        self.assertEqual(out.returncode, 0, out.stderr + out.stdout[:1000])
        for (text, row), lean in zip(self.rows.items(), out.stdout.splitlines(), strict=True):
            self.assertEqual(project(row), lean, text)


if __name__ == "__main__":
    unittest.main()
