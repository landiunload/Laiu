"""Build-time regression checks and standalone fixtures for core_input.mjs."""
import json
import re
import sys
import unittest
from urllib.parse import unquote

import core_dialogues
import core_input
import dialogue_practice
import expr_graph
import grammar_reference
import standard


def examples():
    deck = dialogue_practice.build(dialogue_practice.base.build(), dialogue_practice.edits())
    standard.check_dialogues(deck)
    scenes, _, _ = core_dialogues.build()
    return {
        "dialogues": [turn for pair in deck for turn in (pair.a, pair.b)],
        "extra": [turn[0] for n in core_dialogues.NUMBERS for turn in scenes[n-1]],
        "quotes": [q.text.lower() for group in grammar_reference.collect(core=True).values() for q, _, _ in group],
        "cards": expr_graph.CARDS,
        "precise": list(standard.additions(precise=True)),
        "newWords": list(standard.additions()),
    }


def grammar_deck():
    import core_guide
    import study
    # Extract the examples again from the sources. Preserve punctuation and
    # reject changes in the set of cited counterexamples in the browser test.
    def cited(title):
        s = (standard.ROOT / (title + ".md")).read_text(encoding="utf-8-sig")
        quoted = re.findall(r"[`]+([аэиоупбтквсмнрл ,.? !]+)[`]+", s, re.I)
        return [t.lower() for t in quoted if " " in t.strip() and t == t.strip() and "  " not in t]

    book, data = study.build(core=True)
    decks = {s: cited(s) for s in ("Грамматика", "Вложенные предложения", "Числа",
                                    "Стандарт Laiu", "Учебник Laiu", "Аспекты глагола", "Залоги",
                                    "Модальность", "Наречия", "Сравнительная степень", "Подчинительные союзы",
                                    "Вопросительные слова", "Обладание и передача", "Чувства и короткая речь")}
    decks["lesson"] = re.findall(r"<code>([^<]+)</code>", book)
    decks["precise"] = [row[0] for row in core_guide.precision_examples()]
    decks["keys"] = [v[0] for v in data["keys"].values()]
    scenes, _, _ = core_dialogues.build()
    decks["dialogues"] = [turn[0] for scene in scenes[:100] for turn in scene]
    return {name: rows if name == 'dialogues' else list(dict.fromkeys(rows)) for name, rows in decks.items()}


def mock_files():
    files = core_input.files()
    files["Атлас/data.js"] = standard.atlas()
    files["Справочник.html"] = grammar_reference.render(kit=True, core=True).encode()
    for name in ("laiu.css", "laiu.js", "voice.js", "Звучание/course.js", "Звучание/words.js",
                 "Письмо/Имена.html", "Письмо/Имена.js", "Письмо/Имена.svg",
                 "Письмо/LaiuBloomNarrow-Regular.ttf", "Письмо/LaiuFlowNarrow-Regular.ttf",
                 "Письмо/LaiuMonoNarrow-Regular.ttf"):
        files[name] = None  # The headless test copies unmodified shared resources.
    return files


class CoreInputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = core_input.files()
        cls.page = cls.data["Письмо/Проверка.html"].decode()

    def test_only_required_assets(self):
        required = {"Письмо/Проверка.html"}
        for path in re.findall(r'<script defer src="(.+?)"', self.page):
            if path.startswith("../"):
                self.assertIn(path, ("../laiu.js", "../Атлас/data.js"))
            else:
                required.add("Письмо/" + path)
        self.assertEqual(self.data.keys(), required)
        self.assertEqual(self.data, core_input.files())
        self.assertIn('data-home="../index.html"', self.page)
        self.assertIn('value="FlowNarrow"', self.page)
        self.assertIn('id="speech"', self.page)
        self.assertNotRegex(self.page, r"(?i)type=.file|dialogueMode|experimentMode|loadState|terms|detach")

    def test_no_optional_readers_or_external_dictionaries(self):
        body = "\n".join(b.decode() for b in self.data.values())
        self.assertNotRegex(body, r"(?i)@study|@core|@end|input_trials|inputTrials|inputJoint|readTerms|"
                                  r"prepareMay|prepareNominalDegree|input_feelings|input_restrict|"
                                  r"эксперим|проба\b|пробный|архивн|вэну|сулсии|PUD|EXPR\b|\btrials?\b|"
                                  r"Многоточие в чтении|Проба чтения|Показать текущий граф")
        self.assertNotRegex(body, r"(?i)\b(?:import|fetch|eval|XMLHttpRequest|FileReader)\s*\(")
        self.assertIn("input_trials.js", (core_input.SOURCE / "Проверка.html").read_text(encoding="utf-8"))
        self.assertIn("readTerms", (core_input.SOURCE / "input_check.js").read_text(encoding="utf-8"))

    def test_projection_fails_on_incomplete_or_nested_sections(self):
        self.assertEqual(core_input.project("a\n// @study\nb\n// @end\n  // @core c\n"), "a\n  c\n")
        for raw in ("// @study", "// @end", "// @study\n// @study\n// @end",
                    "<!-- @study -->\n// @core bad\n<!-- @end -->", "// @core"):
            with self.subTest(source=raw), self.assertRaises(ValueError):
                core_input.project(raw)

    def test_all_teaching_examples(self):
        rows = examples()
        self.assertEqual(tuple(map(len, rows.values())), (200, 34, 134, 10, 10, 19))
        self.assertTrue(standard.FRAMES <= set(rows["dialogues"]))
        links = re.findall(r'Письмо/Проверка\.html#example=([^"]+)', grammar_reference.render(kit=True, core=True))
        self.assertEqual([unquote(fragment) for fragment in links], rows["quotes"])
        self.assertIn("о мил мон сул.", rows["quotes"])
        self.assertIn("и тал вэл а эм?", rows["dialogues"])
        self.assertEqual(len(set(rows["precise"] + rows["newWords"])), 29)


if __name__ == "__main__":
    if "--grammar" in sys.argv:
        print(json.dumps(grammar_deck()))
    elif "--manifest" in sys.argv:
        files = {} if "--existing" in sys.argv else mock_files()
        payload = {name: data.decode() if data is not None else None for name, data in files.items()}
        print(json.dumps({"files": payload, "cases": examples()}))
    else:
        unittest.main()
