"""Quantified clauses keep their scope and their own token spans in a content frame."""
import json
import subprocess
import unittest

import standard
from test_input_scope import binary


NODE = """
const {stock,texts} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
globalThis.window = {};
for (const name of ['short_seams','input_check','input_numbers','input_nominal',
                    'input_scope','input_composition'])
  require('./Письмо/' + name + '.js');
const check = window.inputCheck.prepare(stock);
const compose = window.inputComposition.prepare(stock);
const parse = text => compose(Object.freeze(check(text).map(Object.freeze)));
const rows = texts.map(text => {
  const row = parse(text);
  return row && [row.kind,row.parts,row.notes];
});
process.stdout.write(JSON.stringify(rows));
"""


def readings(texts):
    texts = list(texts)
    atlas = standard.atlas().decode().removeprefix("window.LAIU = ").strip().removesuffix(";")
    data = {"stock": json.loads(atlas)["words"], "texts": texts}
    run = subprocess.run(["node", "-e", NODE], cwd=standard.ROOT, timeout=30, check=True,
                         input=json.dumps(data, ensure_ascii=False), stdout=subprocess.PIPE, encoding="utf-8")
    return dict(zip(texts, json.loads(run.stdout), strict=True))


class NestedQuantities(unittest.TestCase):
    def test_scopes_and_boundaries(self):
        examples = {
            "и та тэ а пи ли ам ти эт.": "Охват группы — не все. Есть хотя бы одно исключение.",
            "и та тэ а ли пи иам ти эт.": "Охват группы — ни одного.",
            "и та тэ а ли пи ли ам ти эт.": "Охват группы — все без исключения.",
            "и ли та тэ а пи ас иам нэпу эт.": "Охват группы — хотя бы один. Возможно, все.",
            "и та тэ а пи ам туми эм эт эм?": "Охват группы — все без исключения.",
            "и та тэ а ра тэ у пи нэ ти.": "Охват группы — ни одного.",
            "и та тэ нэ ир но эт.": "Охват группы — ни одного.",
            "и та тэ а пи ли ли ам ти эт.": "Охват группы — все без исключения.",
        }
        rows = readings(examples)
        for text, summary in examples.items():
            row = rows[text]
            self.assertIsNotNone(row, text)
            self.assertEqual(row[0], "question" if text.endswith("?") else "statement", text)
            self.assertIn(summary, row[2], text)
        self.assertEqual(rows["и та тэ а пи ли ам ти эт."][1], [
            ["Действующее лицо", 0, 0], ["Сказуемое", 1, 1], ["Содержание", 2, 2],
            ["Действующее лицо", 3, 3], ["Сказуемое", 4, 4], ["Отрицание количества", 5, 5],
            ["Количество", 6, 6], ["Прямое дополнение", 7, 7], ["Рамка закончена", 8, 8]])
        self.assertEqual(rows["и та тэ а ли пи ли ам ти эт."][1][4:7], [
            ["Отрицание действия", 4, 4], ["Сказуемое", 5, 5], ["Отрицание количества", 6, 6]])
        self.assertEqual(rows["и та тэ а пи ам туми эм эт эм?"][1][-3:], [
            ["Внутренний вопрос", 7, 7], ["Рамка закончена", 8, 8], ["Внешний вопрос", 9, 9]])
        self.assertEqual(rows["и та тэ а пи ли ли ам ти эт."][1][5], ["Отрицание количества", 5, 6])

    def test_two_groups(self):
        cases = {"и та тэ " + text + " эт.": spec for text, spec in binary()}
        for text, row in readings(cases).items():
            self.assertIsNotNone(row, text)
            passive, _, _, left, middle, right, jointly = cases[text]
            roles = [role for role, _, _ in row[1][3:-1]]
            self.assertEqual(roles.count("Отрицание количества"), left + right, text)
            self.assertEqual(roles.count("Отрицание действия"), int(middle), text)
            self.assertEqual(roles.count("Количество"), 2, text)
            self.assertEqual("Вместе" in roles, jointly, text)
            self.assertEqual("Пассив" in roles, passive, text)
            patient, agent = ("Объект действия", "Исполнитель") if passive else (
                "Прямое дополнение", "Действующее лицо")
            words = text.split()
            self.assertEqual([words[i] for label, i, _ in row[1][3:-1] if label == patient], ["там"], text)
            self.assertEqual([words[i] for label, i, _ in row[1][3:-1] if label == agent], ["ир"], text)

    def test_shared_subjects(self):
        examples = {
            "и ми тэ пи ли ам ти эт.": (1, 3, 5),
            "и ми пи ас иам ти.": (1, 2, 4),
            "и та тэ а лип ли пи ам ти эт.": (2, 6, 7),
            "и та тэ а пи ам ти на пи нэ там эт.": (2, 8, 9),
            "и та тэ а пи ам ти на у пи нэ там эт.": (3, 9, 10),
        }
        for text, row in readings(examples).items():
            self.assertIsNotNone(row, text)
            actors, verb, quant = examples[text]
            roles = {i: label for label, i, _ in row[1]}
            self.assertEqual(list(roles.values()).count("Действующее лицо"), actors, text)
            self.assertEqual(roles[verb], "Зависимое действие" if "лип" in text or verb == 2 else "Сказуемое", text)
            self.assertEqual(roles[quant], "Количество", text)
            self.assertEqual(roles[quant+1], "Прямое дополнение", text)
            self.assertEqual(sorted(roles), list(range(len(text.split()))), text)

    def test_refusals(self):
        cases = ["и та тэ " + text + " эт." for text in (
            "а пи ли ам", "а пи ли ам ирам", "а пи ли ти", "а пи мэви ти", "а пи ам иам ти",
            "а пи ас ли ам а", "а пи ам ти ти", "пи ли ам ти", "ам ир пи ти наау наау",
            "иам ир ко там наау", "мэви ир ко там наау", "ам там сэ ко ам ир",
            "ам там сэ ко ас ам ир", "мэви там сэ ко рэн ам ир", "ам ир пи ам ти бу",
            "а пи ам ти эм эм", "а пи ли ам ти. у ки", "а пи ли ам ти эм? ла",
            "а лип у пи ам ти", "а лип пи ам ирам", "а пи ам ти на пи мэви там")]
        cases += ["и та тэ а пи ли ам эт ти.", "и та тэ а пи ли ам ти эм?",
                  "и та тэ а пи ли ам ти эт эт.", "и та тэ а пи ли ам ти эт эм."]
        for text, row in readings(cases).items():
            self.assertIsNone(row, text)


if __name__ == "__main__":
    unittest.main()
