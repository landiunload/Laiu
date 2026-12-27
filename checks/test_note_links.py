"""Regressions for Obsidian notes inside public folders and GitHub on Linux."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_docs as docs


class LinkTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        source = root / "Корпус" / "Выбор.md"
        source.parent.mkdir()
        (root / "Учебник Laiu.md").write_text("# Урок\n", encoding="utf-8")
        (source.parent / "Диалоги 1.0.md").write_text("## Кто идёт\n", encoding="utf-8")
        override = patch.object(docs, "ROOT", root)
        override.start()
        self.addCleanup(override.stop)
        self.source = source

    def test_scoped(self):
        self.source.write_text(
            "[[Диалоги 1.0]] [[Корпус/Диалоги 1.0#Кто идёт\\|Сцена]] "
            "[Первая](../Учебник%20Laiu.md#урок) [[Учебник Laiu|Курс]]",
            encoding="utf-8")
        self.assertEqual(docs.check_notes(), (4, []))

    def test_failures(self):
        self.source.write_text(
            "[[Диалоги 1.0#Второй]] [[учебник Laiu]] [Ошибка](../Учебник%20LAIU.md) "
            "[[Потерянная страница]]", encoding="utf-8")
        count, errors = docs.check_notes()
        self.assertEqual((count,len(errors)), (4,4))
        self.assertTrue(all("Корпус/Выбор.md" in e for e in errors))

    def test_table_width_and_links(self):
        table = (
            "| Сцена | Проверка | Итог |\n"
            "| :--- | :---: | ---: |\n"
            "| 1 | [[Диалоги 1.0#Кто идёт\\|Роли]] | Виден конец |\n"
            "| 2 | [Курс](../Учебник%20Laiu.md) | Виден конец |\n")
        self.source.write_text(table, encoding="utf-8")
        self.assertEqual(docs.check_notes(), (2, []))
        for bad in (table.replace("\\|Роли", "|Роли"), table.replace("| 1 |", "| 1 | ещё |"),
                    table.replace("| 1 |", "| 1 ")):
            self.source.write_text(bad, encoding="utf-8")
            count, errors = docs.check_notes()
            self.assertEqual(count, 2)
            self.assertEqual(len(errors), 1)
            self.assertIn("Корпус/Выбор.md:3", errors[0])

    def test_unclosed_wiki_alias_does_not_hide_status(self):
        text = "| Rule | Result |\n| --- | --- |\n| Degree | [[Scope\\| Accepted |\n"
        self.source.write_text(text, encoding="utf-8")
        _, errors = docs.check_notes()
        self.assertTrue(any("Выбор.md:3" in e for e in errors))

    def test_do_not_scan_builds(self):
        folder = docs.ROOT / "Lean" / ".lake"
        folder.mkdir(parents=True)
        (folder / "test.md").write_text("[[Недоступен]]", encoding="utf-8")
        self.assertEqual(docs.check_notes(), (0, []))


if __name__ == "__main__":
    unittest.main()
