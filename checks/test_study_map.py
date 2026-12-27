"""Карта действующих материалов в Obsidian. От README можно пройти к занятию."""
import json
import unittest

from check_docs import ROOT


class StudyMap(unittest.TestCase):
    def test_from_start(self):
        canvas = json.loads((ROOT / "canvas.canvas").read_text(encoding="utf-8"))
        files = {node["file"]: node for node in canvas["nodes"] if node["type"] == "file"}
        visible = {files["README.md"]["id"]}
        todo = list(visible)
        while todo:
            current = todo.pop()
            for edge in canvas["edges"]:
                dest = edge["toNode"]
                if edge["fromNode"] == current and dest not in visible:
                    visible.add(dest)
                    todo.append(dest)
        topics = {"Стандарт Laiu.md", "Комплект.md", "Тетрадь.md", "Учебник Laiu.md", "Справочник Laiu.md",
                  "Письмо/Проверка ввода.md", "Карта смыслов.md", "Корпус/Практика разговоров.md"}
        self.assertFalse(topics - files.keys(), topics - files.keys())
        for topic in topics:
            item = files[topic]
            self.assertIn(item["id"], visible, topic)
            for other in files.values():
                if item is other:
                    continue
                self.assertTrue(any(a[axis] + a[size] <= b[axis]
                                    for a, b in ((item, other), (other, item))
                                    for axis, size in (("x", "width"), ("y", "height"))),
                                (topic, other["file"]))
