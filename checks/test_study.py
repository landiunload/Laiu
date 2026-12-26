"""Exercise the actual generated home-study book and its source contracts."""
import json
from html.parser import HTMLParser
from pathlib import Path
import tempfile
import unittest

import study


class Sections(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = []
        self.labels = []
        self.forms = []
        self.inputs = []
        self.tables = 0

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.append(values["id"])
        if tag == "form":
            self.forms.append(values["id"][1:])
        if tag == "label" and "for" in values:
            self.labels.append(values["for"])
        if tag == "input":
            self.inputs.append(values["id"])
        if tag == "table":
            self.tables += 1
        for key in ("href", "src"):
            if key in values and not values[key].startswith("data:"):
                raise AssertionError(values[key])


class Workbook(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.content, cls.data = study.build()
        cls.page = study.render(cls.content, cls.data)
        cls.book = study.course.read_course(study.course.BOOK.read_text(encoding="utf-8-sig"))

    def test_book(self):
        html = Sections()
        html.feed(self.page)
        self.assertEqual(len(html.ids), len(set(html.ids)))
        self.assertEqual(html.forms, [q.label for q in self.book.exercises])
        self.assertTrue(set(html.labels) <= set(html.inputs))
        self.assertTrue(all("a" + k in html.labels for k in html.forms))
        self.assertEqual((self.page.count("<article "), html.tables, len(html.forms)), (9, 7, 32))
        for q in self.book.exercises:
            key, comment = self.data["keys"][q.label]
            self.assertEqual(key, q.answer)
            self.assertTrue(comment)
        self.assertIn("Пятнадцать букв Laiu в печати и рукописи", self.page)
        self.assertIn(study.resource("Азбука.svg"), self.page)
        for family in study.lettering.FACES:
            self.assertIn(study.resource(study.lettering.filename(family)), self.page)
        for name in ("Laiu.ttf", "LaiuHand.ttf", "Рукописный.svg"):
            self.assertNotIn(study.resource(name), self.page)
        self.assertNotIn("__FONT__", self.page)
        self.assertNotIn("**", self.content)

    def test_roles(self):
        scenes = self.data["scenes"]
        self.assertEqual(len(scenes), 100)
        self.assertEqual(sum(turn[2] for scene in scenes for turn in scene), 21)
        self.assertEqual(sum(any(t[2] for t in s) for s in scenes), 17)
        self.assertIn("куа", scenes[23][0][0])
        self.assertEqual(scenes[59][1][0], "и нэм ло. лэлэ и ли нэм.")
        self.assertFalse(scenes[12][1][3])
        self.assertIn("Воду взял А", scenes[74][1][3])
        self.assertEqual(set(self.data["words"]), study.course.inventory().keys() | study.practice.TRIALS.keys()
                         | {"нонки", "рунки", "ирман", "мав", "сул"})
        for w in study.course.SHORT:
            self.assertEqual(self.data["words"][w][1], "Краткая запись")
        for w in study.practice.TRIALS:
            self.assertEqual(self.data["words"][w][1], "Проба")

    def test_escaped_source_and_rebuild(self):
        odd = "</script><img>"
        self.assertNotIn(odd, study.rich(odd))
        page = study.render(self.content, {"test": odd})
        self.assertNotIn(odd, page)
        self.assertEqual(json.loads(page.split('id="data">')[1].split("</script>")[0]), {"test": odd})
        self.assertEqual(self.page, study.render(*study.build()))
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "тетрадь.html"
            study.save_html(self.page, out)
            self.assertEqual(out.read_text(encoding="utf-8"), self.page)
            with self.assertRaises(FileExistsError):
                study.save_html(self.page, out)
        with self.assertRaises(ValueError):
            study.save_html(self.page, study.TEMPLATE)


if __name__ == "__main__":
    unittest.main()
