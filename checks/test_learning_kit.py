"""Проверки комплекта на реальных учебных материалах и повреждённых копиях."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from urllib.parse import unquote

import learning_kit as kit
from reading_pairs import pairs


class LearningKit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = kit.build()

    def test_edition_tracks_the_whole_kit(self):
        manifest = json.loads(self.files[kit.MANIFEST])
        code = manifest.get("edition", "")
        self.assertRegex(code, r"^[0-9a-f]{12}$")
        label = f'<samp id="edition">{code}</samp>'.encode()
        start = self.files["index.html"]
        self.assertEqual(start.count(label), 1)
        # Reconstruct the ID independently. The final index hash stored in
        # the manifest covers the visible code, the provisional one cannot.
        original = start.replace(label, b'<samp id="edition"></samp>')
        provisional = manifest["sha256"] | {"index.html": sha256(original).hexdigest()}
        serial = json.dumps(provisional, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        self.assertEqual(code, sha256(serial.encode()).hexdigest()[:12])
        self.assertEqual(kit.edition(dict(reversed(list(provisional.items())))), code)
        for name in ("index.html", "Письмо/input_page.js", "Атлас/data.js", "Тетрадь.html"):
            altered = provisional | {name: sha256(b"old").hexdigest()}
            self.assertNotEqual(kit.edition(altered), code)

    def test_inventory(self):
        manifest = json.loads(self.files[kit.MANIFEST])
        self.assertEqual(manifest["start"], "index.html")
        self.assertEqual(manifest["credits"], kit.CREDIT)
        self.assertEqual(manifest["sha256"],
                         {name: sha256(value).hexdigest() for name, value in self.files.items()
                          if name != kit.MANIFEST})
        self.assertEqual({name for name in self.files if name.startswith("Корпус/")},
                         {kit.CREDIT, "Корпус/pud-terms.tsv"})
        self.assertEqual({name for name in self.files if name.startswith("Звучание/")},
                         {"Звучание/words.js", "Звучание/course.js", "Звучание/trials.js",
                          "Звучание/en.js", "Звучание/Проба.html", "Звучание/recording.js", "Звучание/Выразительность.html",
                          "Звучание/Ведущему.html", "Звучание/expr-listening.js", "Звучание/expr-cards.js",
                          "Звучание/expr-edges.js", "Звучание/expr-cuts.js", "Звучание/expr-length.js",
                          "Звучание/expr-speech.js", "Звучание/expr-roles.js", "Звучание/expr-continuation.js",
                          "Звучание/expr-first.js"} |
                         {"Звучание/" + name for name in kit.SOUNDS})
        self.assertEqual({name for name in self.files if name.endswith(".html")},
                         set(kit.PAGES) | {"index.html", "Письмо/Имена.html", "Звучание/Ведущему.html"})
        self.assertEqual(len(self.files), 82)
        self.assertIn("Письмо/Имена.svg", self.files)
        self.assertIn("Studio 1.331", self.files["index.html"].decode())
        self.assertEqual(self.files["Пересказ.html"], kit.pud_handout.render(kit.pud_handout.current(), kit=True).encode())
        for font in kit.lettering.FACES:
            path = "Письмо/" + kit.lettering.filename(font)
            self.assertEqual(self.files[path], kit.lettering.content(font))
            with self.assertRaises(ValueError):
                kit.verify_links({k: v for k, v in self.files.items() if k != path})
        self.assertEqual(self.files["Справочник.html"], kit.grammar_reference.render(kit=True).encode())
        for marker in (kit.LICENSE, kit.ORIGINAL, "Google", "CC BY-SA 3.0", "Вишно", "Kokoro", "eSpeak NG"):
            self.assertIn(marker, self.files[kit.CREDIT].decode())

    def test_short_trial_keeps_only_the_prompt(self):
        page = self.files["Реплики.html"].decode()
        data = json.loads(page.split('<script id="data" type="application/json">', 1)[1].split('</script>', 1)[0])
        self.assertEqual(set(data), {"words", "items"})
        use = kit.trial_usage
        entries = kit.trial_lexicon.build()["entries"]
        stock = use.pud.inventory()
        cards = [c for _, _, c, *_ in use.read_usage(entries, stock) if c]
        self.assertEqual(data["items"], [[c.digest[:16], c.form] for c in sorted(cards, key=lambda c: c.digest)])
        self.assertEqual(data["words"], use.hints(cards, entries, stock))
        self.assertIn("устало", data["words"]["вэну"])
        self.assertNotIn("возраст", data["words"]["вэну"])
        for _, _, _, reading, _, _ in use.pud.read(use.BACK, use.pud.BACK_HEADER):
            self.assertNotIn(reading, page)
        self.assertNotIn("Потеря смысла", page)

    def test_every_example_has_its_own_offline_address(self):
        page = kit.References()
        page.feed(self.files["Справочник.html"].decode())
        page.close()
        path = "Письмо/Проверка.html#example="
        actual = [unquote(url.removeprefix(path)) for tag, url in page.links
                  if tag == "a" and url.startswith(path)]
        expected = [quote.text.lower() for examples in kit.grammar_reference.collect().values()
                    for quote, _, _ in examples]
        self.assertEqual(len(actual), 138)
        self.assertEqual(actual, expected)
        self.assertNotIn(path, kit.grammar_reference.render())

    def test_reading_pairs_match_the_strategy(self):
        js = self.files["Письмо/reading_trial.js"].decode()
        dataset = js.split("const pairs = ", 1)[1].split(";", 1)[0]
        self.assertEqual([tuple(p) for p in json.loads(dataset)], pairs())
        self.assertIn("Письмо/Чтение.html", kit.PAGES)

    def test_local_links_and_credits(self):
        for name in ("Атлас/data.js", "Письмо/LaiuHand.ttf", kit.CREDIT, "Письмо/Имена.html", "Справочник.html",
                     "Письмо/expr-gallery.js", "Звучание/expr-length.js", "Звучание/expr-roles.js",
                     "Звучание/expr-continuation.js", "Звучание/expr-first.js",
                     "Звучание/Ведущему.html", "Письмо/Имена.svg",
                     "Письмо/Чтение.html", "Письмо/reading_trial.js",
                     "Письмо/short_seams.js", "Письмо/input_short.js", "Письмо/input_roles.js",
                     "Письмо/input_numbers.js", "Письмо/input_links.js", "Письмо/input_relations.js",
                     "Письмо/input_restrict.js", "Письмо/input_feelings.js"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                kit.verify_links({k: v for k, v in self.files.items() if k != name})
        for name, old, new in (("Словарь.html", kit.LICENSE, ""),
                               ("Пересказ.html", kit.LICENSE, ""),
                               ("Пересказ.html", kit.ORIGINAL, ""),
                               ("Реплики.html", kit.LICENSE, ""),
                               ("Реплики.html", kit.ORIGINAL, ""),
                               ("index.html", "Тетрадь.html", "Словарь.html"),
                               ("index.html", "Тетрадь.html#dialogues", "неизвестный.html"),
                               ("Атлас/index.html", "app.js", "https://example.org/app.js")):
            with self.subTest(name=name), self.assertRaises(ValueError):
                kit.verify_links({**self.files, name: self.files[name].replace(old.encode(), new.encode())})

    def test_expr_instructions_and_material(self):
        for name in ("Письмо/Мысль.html", "Звучание/Выразительность.html"):
            self.assertIn(name, kit.PAGES)
            self.assertIn("Laiu · EXPR · Эксперимент", self.files[name].decode())
        page = self.files["Звучание/Выразительность.html"].decode()
        self.assertIn('href="Ведущему.html"', page)
        self.assertNotIn(".md", page)
        guide = self.files["Звучание/Ведущему.html"].decode()
        self.assertEqual(guide.count("<li>"), 6)
        for phrase in ("с согласия диктора", "25 секунд", "Не используйте ударение",
                       "первого пересказа", "choiceMatches", "interruptions", "completed=false",
                       "Детали разговора", "25 фраз", "Не договаривайте её", "Путь и речь", "12 фраз",
                       "Начало разговора", "15 фраз"):
            self.assertIn(phrase, guide)
        self.assertEqual(guide.count("<script"), 1)
        self.assertIn(kit.interface.read("laiu.js") + "</script>", guide)
        self.assertNotIn("<script", kit.expr_guide().decode())
        for other in ("[[", ".md", "https:", "Границы смысла</h2>"):
            self.assertNotIn(other, guide)
        with patch.object(kit.check_docs, "read_trial_script", return_value=[{"attempt": "x"}]):
            with self.assertRaises(ValueError):
                kit.expression(dict(self.files))

    def test_only_synthetic_or_prompts(self):
        for name in kit.SOUNDS:
            data = json.loads(self.files["Звучание/" + name].decode().split(" = ", 1)[1].strip()[:-1])
            self.assertEqual(data.get("source"), "synthetic" if name[:-3] in kit.SYNTHETIC else None)
            self.assertTrue({"answers", "ratings", "session", "participant"}.isdisjoint(data))
        fake = {"source": "synthetic", "audio": {"a": "x"}}
        for change in ({"source": "human"}, {"answers": []}, {"session": ""}):
            with patch.object(kit.check_docs, "load_listening_material", return_value=(fake | change, {})):
                with self.assertRaises(ValueError):
                    kit.listening({})

    def test_reject_extra_dictionary_fields(self):
        clean = dict(entries={}, rows=[], labels={}, grammar={}, flags={}, sources={})
        for patch_data in ({"session": "x"}, {"rows": [{"answer": "x"}]},
                           {"rows": [{"result": "ядро", "ref": "Корпус/pud-laiu.tsv:2",
                                      "back": "здесь был текст ответа"}]},
                           {"rows": [{"result": "ядро", "ref": "Корпус/pud-binding.tsv:3",
                                      "back": "Корпус/pud-back-focus.tsv:7"}]},
                           {"rows": [{"result": "риск", "ref": "Корпус/pud-repeat.tsv:2",
                                      "back": "Корпус/pud-back-binding.tsv:2"}]},
                           {"rows": [{"result": "риск", "ref": "Корпус/pud-other.tsv:2",
                                      "back": "Корпус/pud-back.tsv:2"}]},
                           {"entries": {"и": {"usage": {"source": "PUD", "ref": "Корпус/trial-usage.tsv:7",
                                                        "note": "Сверить", "reading": "x"}}}},
                           {"entries": {"и": {"usage": {"source": "PUD", "ref": "Корпус/trial-usage.tsv:7",
                                                        "note": "Сверить", "result": "ядро"}}}},
                           {"entries": {"и": {"talk": [{"listener": "x"}]}}}):
            with patch.object(kit.trial_lexicon, "build", return_value=clean | patch_data):
                with self.assertRaises(ValueError):
                    kit.dictionary()

    def test_folder_catches_stale_pages_despite_current_cover(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            for name, value in self.files.items():
                target = root / name
                target.parent.mkdir(exist_ok=True, parents=True)
                target.write_bytes(value)
            answers = root / "Мои ответы.tsv"
            answers.write_bytes(b"private")
            kit.verify_folder(root, self.files)
            old_page = root / "Письмо/input_page.js"
            old_page.write_bytes(b"previous")
            absent = root / "Атлас/data.js"
            absent.unlink()
            with self.assertRaises(ValueError) as problem:
                kit.verify_folder(root, self.files)
            self.assertIn("Письмо/input_page.js", str(problem.exception))
            self.assertIn("Атлас/data.js", str(problem.exception))
            self.assertNotIn(answers.name, str(problem.exception))
            self.assertEqual(answers.read_bytes(), b"private")
            self.assertEqual(old_page.read_bytes(), b"previous")
            self.assertFalse(absent.exists())

    def test_folder_without_packaging(self):
        with TemporaryDirectory() as work, patch.object(kit, "pack", side_effect=AssertionError):
            root = Path(work) / "Laiu"
            kit.write_folder(root, self.files)
            self.assertEqual(list(Path(work).iterdir()), [root])
            self.assertEqual({p.relative_to(root).as_posix(): p.read_bytes()
                              for p in root.rglob("*") if p.is_file()}, self.files)
            for other in (root, kit.ROOT / "проба"):
                with self.assertRaises(ValueError):
                    kit.write_folder(other, self.files)
            for name in ("../outside", "/absolute", "sub/../file", "C:/file", "path\\file"):
                with self.subTest(name=name), self.assertRaises(ValueError):
                    kit.write_folder(Path(work) / "bad", {name: b""})
                self.assertFalse((Path(work) / "bad").exists())

    def test_bilingual_screens_and_glosses(self):
        screens = {name: data.decode() for name, data in self.files.items() if name.endswith(".html")}
        self.assertEqual(len(screens), 14)
        for name, page in screens.items():
            with self.subTest(name=name):
                if name == "Атлас/index.html":
                    self.assertIn('id="kitHome"', page)
                    self.assertIn('id="handwriting"', page)
                    self.assertNotIn('value="Compact"', page)
                elif name != "index.html":
                    self.assertIn('data-home="', page)
                if 'src="../laiu.js"' in page:
                    self.assertIn('href="../laiu.css"', page)
                    self.assertIn('src="en.js"', page)
                elif name != "Атлас/index.html":
                    self.assertIn(kit.interface.read("laiu.js"), page)
                    self.assertIn(kit.interface.read("laiu.css"), page)
        terms = kit.interface.lexicon()
        data = kit.trial_lexicon.build()
        for entry in data["entries"].values():
            for sense in entry["senses"]:
                self.assertTrue(terms.get(sense["gloss"]), sense["gloss"])
            example = entry.get("usage", {})
            for key in ("meaning", "note"):
                if key in example:
                    self.assertTrue(terms.get(example[key]), example[key])
        for label in data["labels"].values():
            self.assertTrue(terms.get(label), label)
        for name in ("Пересказ.html", "Реплики.html"):
            self.assertNotIn("Замысел ·", screens[name])
            self.assertNotIn("Intended meaning", screens[name])

    def test_roundtrip_new_files_only(self):
        with TemporaryDirectory() as folder:
            archive = Path(folder) / "Проба Laiu.zip"
            copy = Path(folder) / "Без сети"
            # Exercise the legacy byte format without leaving a second copy on disk.
            store = {}
            actual_open = Path.open

            class Capture(BytesIO):
                def close(self):
                    if not self.closed:
                        store["data"] = self.getvalue()
                    super().close()

            def open_stream(path, mode="r", *args, **kwargs):
                if path != archive:
                    return actual_open(path, mode, *args, **kwargs)
                if mode == "rb":
                    return BytesIO(store["data"])
                self.assertEqual(mode, "xb")
                return Capture()

            with patch.object(Path, "open", open_stream):
                created = kit.run(target=archive)
                self.assertEqual(created, kit.run(source=archive, unpack=copy))
            self.assertFalse(archive.exists())
            archive.mkdir()  # An existing path must still be rejected.
            self.assertEqual({p.relative_to(copy).as_posix(): p.read_bytes()
                              for p in copy.rglob("*") if p.is_file()}, self.files)
            for args in ({"target": archive}, {"source": archive, "unpack": copy},
                         {"target": kit.ROOT / "проба.zip"}, {"target": Path(folder) / "test.txt"},
                         {"source": archive, "unpack": kit.ROOT / "проба"}):
                with self.subTest(args=args), self.assertRaises(ValueError):
                    kit.run(**args)

    def test_reject_unlisted_changed_and_stale(self):
        tiny = {"index.html": b"OK", "manifest.json": b"{}"}
        archive = kit.pack(tiny)
        self.assertEqual(archive, kit.pack(dict(reversed(list(tiny.items())))))
        for broken in (kit.pack({"index.html": b"OK"}), kit.pack(tiny | {"../answer.tsv": b"no"}),
                       kit.pack(tiny | {"index.html": b"NO"}), kit.pack(tiny | {"manifest.json": b"[]"}),
                       archive + b"hidden", b"hidden" + archive):
            with self.assertRaises((ValueError, kit.BadZipFile)):
                kit.verify(broken, tiny)
