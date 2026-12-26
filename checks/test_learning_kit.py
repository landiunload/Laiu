"""Проверки комплекта на реальных учебных материалах и повреждённых копиях."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import learning_kit as kit


class LearningKit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = kit.build()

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
                         {"Звучание/Проба.html", "Звучание/recording.js"} |
                         {"Звучание/" + name for name in kit.SOUNDS})
        self.assertEqual({name for name in self.files if name.endswith(".html")},
                         set(kit.PAGES) | {"index.html", "Письмо/Имена.html"})
        self.assertEqual(len(self.files), 46)
        for marker in (kit.LICENSE, kit.ORIGINAL, "Google", "CC BY-SA 3.0", "Вишно", "eSpeak NG"):
            self.assertIn(marker, self.files[kit.CREDIT].decode())

    def test_local_links_and_credits(self):
        for name in ("Атлас/data.js", "Письмо/LaiuHand.ttf", kit.CREDIT, "Письмо/Имена.html"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                kit.verify_links({k: v for k, v in self.files.items() if k != name})
        for name, old, new in (("Словарь.html", kit.LICENSE, ""),
                               ("index.html", "Тетрадь.html", "Словарь.html"),
                               ("Атлас/index.html", "app.js", "https://example.org/app.js")):
            with self.subTest(name=name), self.assertRaises(ValueError):
                kit.verify_links({**self.files, name: self.files[name].replace(old.encode(), new.encode())})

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
                           {"rows": [{"result": "ядро", "back": "здесь был текст ответа"}]},
                           {"entries": {"и": {"talk": [{"listener": "x"}]}}}):
            with patch.object(kit.trial_lexicon, "build", return_value=clean | patch_data):
                with self.assertRaises(ValueError):
                    kit.dictionary()

    def test_roundtrip_new_files_only(self):
        with TemporaryDirectory() as folder:
            archive = Path(folder) / "Проба Laiu.zip"
            copy = Path(folder) / "Без сети"
            created = kit.run(target=archive)
            self.assertEqual(created, kit.run(source=archive, unpack=copy))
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
