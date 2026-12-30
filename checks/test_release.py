from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import expression
import expression_trial
import pronunciation
import release
import standard
import study


class Publication(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = release.build()

    def test_exact_site(self):
        root = standard.ROOT / 'docs'
        release.kit.verify_folder(root, self.files)
        self.assertEqual(self.files.keys(), {p.relative_to(root).as_posix()
                         for p in root.rglob('*') if p.is_file()})
        self.assertEqual(len(self.files), 63)
        self.assertIn('Лия.html', self.files)
        self.assertIn("Книга.html", self.files)
        self.assertNotIn("book.local.js", self.files)
        self.assertIn(b"Kokoro", self.files["index.html"])
        self.assertNotIn(b"eSpeak", self.files["index.html"])
        self.assertEqual(json.loads(self.files['manifest.json'])['version'], '1.0.0')
        self.assertEqual({name for name in self.files if name.endswith('.html')},
                         {x.split('#')[0] for x in release.REQUIRED} | {'index.html'})
        self.assertEqual(sum(name.endswith('.ttf') for name in self.files), 3)
        for name, payload in self.files.items():
            if name.endswith('.html'):
                text = payload.decode()
                if name == 'Пересказ.html':
                    # The corpus itself mentions a laboratory and a scientific experiment.
                    for meaning in ("лаборатория, место экспериментов (турус + ив)", "эксперимент (турус + ри)",
                                    "experimental results (турус + ум + ам)"):
                        text = text.replace(meaning, '')
                self.assertNotRegex(text, r'(?i)эксперимент|experimental|awaiting review|__FOOTER__|в этой пробе')
        self.assertNotIn(b'checks/expression.py', self.files['Письмо/Мысль.html'])

    def test_original_dialogues_and_map_words(self):
        _, old = study.build()
        _, data = study.build(core=True)
        self.assertEqual(len(data['scenes']), 117)
        self.assertEqual(len(data['questions']), 117)
        for original, scene in zip(old['scenes'], data['scenes'][:100], strict=True):
            for source, turn in zip(original, scene, strict=True):
                self.assertEqual(source[:2], turn[:2])
                self.assertEqual(turn[2:], [False, ''])
        forms = set(data['words']) - study.course.SHORT.keys()
        self.assertEqual(len(forms), 2168)
        self.assertFalse(forms.intersection(expression.NAMES))
        for pair in expression_trial.CARDS:
            for phrase in pair:
                self.assertLessEqual(set(phrase.split()), forms)
        raw = self.files['Атлас/data.js'].decode().split(' = ', 1)[1]
        atlas = json.loads(raw.strip().removesuffix(';'))
        self.assertEqual(forms, atlas['words'].keys())
        self.assertTrue(all(atlas['en'][w] and atlas['words'][w]['d'] for w in forms))
        for form in forms:
            self.assertEqual(data['words'][form][0], atlas['words'][form]['d'])

    def test_unknown_approval_stops_publication(self):
        practice = study.practice
        pairs = list(practice.build(practice.base.build(), practice.edits()))
        standard.check_dialogues(pairs)
        for n in (13, 59, 78, 94, 100):
            changed = list(pairs)
            changed[n-1] = replace(changed[n-1], permits=('—','—'))
            with self.assertRaises(ValueError):
                standard.check_dialogues(changed)

    def test_first_visit_needs_only_two_recordings(self):
        page = self.files["index.html"].decode()
        self.assertLess(len(self.files["index.html"]), 100_000)
        for bank in pronunciation.BANKS.values():
            self.assertNotIn(bank, page)
        self.assertEqual(page.count(pronunciation.PREFIX), 1)
        self.assertIn('property="og:image"', page)
        self.assertIn('name="description"', page)

    def test_exact_sound_coverage(self):
        groups = release.materials()
        self.assertEqual(len(groups['words']), 2173)
        self.assertEqual(len(groups['course']), 2406)
        self.assertEqual(len(release.core_guide.precision_examples()), 14)
        self.assertTrue(groups['words'].isdisjoint(groups['course']))
        for key, items in groups.items():
            encoded = self.files[pronunciation.BANKS[key]].decode()
            clips = pronunciation.read_bank(key, encoded)
            self.assertEqual(items, clips.keys())
            if key == 'course':
                page = self.files["index.html"].decode()
                subset = page.split(pronunciation.PREFIX, 1)[1].split(");</script>", 1)[0]
                self.assertEqual(json.loads(subset), {s: clips[s] for s in ("и ки.", "ии ки.")})
        self.assertNotIn(pronunciation.BANKS['trials'], self.files)

    def test_unrelated_data_is_protected(self):
        with TemporaryDirectory() as work:
            folder = Path(work) / 'site'
            release.publish(self.files, folder)
            foreign = folder / 'answers.tsv'
            foreign.write_text('private', encoding='utf-8')
            with self.assertRaises(ValueError):
                release.publish(self.files, folder)
            self.assertEqual(foreign.read_text(encoding='utf-8'), 'private')
            foreign.unlink()
            entry = folder / 'index.html'
            entry.write_text('edited', encoding='utf-8')
            with self.assertRaises(ValueError):
                release.publish(self.files, folder)
            self.assertEqual(entry.read_text(encoding='utf-8'), 'edited')
