"""Retelling a revised message requires the exact text and local reading."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import precision
import pud_laiu as pud


class Precision(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reviews = pud.latest_reviews(pud.build())
        cls.cards, cls.hints = precision.prepare()
        cls.by_position = {c.position: c for c in cls.cards}

    def test_exact_coverage(self):
        self.assertEqual(len(self.hints), 413)
        self.assertEqual([c.position for c in self.cards], list(pud.ORDER))
        codes = {c.digest[:16] for c in self.cards}
        self.assertEqual(len(codes), 1000)
        self.assertEqual(codes & {old.digest[:16] for old, *_ in self.reviews},
                         codes - self.hints.keys())
        for (old, _, grade, _), new in zip(self.reviews, self.cards, strict=True):
            self.assertEqual((new.position, new.sid), (old.position, old.sid))
            code = new.digest[:16]
            if grade != 'риск':
                self.assertEqual(new, old)
                self.assertNotIn(code, self.hints)
                continue
            self.assertNotEqual(new.digest, old.digest)
            self.assertEqual(pud.tokenize(new.form)[1], pud.tokenize(old.form)[1])
            self.assertEqual(set(self.hints[code]), {'anchor', 'ru', 'en'})
            self.assertIn(self.hints[code]['anchor'], new.form)
        self.assertEqual([n for n in pud.PILOT_POSITIONS if self.by_position[n].digest[:16] in self.hints],
                         [151, 751, 901])

    def fixture(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        for path in precision.FILES:
            shutil.copyfile(pud.CORPUS / path, root / path)
        path = root / 'read-222.tsv'
        return path, path.read_text(encoding='utf-8-sig').splitlines()

    def test_registry_rejects_bad_rows(self):
        path, lines = self.fixture()
        fields = lines[1].split('\t')
        bad = [lines[:-1], lines + lines[-1:], [lines[0], lines[2], lines[1], *lines[3:]]]
        for i, value in [(0, '221'), (0, '0222'), (1, 'и ччч.'), (1, fields[1] + ' и вииввв.'),
                         (1, fields[1].replace('Jeff Knott', 'Someone')), (2, 'ка'),
                         (2, 'ли'), (2, 'кули сул'), (2, '‹Jeff›'), (2, 'и ки'),
                         (3, 'English'), (4, 'Русский'), (3, ''), (4, '</script>')]:
            changes = fields.copy()
            changes[i] = value
            bad.append([lines[0], '\t'.join(changes), *lines[2:]])
        for i, variant in enumerate(bad):
            with self.subTest(case=i), self.assertRaises(ValueError):
                path.write_text('\n'.join(variant) + '\n', encoding='utf-8')
                precision.prepare(folder=path.parent, reviews=self.reviews)

    def test_every_field_changes_the_key_and_invalidates_old_answer(self):
        path, lines = self.fixture()
        previous = self.by_position[222]
        response = path.parent / 'answer.tsv'
        response.write_text(f'code\tform\treading\n{previous.digest[:16]}\t{previous.form}\tOld reading\n',
                            encoding='utf-8')
        fields = lines[1].split('\t')
        keys = {previous.digest}
        for i, value in [(1, fields[1].replace('баман', 'баман ааму')), (2, 'баман'),
                         (3, 'учредили'), (4, 'introduced')]:
            changes = fields.copy()
            changes[i] = value
            path.write_text('\n'.join([lines[0], '\t'.join(changes), *lines[2:]]) + '\n', encoding='utf-8')
            cards, hints = precision.prepare(folder=path.parent, reviews=self.reviews)
            changed = [c for c, old in zip(cards, self.cards, strict=True) if c != old]
            self.assertEqual([c.position for c in changed], [222])
            self.assertIn(changed[0].digest[:16], hints)
            keys.add(changed[0].digest)
            with self.assertRaises(ValueError):
                pud.collect(cards, response, partial=True)
        self.assertEqual(len(keys), 5)

    def test_cli_partial_is_bound_to_the_right_edition(self):
        old = next(c for c, *_ in self.reviews if c.position == 242)
        new = self.by_position[242]
        self.assertEqual(old.form, new.form)
        with TemporaryDirectory() as folder:
            response = Path(folder) / 'answer.tsv'
            cmd = [sys.executable, '-X', 'utf8', pud.__file__]
            for card, mode in [(old, '--latest'), (new, '--reader')]:
                response.write_text(f'code\tform\treading\n{card.digest[:16]}\t{card.form}\tMy reading\n',
                                    encoding='utf-8')
                for flag in ['--latest', '--reader']:
                    result = subprocess.run(cmd + [flag, '--partial', response],
                                            encoding='utf-8', capture_output=True, timeout=30)
                    if mode == flag:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertIn(card.digest + '\tMy reading\t\t', result.stdout)
                    else:
                        self.assertNotEqual(result.returncode, 0)
            for flags in [['--reader'], ['--reader', '--latest', '--partial', response],
                          ['--reader', '--blind', 'all']]:
                self.assertNotEqual(subprocess.run(cmd + flags, capture_output=True, timeout=30).returncode, 0)
