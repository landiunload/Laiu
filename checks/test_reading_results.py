"""Только синтетические TSV. Реальные ответы участников тестам не нужны."""
from collections import Counter
from itertools import groupby, product
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import reading_results as r


HEADER = b"version\tplan\tposition\tpair\tfont\ttarget\tleft\tchoice\tms\tinterrupted"
FONTS = ("Bloom", "Flow", "Mono", "Hand")
IDS = range(1, 17)


def fixture(plan=1, ms=50, replies=None):
    rows = [HEADER]
    seen = Counter()
    for pos in IDS:
        pair, font, target, left = r.assignment(plan, pos)
        choice, elapsed, interrupted = ("L" if target == left else "R"), ms, 0
        if replies:
            choice, elapsed, interrupted = replies[font][seen[font]]
            seen[font] += 1
        rows.append(f"laiu-read-1\t{plan}\t{pos}\t{pair}\t{font}\t{target}\t{left}\t"
                    f"{choice}\t{elapsed}\t{interrupted}".encode("ascii"))
    return b"\n".join(rows) + b"\n"


def localized(language, plan=1, ms=50):
    head, *lines = fixture(plan, ms).splitlines()
    return head + b"\tinterfaceLanguage\n" + b"".join(
        line.replace(b"laiu-read-1", b"laiu-read-2") + b"\t" + language.encode() + b"\n"
        for line in lines)


class Schedule(unittest.TestCase):
    def test_fixed_vectors(self):
        row = [r.assignment(1, pos) for pos in IDS]
        self.assertEqual([x.pair for x in row], [1, 16, 3, 5, 6, 4, 15, 9, 10, 7, 8, 2, 13, 11, 12, 14])
        self.assertEqual("".join(x.font[0] for x in row), "MFMHHFBBFHBHMMBF")
        self.assertEqual("".join(x.correct for x in row), "LRRLRRRLLRLLLRRL")
        self.assertEqual(r.assignment(16, 1), (16, "Flow", 0, 0))
        self.assertEqual(r.assignment(16, 2), (1, "Mono", 1, 0))
        for bad in (0, 17, -1, 1.0, False, "1"):
            with self.assertRaises(ValueError):
                r.assignment(bad, 1)
            with self.assertRaises(ValueError):
                r.assignment(1, bad)

    def test_orthogonality_and_runs(self):
        grid = [[r.assignment(p, i) for i in IDS] for p in IDS]
        conditions = list(product(FONTS, (0, 1), (0, 1)))
        for row in [*grid, *zip(*grid)]:
            self.assertCountEqual([x.pair for x in row], IDS)
            self.assertCountEqual([x[1:] for x in row], conditions)
        self.assertCountEqual([tuple(x) for row in grid for x in row],
                              list(product(IDS, FONTS, (0, 1), (0, 1))))
        for row in grid:
            for field, cap in (("correct", 3), ("font", 2)):
                longest = max(len(list(g)) for _, g in groupby(getattr(x, field) for x in row))
                self.assertLessEqual(longest, cap)
            sides = "".join(x.correct for x in row)
            self.assertNotRegex(sides, "LRLRLR|RLRLRL")


class Format(unittest.TestCase):
    def test_language_is_a_session_condition(self):
        self.assertEqual(r.parse(fixture()).language, "legacy")
        for language in ("ru", "en", "mixed"):
            raw = localized(language, 16, 86_400_000).replace(b"\n", b"\r\n")
            run = r.parse(raw)
            self.assertEqual(run.language, language)
            self.assertEqual(run.answers, r.parse(fixture(16, 86_400_000)).answers)
        raw = localized("en")
        for bad in (localized("legacy"), localized(""), localized("EN"),
                    raw.replace(b"\ten\n", b"\tru\n", 1),
                    raw.replace(b"\ten\n", b"\n", 1),
                    raw.replace(b"laiu-read-2", b"laiu-read-1"),
                    raw.replace(b"interfaceLanguage", b"language")):
            with self.assertRaises(ValueError):
                r.parse(bad)

    def test_transport(self):
        for ms in (0, 86_400_000):
            raw = fixture(16, ms)
            ref = r.parse(raw)
            self.assertEqual(ref.plan, 16)
            self.assertEqual([x.ms for x in ref.answers], [ms] * 16)
            for sep in (b"\n", b"\r\n"):
                for final in (True, False):
                    data = raw if final else raw[:-1]
                    self.assertEqual(r.parse(data.replace(b"\n", sep)), ref)

    def test_reject_structure(self):
        raw = fixture()
        lines = raw.splitlines(keepends=True)
        for data in (b"", raw[1:], b"\xef\xbb\xbf" + raw, raw + b"\n", raw + lines[-1],
                     raw.replace(b"\n", b"\r"), raw.replace(b"\n", b"\r\n", 1),
                     raw.replace(b"plan", b"pair"), raw.replace(b"plan", b"plan\tname"),
                     b"".join(lines[:-1]), b"".join(lines[:-1] + [lines[-2]]),
                     b"".join(lines[:1] + [lines[2], lines[1]] + lines[3:]),
                     raw + b" " * 1024, raw.replace(b"\tL\t", b"\tL\t\t", 1)):
            with self.assertRaises(ValueError):
                r.parse(data)

    def test_each_field_and_plan_consistency(self):
        raw = fixture()
        lines = raw.split(b"\n")
        original = lines[1].split(b"\t")
        invalid = (
            (b"laiu-read-2", b"LAIU-read-1"),
            (b"0", b"2", b"-1", b"17", b"01"),
            (b"0", b"2", b"01"), (b"2", b"17", b"01"),
            (b"Bloom", b"Mono ", b"mono", b"unknown"),
            (b"1", b"2", b"00"), (b"1", b"2", b"00"),
            (b"l", b"LR", b'"L"', b" L", b"\x00", b"\xff", b"??"),
            (b"86400001", b"001", b"-0", b"-1", b"+1", b".5", b"1e2", b"5_0", b"NaN",
             "５".encode(), b"1\r", b"1\v", b"1" * 100),
            (b"01", b"-1", b"2", b"true"),
        )
        for field, variants in enumerate(invalid):
            for bad in (*variants, b""):
                columns = original.copy()
                columns[field] = bad
                lines[1] = b"\t".join(columns)
                with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                    r.parse(b"\n".join(lines))
        with self.assertRaises(ValueError):
            r.parse(b"\n".join(raw.split(b"\n")[:5] + fixture(2).split(b"\n")[5:]))


class Analysis(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def store(self, n, data):
        path = self.root / f"private-{n}.tsv"
        path.write_bytes(data)
        return path

    def test_scoring_frozen_plan_one(self):
        # Expected sides in order of appearance for each font, independent of scorer.
        # Bloom RLLR, Flow RRLL, Mono LRLR, Hand LRRL.
        data = fixture(replies={
            "Bloom": [("R", 0, 0), ("L", 7, 0), ("?", 10, 0), ("L", 500, 0)],
            "Flow": [("R", 9, 0), ("R", 11, 0), ("L", 2, 0), ("L", 500, 1)],
            "Mono": [("?", 5, 1), ("L", 4, 0), ("?", 3, 0), ("?", 2, 0)],
            "Hand": [("R", 1, 1), ("L", 3, 1), ("?", 4, 1), ("L", 0, 0)],
        })
        result = r.analyze([self.store(1, data)])
        self.assertEqual(result.fonts, {
            "Bloom": (2, 1, 1, 0, 3.5), "Flow": (3, 0, 0, 1, 9),
            "Mono": (0, 1, 2, 1, None), "Hand": (1, 0, 0, 3, 0),
        })
        self.assertEqual(sum(result.cells), 11)
        self.assertIn("Mono\t0\t1\t2\t1\t—", r.render(result))
        self.assertIn("Hand\t1\t0\t0\t3\t0", r.render(result))

    def test_languages_stay_separate(self):
        paths = [self.store(0, fixture())] + [self.store(n, localized(lang, ms=n))
                                              for n, lang in enumerate(("ru", "en", "mixed", "en"), 1)]
        with self.assertRaisesRegex(ValueError, "язык"):
            r.analyze(paths)
        reports = r.analyze_by_language(paths)
        self.assertEqual({k: v.fonts["Bloom"] for k, v in reports.items()}, {
            "legacy": (4, 0, 0, 0, 50), "ru": (4, 0, 0, 0, 1),
            "en": (8, 0, 0, 0, 3), "mixed": (4, 0, 0, 0, 3)})
        with self.assertRaises(ValueError):
            r.analyze_by_language([*paths, paths[-1]])

    def test_all_interrupted(self):
        raw = fixture().replace(b"\t0\n", b"\t1\n")
        report = r.analyze([self.store(1, raw)])
        self.assertEqual(report.fonts, dict.fromkeys(FONTS, (0, 0, 0, 4, None)))
        self.assertIn("0/256", r.render(report))

    def test_full_and_unbalanced(self):
        paths = [self.store(p, fixture(p, p)) for p in IDS]
        report = r.analyze(reversed(paths))
        self.assertEqual(report.plans, (1,) * 16)
        self.assertEqual(report.cells, (1,) * 256)
        self.assertEqual(report.fonts, dict.fromkeys(FONTS, (64, 0, 0, 0, 8.5)))
        same_plan = self.store(17, fixture(1, 100))
        partial = r.analyze(paths[:-1] + [same_plan])
        self.assertEqual(partial.plans, (2,) + (1,) * 14 + (0,))
        self.assertEqual(Counter(partial.cells), {0: 16, 1: 224, 2: 16})
        self.assertIn("15/16", r.render(partial))
        self.assertIn("1 (2)", r.render(partial))
        self.assertIn("16/16", r.render(r.analyze(paths + [same_plan])))

    def test_no_network_path_probe(self):
        with patch.object(Path, "is_file", side_effect=AssertionError("Не обращаться к сети")):
            with self.assertRaisesRegex(ValueError, "локальный"):
                r.analyze([r"\\example.invalid\data\private.tsv"])

    def test_fail_closed_and_cli(self):
        good = self.store(1, fixture())
        clone = self.store(2, fixture()[:-1].replace(b"\n", b"\r\n"))
        bad = self.store(3, fixture().replace(b"Mono", b"PRIVATE_DATA"))
        for paths in ([], [self.root], [self.root / "missing"], [good, good], [good, clone], [good, bad]):
            with self.assertRaises(ValueError):
                r.analyze(paths)

        def run(*paths):
            return subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", r.__file__, *paths],
                                  cwd=self.root, capture_output=True, encoding="utf-8", timeout=15)

        for path in (clone, bad):
            result = run(good, path)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, "")
            self.assertNotIn("PRIVATE_DATA", result.stderr)
            self.assertNotIn("private-", result.stderr)
        result = run(good)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Bloom\t4\t0\t0\t0\t50", result.stdout)
        self.assertNotIn("private-", result.stdout)
        self.assertEqual(good.read_bytes(), fixture())
        result = run(good, self.store(4, localized("en")), self.store(5, localized("mixed")))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.count("прохождений 1"), 3)
        for label in ("без метки", "EN", "смена языка"):
            self.assertIn(label, result.stdout)


if __name__ == "__main__":
    unittest.main()
