"""Independent report-selection and finite fact reference."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import unittest

from origin_refinement import evaluate

VALUES = (None, False, True)


def lists(items, depth):
    yield ()
    if depth:
        for x in items:
            for tail in lists(items, depth - 1):
                yield (x,) + tail


def chosen(report, mask):
    source, event, _, value = report
    return mask & (1 << (source * 2 + event)) != 0 and value is not None


def inspect(rows, mask):
    selected = [r for r in rows if chosen(r, mask)]
    table = {}
    for _, _, key, value in selected:
        if key in table and table[key] != value:
            return key, None, selected
        table[key] = value
    return None, table, selected


def code(value):
    return "U" if value is None else str(int(value))


def row_codes(rows):
    return "".join(str(key) + code(value) for key, value in rows)


def generic_cases():
    reports = tuple(product(range(2), range(2), range(2), VALUES))
    for rows in lists(reports, 2):
        for mask in range(16):
            conflict, table, _ = inspect(rows, mask)
            selected = [r for r in rows if chosen(r, mask)]
            if conflict is not None:
                outcome = "E" + str(conflict)
            else:
                outcome = "O" + row_codes(reversed(tuple(table.items()))) + "|" + "".join(
                    code(table.get(k)) for k in range(3))
            supporters = ["".join(str(s) + str(e) for s, e, k, v in selected if k == key and v == value)
                          for key, value in product(range(2), (False, True))]
            yield outcome + "|" + row_codes((k, v) for _, _, k, v in selected) + "|" + ";".join(supporters)


def options(a, b):
    return ((), ((0, 0, 0, None),), ((0, 0, 0, a),), ((1, 1, 0, b),),
            ((0, 0, 0, a), (1, 1, 0, b)),
            ((0, 1, 0, a), (1, 0, 0, a)),
            ((0, 0, 0, a), (0, 0, 0, b)))


def typed_cases():
    for stores in product(options(False, True), options((), (False,)), options(False, True)):
        for mask in range(16):
            projected = []
            for prefix, rows in zip("FDA", stores, strict=True):
                key, table, _ = inspect(rows, mask)
                if key is not None:
                    yield prefix + str(key)
                    break
                projected.append(table.get(0))
            else:
                free, low, p0 = projected
                state = (free, low, None, p0, None, None)
                vals = evaluate(state)
                domain = "U" if low is None else ("0" if low == () else "1")
                yield "O" + code(free) + "U" + domain + "U" + code(p0) + "U|" + "".join(
                    code(vals[i]) for i in (0, 1, 2, 3, 6, 8))


class OriginReportedKnowledge(unittest.TestCase):
    def test_exact_case_counts(self):
        generic = Counter(row[0] for row in generic_cases())
        typed = Counter(row[0] for row in typed_cases())
        self.assertEqual(sum(generic.values()), 9616)
        self.assertEqual(sum(typed.values()), 5488)
        self.assertEqual(set(generic), {"E", "O"})
        self.assertEqual(set(typed), {"F", "D", "A", "O"})

    def test_unselected_and_unknown_are_not_facts(self):
        records = [(0, 0, 0, True), (1, 1, 0, False), (0, 1, 1, None)]
        self.assertEqual(inspect(records, 0)[1], {})
        self.assertEqual(inspect(records, 1)[1], {0: True})
        self.assertEqual(inspect(records, 8)[1], {0: False})
        self.assertEqual(inspect(records, 9)[0], 0)
        self.assertEqual(inspect(records, 2)[1], {})
        self.assertEqual(len(records), 3)

    def test_duplicate_source_event_is_not_independent_or_unique(self):
        rows = [(0, 0, 0, True)] * 4 + [(0, 0, 0, False)]
        self.assertEqual(inspect(rows, 1)[0], 0)
        self.assertEqual(inspect(rows[:4], 1)[1], {0: True})
        self.assertEqual(len(inspect(rows[:4], 1)[2]), 4)

    def test_actual_lean_projection_and_support_order(self):
        root = Path(__file__).resolve().parents[1]
        if not (root / "Lean/.lake/build/lib/lean/Laiu/OriginReportedKnowledge.olean").is_file():
            self.skipTest("Build Lean OriginReportedKnowledge first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_reported_knowledge.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        marker = output.index("--typed--")
        self.assertEqual(marker, 9616)
        for i, (actual, expected) in enumerate(zip(output[:marker], generic_cases(), strict=True)):
            self.assertEqual(actual, expected, f"generic {i}")
        for i, (actual, expected) in enumerate(zip(output[marker+1:], typed_cases(), strict=True)):
            self.assertEqual(actual, expected, f"typed {i}")
