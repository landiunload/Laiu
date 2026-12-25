"""Independent finite selection-revision and semantic-loss reference."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import unittest

from origin_refinement import evaluate
from test_origin_reported_knowledge import inspect, options, lists, code


def generic_facts():
    for rows in lists(tuple(product(range(3), (False, True))), 2):
        table = {}
        for key, value in rows:
            if key in table and table[key] != value:
                break
            table[key] = value
        else:
            yield table


def generic_cases():
    tables = tuple(generic_facts())
    for old, new in product(tables, repeat=2):
        yield "".join(str(k) + code(v) for k, v in reversed(tuple(old.items())) if new.get(k) != v)


def projection(stores, mask):
    result = []
    for prefix, rows in zip("FDA", stores, strict=True):
        key, table, _ = inspect(rows, mask)
        if key is not None:
            return prefix + str(key), None
        result.append(table.get(0))
    return None, tuple(result)


def state_code(state):
    free, low, p0 = state
    vals = evaluate((free, low, None, p0, None, None))
    domain = "U" if low is None else ("0" if low == () else "1")
    return code(free) + "U" + domain + "U" + code(p0) + "U|" + "".join(
        code(vals[i]) for i in (0, 1, 2, 3, 6, 8))


def loss_code(old, new):
    losses = []
    for i, (a, b) in enumerate(zip(old, new, strict=True)):
        if a is None or a == b:
            losses.append("-")
        else:
            losses.append(("0" if a == () else "1") if i == 1 else code(a))
    return ("1" if losses == ["-"] * 3 else "0") + "".join(losses)


def typed_cases():
    for stores in product(options(False, True), options((), (False,)), options(False, True)):
        projections = [projection(stores, mask) for mask in range(16)]
        for old_mask, new_mask in product(range(16), repeat=2):
            old_err, old = projections[old_mask]
            new_err, new = projections[new_mask]
            if old_err:
                yield "B" + old_err, old_mask, new_mask
            elif new_err:
                yield "A" + new_err, old_mask, new_mask
            else:
                yield "O" + loss_code(old, new) + "|" + state_code(old) + "|" + state_code(new), old_mask, new_mask


class OriginSelectionRevision(unittest.TestCase):
    def test_exact_cases_and_safe_known_preservation(self):
        generic = tuple(generic_cases())
        self.assertEqual(len(generic), 1369)
        count = Counter()
        for row, old_mask, new_mask in typed_cases():
            count[row[0]] += 1
            if row[0] != "O":
                continue
            _, _, old, _, new = row.split("|")
            has_loss = row[1] == "0"
            if old_mask & new_mask == old_mask:
                self.assertFalse(has_loss)
            if not has_loss:
                self.assertTrue(all(a == "U" or a == b for a, b in zip(old, new, strict=True)))
                if old_mask & new_mask != old_mask:
                    count["nonmonotone-safe"] += 1
            elif any(a != "U" and a != b for a, b in zip(old, new, strict=True)):
                count["changed-known"] += 1
        self.assertEqual(sum(count[k] for k in "BAO"), 87808)
        self.assertGreater(count["nonmonotone-safe"], 0)
        self.assertGreater(count["changed-known"], 0)

    def test_support_switch_is_not_necessarily_loss(self):
        stores = (options(False, True)[5], (), ())
        self.assertEqual(projection(stores, 2)[1], projection(stores, 4)[1])
        self.assertEqual(loss_code(projection(stores, 2)[1], projection(stores, 4)[1]), "1---")

    def test_withdrawal_and_replacement_can_change_known_result(self):
        old = (False, (), True)
        withdrawn = (False, None, True)
        changed = (False, (False,), True)
        self.assertEqual(loss_code(old, withdrawn), "0-0-")
        self.assertEqual(loss_code(old, changed), "0-0-")
        self.assertEqual(state_code(old).split("|")[1][2:4], "01")
        self.assertEqual(state_code(withdrawn).split("|")[1][2:4], "UU")
        self.assertEqual(state_code(changed).split("|")[1][2:4], "11")

    def test_actual_lean_revision_and_guard(self):
        root = Path(__file__).resolve().parents[1]
        if not (root / "Lean/.lake/build/lib/lean/Laiu/OriginSelectionRevision.olean").is_file():
            self.skipTest("Build Lean OriginSelectionRevision first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "--run", "../checks/origin_selection_revision.lean"],
                                cwd=root / "Lean", encoding="utf-8", capture_output=True,
                                timeout=120, check=True).stdout.splitlines()
        marker = output.index("--typed--")
        self.assertEqual(marker, 1369)
        for i, (actual, expected) in enumerate(zip(output[:marker], generic_cases(), strict=True)):
            self.assertEqual(actual, expected, f"generic {i}")
        for i, (actual, (expected, _, _)) in enumerate(zip(output[marker+1:], typed_cases(), strict=True)):
            self.assertEqual(actual, expected, f"typed {i}")
