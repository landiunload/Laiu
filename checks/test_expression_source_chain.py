"""EXPR: nested source scope and structural sharing are not event identity.

These regression checks concern the experimental representation only.
A report's proposition does not establish a true or independent observation.
"""
from itertools import product
import unittest

from expression import Node, graph, parse, unfold
from expression_persons import PEOPLE
from expression_scope import Layer, extract, read


class SourceChain(unittest.TestCase):
    def test_nested_source_roundtrip(self):
        count = 0
        swaps = 0
        for depth in (2, 3):
            for sources in product(PEOPLE, repeat=depth):
                prefix = " ".join(f"мэн {p} тэ" for p in sources)
                suffix = " эт" * depth
                source_layers = tuple(Layer(p, "мэн") for p in sources)
                for verb, negative in product(("ки", "но"), ("", "ли")):
                    action = " ".join(w for w in ("и", negative, verb, "лу") if w)
                    full = f"{prefix} {action}{suffix}"
                    target = Node("action", ("и", negative, verb, "лу"))
                    for outer, question in ((False, ""), (True, ""), (True, "эм"),
                                            (True, "лам"), (True, "лим")):
                        text = (f"и тэпо ааму тэ {full} эт" if outer else full)
                        text += f" {question}" if question else ""
                        with self.subTest(text=text):
                            message = read(text)
                            expected = ((Layer("и", "тэпо", confidence="ааму"),) + source_layers
                                        if outer else source_layers)
                            self.assertEqual(extract(message.thought), (expected, target))
                            self.assertEqual(message.render(), text)
                            self.assertEqual(message.question, question)
                            self.assertEqual(unfold(graph(message.thought)), message.thought)
                        count += 1
                    if sources[0] != sources[-1]:
                        other_prefix = " ".join(f"мэн {p} тэ" for p in reversed(sources))
                        other = f"{other_prefix} {action}{suffix}"
                        self.assertNotEqual(read(full).thought, read(other).thought)
                        self.assertNotEqual(graph(read(full).thought), graph(read(other).thought))
                        swaps += 1
        self.assertEqual(count, 47320)
        self.assertEqual(swaps, 8736)

    def test_equal_source_structure_is_shared_not_erased(self):
        for p in PEOPLE:
            with self.subTest(source=p):
                report = f"мэн {p} тэ и ки лу эт"
                tree = parse(f"{report} на {report}")
                rows = graph(tree)
                self.assertEqual(len(tree.children), 2)
                self.assertEqual(tree.children[0], tree.children[1])
                self.assertEqual(sum(row[0] == "source" for row in rows), 1)
                self.assertEqual(rows[-1][2][0], rows[-1][2][1])
                self.assertEqual(unfold(rows), tree)

    def test_scope_and_depth_boundaries(self):
        for text in ("мэн о тэ мэн у тэ и ки лу эт эт эм",
                     "мэн о тэ мэн у тэ и ки лу эт",
                     "мэн о тэ мэн у тэ и ки лу эт эт эт",
                     "мэн о тэ мэн у тэ и ки лу эт эт лам"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                read(text)
        full = "мэн о тэ " * 16 + "и ки лу" + " эт" * 16
        self.assertEqual(read(full).render(), full)
        too_deep = "мэн о тэ " * 17 + "и ки лу" + " эт" * 17
        with self.assertRaises(ValueError):
            read(too_deep)
