"""Regression witnesses for the experimental, explicitly bounded model."""
import unittest
from context_confirmation_trial import Question, Memory, bare, tagged, wire, fixtures, benchmark


class ContextConfirmation(unittest.TestCase):
    def test_scoped_reference_and_counterexample(self):
        a = Question((0, 0), 1, 2, 0, 0, 'тим', False)
        b = Question((0, 1), 1, 2, 0, 1, 'тим', False)
        memory = Memory((b,), (a, b))
        self.assertNotEqual(bare(memory, True), a.meaning(True))
        self.assertIsNone(tagged(memory, a.ref, True))
        self.assertEqual(tagged(memory, b.ref, False), b.meaning(False))
        # If both memories silently rebind an old identifier, even a labelled
        # answer can be wrong. The scoped immutable-association assumption matters.
        reused = Question(a.ref, 1, 2, 0, 1, 'тим', False)
        self.assertNotEqual(tagged(Memory((reused,), (reused,)), a.ref, True), a.meaning(True))
        self.assertIsNone(tagged(Memory((reused,), (a, reused)), a.ref, True))

    def test_all_faults_and_polarities(self):
        groups = list(fixtures())
        self.assertEqual(len(groups), 384)
        for kind, session, confirm in groups:
            with self.subTest(kind=kind, confirm=confirm):
                first, final, _ = wire(session, confirm=confirm, policy='tagged')
                self.assertTrue(final)
                self.assertEqual(first, 'correct' if kind in ('shared', 'no_receipt') else 'refused')

    def test_benchmark_and_cost_tradeoff(self):
        r = benchmark()
        self.assertEqual([r[p]['total']['correct_final'] for p in ('full','bare','tagged')], [384, 256, 384])
        self.assertEqual(r['bare']['total']['wrong'], 128)
        self.assertEqual(r['tagged']['total']['wrong'], 0)
        self.assertEqual(r['tagged']['total']['refused'], 256)
        self.assertLess(r['tagged']['categories']['shared']['cost'], r['full']['categories']['shared']['cost'])
        self.assertGreater(r['tagged']['total']['cost'], r['full']['total']['cost'])
        self.assertGreater(benchmark(tag_cost=3)['tagged']['total']['cost'], r['tagged']['total']['cost'])
        with self.assertRaises(ValueError):
            benchmark(tag_cost=0)


if __name__ == '__main__':
    unittest.main()
