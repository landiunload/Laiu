"""Experimental lower bound for pronoun length in a shared closed domain.

These are string profiles and proxy costs, not recordings, listener results,
or a proposal to change the ordinary pronouns or their selection rule.
"""
from collections import defaultdict
from itertools import combinations, product
import unittest

from expression_persons import CLEAR, PEOPLE, _profile, normalize_word, person_word


def cost(form):
    vowels = "аиоэу"
    # Count vowel runs (not actual syllable duration), vowel letters and letters.
    return (sum(c in vowels for c in _profile(form)),
            sum(c in vowels for c in form), len(form))


def domain_cost(forms):
    return tuple(map(sum, zip(*(cost(w) for w in forms), strict=True)))


def shortest_candidate(domain):
    """Leave one ordinary form per sound class, conditional on a shared domain."""
    groups = defaultdict(list)
    for p in domain:
        groups[_profile(p)].append(p)
    choices = dict(CLEAR)
    for peers in groups.values():
        fixed = [p for p in peers if p == CLEAR[p]]
        if fixed:
            default, = fixed
        else:
            default = max(peers, key=lambda p: tuple(
                b - a for a, b in zip(cost(p), cost(CLEAR[p]), strict=True)))
        choices[default] = default
    return tuple(choices[p] for p in domain)


def optimum(domain):
    """Independent exhaustive oracle using only existing ordinary/clear forms."""
    best = None
    for forms in product(*(tuple(dict.fromkeys((p, CLEAR[p]))) for p in domain)):
        if len(set(map(_profile, forms))) != len(domain):
            continue
        value = domain_cost(forms)
        if best is None or value < best:
            best = value
    return best


class PersonDomainTest(unittest.TestCase):
    def test_exact_domain_bound(self):
        improved = 0
        domains = occurrences = 0
        total_old = [0, 0, 0]
        total_new = [0, 0, 0]
        for size in range(1, len(PEOPLE) + 1):
            for domain in combinations(PEOPLE, size):
                domains += 1
                occurrences += size
                ordinary = tuple(person_word(p, loss=True, alternatives=domain) for p in domain)
                candidate = shortest_candidate(domain)
                self.assertEqual(tuple(map(normalize_word, candidate)), domain)
                self.assertEqual(len(set(map(_profile, candidate))), size)
                old, new = domain_cost(ordinary), domain_cost(candidate)
                self.assertEqual(new, optimum(domain))
                self.assertTrue(all(a <= b for a, b in zip(new, old, strict=True)))
                improved += new < old
                for i in range(3):
                    total_old[i] += old[i]
                    total_new[i] += new[i]
        self.assertEqual((domains, occurrences, improved), (8191, 53248, 1024))
        self.assertEqual(tuple(total_old), (75776, 87040, 109568))
        self.assertEqual(tuple(total_new), (74752, 87040, 108544))
        self.assertEqual(tuple(a - b for a, b in zip(total_old, total_new, strict=True)),
                         (1024, 0, 1024))

    def test_full_domain_and_context_mismatch(self):
        self.assertEqual(shortest_candidate(PEOPLE),
                         tuple(person_word(p, loss=True) for p in PEOPLE))
        speaker = ("аа", "ааа")
        receiver = ("а", "аа", "ааа")
        # A compact profile can mean the wrong person when domains differ.
        compact, polite = shortest_candidate(speaker)
        self.assertEqual((compact, polite), ("аа", "авэ"))
        decoding = dict(zip(map(_profile, shortest_candidate(receiver)), receiver, strict=True))
        self.assertEqual(decoding[_profile(compact)], "а")
        explicit = person_word("аа", loss=True, alternatives=speaker)
        self.assertEqual(explicit, "амэ")
        self.assertEqual(decoding[_profile(explicit)], "аа")


if __name__ == "__main__":
    unittest.main()
