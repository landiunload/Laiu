"""LAB20-01: independent bounded transport model, not a Laiu grammar or listening test.

Compare bare confirmation, a previously agreed one-shot reference, and a full
statement with mismatched conversation memories. Reference costs are abstract
word units; no new word or pronunciation is proposed.
"""
from dataclasses import dataclass
from itertools import product
import argparse
import json


@dataclass(frozen=True)
class Question:
    # The identifier is immutable and scoped to the exchange. A revision gets
    # a new identifier; a confirmed association may never be silently rebound.
    ref: tuple[int, int]
    speaker: int
    listener: int
    topic: int
    time: int
    predicate: str
    negative: bool

    def meaning(self, confirm):
        return (self.listener, self.speaker, self.topic, self.time,
                self.predicate, self.negative if confirm else not self.negative)


@dataclass(frozen=True)
class Memory:
    active: tuple[Question, ...]
    # Entries are previously checked associations, not guessed from active.
    acknowledged: tuple[Question, ...] = ()

    def resolve(self, ref):
        matches = [q for q in self.acknowledged if q.ref == ref]
        if len(matches) != 1 or len(self.active) != 1 or self.active[0] != matches[0]:
            return None
        return matches[0]


def bare(memory, confirm):
    if len(memory.active) != 1:
        return None
    return memory.active[0].meaning(confirm)


def tagged(memory, ref, confirm):
    q = memory.resolve(ref)
    return None if q is None else q.meaning(confirm)


def wire(session, *, confirm, policy, tag_cost=1, full_cost=5, repair_cost=1):
    """Return (first-pass outcome, final correctness, total abstract cost).

    Full statements explicitly re-specify the semantic fields, without reading
    the old question. Any detected refusal includes request+full repair cost.
    A silent wrong reading is NOT assumed to be repaired.
    """
    if min(tag_cost, full_cost, repair_cost) < 1:
        raise ValueError("costs must be positive")
    source, receiver, recognized = session
    expected = source.meaning(confirm)
    if policy == 'full' or (policy == 'tagged' and not recognized):
        return 'correct', True, full_cost
    if policy == 'bare':
        got, cost = bare(receiver, confirm), 1
    elif policy == 'tagged':
        got, cost = tagged(receiver, source.ref, confirm), 1 + tag_cost
    else:
        raise ValueError(policy)
    if got is None:
        return 'refused', True, cost + repair_cost + full_cost
    return ('correct', True, cost) if got == expected else ('wrong', False, cost)


def fixtures():
    """Equal-weight fault categories, not empirical frequencies.

    Each source varies roles, topic, time, predicate, and polarity. Some receiver
    histories are stale or have competing open questions. An unacknowledged
    binding must not be used by the sender.
    """
    for i, (speaker, topic, time, verb, neg) in enumerate(product(
            (1, 2), (0, 1), (0, 1), ('тим', 'рэл'), (False, True))):
        q = Question((0, i), speaker, 3-speaker, topic, time, verb, neg)
        other = Question((1, i), speaker, 3-speaker, topic, time+1, verb, neg)
        different = Question((2, i), speaker, 3-speaker, 1-topic, time, verb, not neg)
        contexts = {
            'shared': (Memory((q,), (q,)), True),
            'forgotten': (Memory((), (q,)), True),
            'new_question': (Memory((other,), (q, other)), True),
            'different_topic': (Memory((different,), (q, different)), True),
            'competing': (Memory((q, different), (q, different)), True),
            'no_receipt': (Memory((q,), ()), False),
        }
        for kind, (memory, recognized) in contexts.items():
            for confirm in (False, True):
                yield kind, (q, memory, recognized), confirm


def benchmark(tag_cost=1, full_cost=5, repair_cost=1):
    rows = {}
    for kind, session, confirm in fixtures():
        for policy in ('full', 'bare', 'tagged'):
            row = rows.setdefault(policy, {}).setdefault(kind,
                {'cases': 0, 'correct_first': 0, 'refused': 0, 'wrong': 0,
                 'correct_final': 0, 'cost': 0})
            outcome, final, cost = wire(session, confirm=confirm, policy=policy,
                tag_cost=tag_cost, full_cost=full_cost, repair_cost=repair_cost)
            row['cases'] += 1
            row['correct_first' if outcome == 'correct' else outcome] += 1
            row['correct_final'] += final
            row['cost'] += cost
    return {policy: {'categories': categories, 'total': {
        k: sum(row[k] for row in categories.values()) for k in next(iter(categories.values()))
    }} for policy, categories in rows.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tag-cost', type=int, default=1)
    parser.add_argument('--full-cost', type=int, default=5)
    parser.add_argument('--repair-cost', type=int, default=1)
    args = parser.parse_args()
    print(json.dumps(benchmark(args.tag_cost, args.full_cost, args.repair_cost), indent=2))


if __name__ == '__main__':
    main()
