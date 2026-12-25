"""Noncanonical written-prosody profiles of the existing listening preferences.

No audio is loaded. These counts do not predict pleasantness or understanding.
"""
from collections import Counter
from dataclasses import dataclass
import re

from check_docs import LISTENING_STUDIES

VOWELS = frozenset("аэиоу")
CONSONANTS = frozenset("пбтквсмнрл")
LETTERS = VOWELS | CONSONANTS
MARKS = frozenset(",.!?·;:—-")
TOKEN = re.compile(r"[аэиоупбтквсмнрл]+|[,!?·.;:—-]")


@dataclass(frozen=True)
class Profile:
    words: int
    beats: int
    nuclei: int
    joins: int
    restart: int
    hiatus: int
    geminate: int
    cluster: int
    breaks: int
    internal_cc: int
    sonorants: int

    @property
    def marked_joins(self):
        # Deliberately excludes unlike-vowel hiatus, already canonical,
        # and unlike mixed consonant-vowel boundaries.
        return self.restart + self.geminate + self.cluster


def profile(phrase):
    if any(c not in LETTERS | MARKS and not c.isspace() for c in phrase):
        raise ValueError(f"Unexpected symbol in trial phrase: {phrase!r}")
    words = beats = nuclei = joins = restart = hiatus = geminate = cluster = breaks = internal_cc = sonorants = 0
    prev = ""
    for token in TOKEN.findall(phrase):
        if token in MARKS:
            if prev:
                breaks += 1
            prev = ""
            continue
        words += 1
        beats += sum(c in VOWELS for c in token)
        nuclei += sum(c in VOWELS and (i == 0 or token[i-1] != c)
                      for i, c in enumerate(token))
        internal_cc += sum(a in CONSONANTS and b in CONSONANTS for a, b in zip(token, token[1:]))
        sonorants += sum(c in "лмн" for c in token)
        if prev:
            joins += 1
            a, b = prev[-1], token[0]
            if a in VOWELS and b in VOWELS:
                if a == b:
                    restart += 1
                else:
                    hiatus += 1
            elif a in CONSONANTS and b in CONSONANTS:
                if a == b:
                    geminate += 1
                else:
                    cluster += 1
        prev = token
    return Profile(words, beats, nuclei, joins, restart, hiatus, geminate, cluster,
                   breaks, internal_cc, sonorants)


def deck():
    # The canonical Markdown stimulus tables are parsed by the existing
    # listening checker; audio bundles, ratings and recorded times are not read.
    for study, (_, _, read_rows) in LISTENING_STUDIES.items():
        _, preference = read_rows()
        for item in preference:
            yield study or "general", item["id"], item["title"], tuple(item["phrases"])


def analyse(items=None):
    if items is None:
        items = deck()
    stats = Counter()
    tradeoffs = []
    equal_beat_variants = []
    for study, key, title, (a, b) in items:
        pa, pb = profile(a), profile(b)
        stats["pairs"] += 1
        stats["versions"] += 2
        for p in (pa, pb):
            for name in Profile.__dataclass_fields__:
                stats[name] += getattr(p, name)
        if pa.beats == pb.beats:
            stats["equal_beats"] += 1
            if pa.marked_joins != pb.marked_joins:
                stats["equal_beats_different_joins"] += 1
                equal_beat_variants.append((study, key, title, a, b, pa, pb))
        else:
            stats["different_beats"] += 1
            short, long = (pa, pb) if pa.beats < pb.beats else (pb, pa)
            stats["saved_beats"] += long.beats - short.beats
            if short.marked_joins > long.marked_joins:
                stats["shorter_more_joins"] += 1
                tradeoffs.append((study, key, title, a, b, pa, pb))
            elif short.marked_joins == long.marked_joins:
                stats["shorter_same_joins"] += 1
            else:
                stats["shorter_fewer_joins"] += 1
            if short.restart > long.restart:
                stats["shorter_more_restarts"] += 1
            if short.cluster > long.cluster:
                stats["shorter_more_clusters"] += 1
            if short.geminate > long.geminate:
                stats["shorter_more_geminates"] += 1
    return stats, tradeoffs, equal_beat_variants


def report():
    stats, tradeoffs, equal_beat_variants = analyse()
    for key, value in sorted(stats.items()):
        print(f"{key}: {value}")
    for label, rows in (("shorter with more marked joins", tradeoffs),
                        ("equal beats with different marked joins", equal_beat_variants)):
        print(label)
        for study, key, title, a, b, pa, pb in rows:
            print(f"{study}/{key} {title}: {a} | {b}")
            print(f"  beats {pa.beats}/{pb.beats}; restart {pa.restart}/{pb.restart}; "
                  f"geminate {pa.geminate}/{pb.geminate}; cluster {pa.cluster}/{pb.cluster}")
    return stats


if __name__ == "__main__":
    report()
