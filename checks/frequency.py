"""Verify Laiu's editorial shortlist with optional wordfreq==3.1.1.

Robyn Speer, wordfreq, doi:10.5281/zenodo.7199437. Includes SUBTLEX by
Marc Brysbaert et al. See https://github.com/rspeer/wordfreq#license-and-credits
for all sources. The input table contains glosses and our selection, no word lists
or frequency values from the package.
"""

import argparse
import csv
from importlib.metadata import version
from pathlib import Path
from statistics import median

LANGS = ("ru", "en", "fr", "es", "it")
FIELDS = ("laiu", *LANGS, "priority")
TABLE = Path(__file__).with_suffix(".tsv")


def load(path=TABLE):
    with path.open(encoding="utf-8-sig", newline="") as src:
        reader = csv.DictReader(src, delimiter="\t")
        if tuple(reader.fieldnames or ()) != FIELDS:
            raise ValueError("unexpected frequency columns")
        rows = list(reader)
    seen = set()
    for r in rows:
        if (
            r["laiu"] in seen
            or None in r
            or any(not r[k] or not r[k].isalpha() for k in FIELDS[:-1])
            or r["priority"] not in {"high", "review"}
        ):
            raise ValueError(f"invalid or repeated entry {r}")
        seen.add(r["laiu"])
    return rows


def priority(scores):
    if len(scores) != len(LANGS) or any(not 0 < z <= 9 for z in scores):
        raise ValueError("missing or invalid score")
    return "high" if sum(z >= 5.5 for z in scores) >= 4 else "review"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--table", type=Path, default=TABLE)
    args = parser.parse_args()
    rows = load(args.table)
    if args.verify:
        from wordfreq import zipf_frequency

        if version("wordfreq") != "3.1.1":
            raise ValueError("expected wordfreq==3.1.1")
    for r in rows:
        score = ""
        if args.verify:
            values = [zipf_frequency(r[k], k) for k in LANGS]
            if priority(values) != r["priority"]:
                raise ValueError(f"unexpected priority for {r['laiu']}")
            score = f"{median(values):.2f}"
        print(r["priority"], r["laiu"], r["ru"], score)


if __name__ == "__main__":
    main()
