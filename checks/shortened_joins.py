"""Noncanonical loss of exactly one identical consonant at a written join.

This is a discrete letter experiment, not a pronunciation rule, acoustic
simulation, or listener test. Punctuation and vowels are unchanged.
"""
from collections import Counter

from preference_boundaries import groups, count_paths
from preference_grammar import presentation_rows, dialogue_rows, alternatives, render, inspect
from preference_profiles import CONSONANTS, MARKS, TOKEN, profile
from sense_frequency import inventory


def shortened_pairs(lexicon):
    pairs = [(a, b, a+b[1:]) for a in lexicon for b in lexicon
             if a[-1] == b[0] and a[-1] in CONSONANTS]
    return len(pairs), sorted((a,b,c) for a,b,c in pairs if c in lexicon)


def target_joins(words):
    return [i for i in range(1,len(words))
            if words[i-1][-1] == words[i][0] and words[i][0] in CONSONANTS]


def group_counts(presentations, lexicon):
    stats = Counter()
    for _, _, _, phrase in presentations:
        stats["presentations"] += 1
        try:
            runs = list(groups(phrase))
        except ValueError:
            stats["outside_alphabet"] += 1
            continue
        stats["groups"] += len(runs)
        for words in runs:
            joins = target_joins(words)
            stats["geminate_joins"] += len(joins)
            stats["groups_geminate"] += bool(joins)
            for i in joins:
                a,b = words[i-1:i+1]
                stats["join_known_single"] += a+b[1:] in lexicon
                if any(w not in lexicon for w in words):
                    stats["join_outside_atlas"] += 1
                    continue
                text = "".join(words)
                p = sum(map(len,words[:i]))
                shortened = text[:p]+text[p+1:]
                old,new = count_paths(text,lexicon),count_paths(shortened,lexicon)
                stats["path_transition_"+str(old)+"_"+str(new)] += 1
    return stats


def grammar_cases(presentations, lexicon):
    """Only whole presentations whose original words belong to the Atlas."""
    cases = []
    for study,key,n,phrase in presentations:
        try:
            profile(phrase)
        except ValueError:
            continue
        tokens = TOKEN.findall(phrase)
        if any(w not in lexicon and w not in MARKS for w in tokens):
            continue
        for i in target_joins(tokens):
            a,b = tokens[i-1:i+1]
            changed = tokens[:i-1]+[a+b[1:]]+tokens[i+1:]
            candidates = alternatives(render(changed),lexicon)
            cases.append((study,key,n,phrase,a,b,candidates))
    texts = list(dict.fromkeys(t for _, _, _, phrase, _, _, candidates in cases
                              for t in (phrase,*candidates)))
    parsed = dict(zip(texts,inspect(texts),strict=True))
    stats, witnesses = Counter(), []
    for study,key,n,phrase,a,b,candidates in cases:
        original = parsed[phrase]
        stats["cases"] += 1
        stats["original_"+original["status"]] += 1
        stats["paths"] += len(candidates)
        stats.update("path_"+parsed[t]["status"] for t in candidates)
        accepted = [t for t in candidates if parsed[t]["status"]=="ok"]
        stats["with_accepted_path"] += bool(accepted)
        if original["status"]=="ok":
            different = [t for t in accepted if parsed[t]["signature"] != original["signature"]]
            stats["covered_source_different_structure"] += bool(different)
            if different:
                witnesses.extend((study,key,n,phrase,a,b,t,original,parsed[t]) for t in different)
    stats["unique_texts"] = len(texts)
    return stats,witnesses


def report():
    lexicon = set(inventory())
    prefs,dialogues = list(presentation_rows()),list(dialogue_rows())
    total,collisions = shortened_pairs(lexicon)
    print(f"Atlas {len(lexicon)} forms, {total} same-consonant joins, {len(collisions)} shortened single forms")
    print("preferences:",dict(group_counts(prefs,lexicon)))
    print("dialogues:",dict(group_counts(dialogues,lexicon)))
    counts,witnesses = grammar_cases(prefs+dialogues,lexicon)
    print("grammar:",dict(counts))
    for study,key,n,phrase,a,b,other,original,changed in witnesses:
        print(study,key,n,phrase,"=>",other,original["signature"],changed["signature"])


if __name__ == "__main__":
    report()
