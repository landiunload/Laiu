"""One written vowel-duration step with all word boundaries preserved.

This is not an acoustic model or a change to the canonical lengths.
"""
from collections import Counter, defaultdict
import re

from preference_grammar import presentation_rows, dialogue_rows, inspect, render
from preference_profiles import VOWELS, MARKS, TOKEN, profile
from sense_frequency import inventory


def duration_groups(words):
    grouped = defaultdict(list)
    for word in sorted(words):
        key = re.sub(r"([аэиоу])\1+",r"\1",word)
        grouped[key].append(word)
    return {key:forms for key,forms in grouped.items() if len(forms)>1}


def one_step(word, lexicon):
    """The existing forms one vowel beat longer or shorter in one run."""
    result = {}
    for i,c in enumerate(word):
        if c not in VOWELS:
            continue
        longer = word[:i]+c+word[i:]
        if longer in lexicon:
            result[longer] = "longer"
        if i and word[i-1]==c:
            shorter = word[:i]+word[i+1:]
            if shorter in lexicon:
                result[shorter] = "shorter"
    return result


def changed_fields(a,b,prefix=""):
    if isinstance(a,dict) and isinstance(b,dict):
        for key in sorted(a.keys()|b.keys()):
            yield from changed_fields(a.get(key),b.get(key),prefix+"."+key)
    elif a!=b:
        yield prefix


def trial_cases(presentations,lexicon):
    stats = Counter()
    cases=[]
    for study,key,n,phrase in presentations:
        stats["presentations"]+=1
        try:
            profile(phrase)
        except ValueError:
            stats["outside_alphabet"]+=1
            continue
        tokens=TOKEN.findall(phrase)
        if any(w not in lexicon and w not in MARKS for w in tokens):
            stats["outside_atlas"]+=1
            continue
        for i,word in enumerate(tokens):
            if word in MARKS:
                continue
            for other,direction in sorted(one_step(word,lexicon).items()):
                changed=render(tokens[:i]+[other]+tokens[i+1:])
                cases.append((study,key,n,phrase,i,word,other,direction,changed))
                stats["cases"]+=1
                stats[direction]+=1
    return stats,cases


def grammar_cases(cases):
    texts=list(dict.fromkeys(t for _,_,_,p,_,_,_,_,q in cases for t in (p,q)))
    parsed=dict(zip(texts,inspect(texts),strict=True))
    stats,fields,pairs=Counter(),Counter(),Counter()
    for study,key,n,phrase,i,word,other,direction,changed in cases:
        old,new=parsed[phrase],parsed[changed]
        stats["status_"+old["status"]+"_"+new["status"]]+=1
        if old["status"]=="ok" and new["status"]=="ok":
            changes=list(changed_fields(old["signature"],new["signature"]))
            if changes:
                stats["different_structure"]+=1
                stats["different_"+direction]+=1
                fields.update(changes)
                pairs[word,other]+=1
    stats["unique_texts"]=len(texts)
    return stats,fields,pairs


def report():
    stock=inventory()
    roots={w for w,d in stock.items() if d["group"] not in {"Производные","Ясные формы"}}
    lexicon=set(stock)
    root_groups,all_groups=duration_groups(roots),duration_groups(lexicon)
    print("Lexical entries",len(roots),"groups",len(root_groups))
    print("Atlas",len(lexicon),"groups",len(all_groups),
          "forms in groups",sum(map(len,all_groups.values())))
    print("One-step pairs",sum(len(one_step(w,lexicon)) for w in lexicon)//2)
    for key in sorted(all_groups.keys()-root_groups.keys()):
        print(key," / ".join(all_groups[key]))
    all_cases=[]
    for name,presentations in [("preferences",presentation_rows()),("dialogues",dialogue_rows())]:
        counts,cases=trial_cases(presentations,lexicon)
        print(name,dict(counts))
        all_cases.extend(cases)
    stats,fields,pairs=grammar_cases(all_cases)
    print("Grammar",dict(stats),"fields",dict(fields),"pairs",dict(pairs))


if __name__=="__main__":
    report()
