// Shared finite model. Reconstruct the baseline for historical candidate
// comparisons only. Active speech, spelling and role checks use all entries.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const letters="аэиоупбтквсмнрл";
const read=p=>readFileSync(p,'utf8');
const morph=read("Lean/Laiu/Morphology.lean"),lex=read("Lean/Laiu/Lexicon.lean");
const extract=n=>[...morph.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
const activeVs=extract("verbs"),ns=extract("nouns"),adjs=extract("adjectives"),digits=extract("digits"),rank=extract("rankSuffixes").slice(1),suffix=["ри","ур","ас","ив","ум","эвэ"];
const activeRoots=[...lex.matchAll(/^\s*\("([^"]+)",/gm)].map(x=>x[1]);
// Freeze the pre-hearing-root inventory used by earlier labs. Pass 29 keeps
// testing би against this 7c36c23-era set after both auditory roots are added.
const auditoryRoots=["би","бис"];
const vs=activeVs.filter(word=>!auditoryRoots.includes(word)),roots=activeRoots.filter(word=>!auditoryRoots.includes(word));
const p=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ"],clear=["имэ","амэ","авэ","умэ","омэ","эмэ"],nums=digits.flatMap(d=>rank.map(s=>d+s));
const inv=[...new Set([...roots,...vs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...ns.map(n=>n+"ам"),...adjs.flatMap(a=>[a+"ал",a+"алам",a+"у",a.replace(/[аэиоу]/,x=>x+x)]),"наау",...nums,...p.map(x=>"сул"+x),...clear.flatMap(x=>[x,"сул"+x]),...["нэ",...digits,...nums,"эмки"].map(x=>x+"вэ"),...ns.map(n=>n+(/[аэиоу]/.test(n.at(-1))?"л":"")+"ун")])];

const approved = ["тим","ро","мэло","рэл","нэм","мэу"];
const added = approved.flatMap(v => [v, ...suffix.flatMap(s => [v+s, v+s+"ам"])]);
const baseline = inv.filter(w => !added.includes(w));
assert.equal(inv.length, 787);
assert.equal(baseline.length, 709);
assert(approved.every(v => vs.includes(v) && roots.includes(v)));
const activeInv=[...new Set([...inv,...auditoryRoots.flatMap(root=>[root,...suffix.flatMap(s=>[root+s,root+s+"ам"])])])];
export {activeInv, activeRoots, activeVs, baseline, inv, letters, roots, vs, suffix};
