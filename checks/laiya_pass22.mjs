// Run from the repository root: node checks/laiya_pass22.mjs
// Exploratory stress model; no copula omission is approved here.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
import { inv, vs, suffix } from './laiya_inventory.mjs';
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const extract=n=>[...source.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const ns=extract("nouns"),adjs=extract("adjectives");
const nouns=[...new Set([...ns.flatMap(n=>[n,n+"ам"]),...vs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...adjs.flatMap(a=>[a+"ал",a+"алам"])])];
const sound=w=>w.replace(/(.)\1+/gu,"$1");
const nominal=new Map;
for(const a of adjs)for(const n of nouns){const k=sound(a+n);if(!nominal.has(k))nominal.set(k,[]);nominal.get(k).push([a,n])}
const known=new Set(inv.map(sound));
const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","авэ","умэ","омэ","эмэ"];
const subjects=[...nouns,...persons],predicates=subjects.flatMap(n=>adjs.map(a=>[n,a]));
const compressed=new Map;
for(const w of predicates){const k=sound(w.join(""));if(!compressed.has(k))compressed.set(k,[]);compressed.get(k).push(w)}
const conflicts=predicates.filter(w=>known.has(sound(w.join("")))||nominal.has(sound(w.join("")))||compressed.get(sound(w.join(""))).length>1);
const full=predicates.map(([n,a])=>[n,"ри",a]),fullProfiles=new Set(full.map(w=>sound(w.join(""))));
const fullCross=full.filter(w=>known.has(sound(w.join("")))||nominal.has(sound(w.join(""))));
const ambiguous=[...compressed].filter(([k,v])=>v.length>1);
assert.equal(nouns.length,434);assert.equal(predicates.length,5364);assert.equal(conflicts.length,39);
assert.equal(fullCross.length,0);assert.equal(fullProfiles.size,5316);
assert(ambiguous.some(([k,v])=>k==="тиви"&&v.some(w=>w.join(" ")==="ти ви")&&v.some(w=>w.join(" ")==="тив ви")));
console.log(JSON.stringify({subjects:subjects.length,cases:predicates.length,shortDistinct:compressed.size,conflicts:conflicts.length,safeInModel:predicates.length-conflicts.length,fullDistinct:fullProfiles.size,fullCross:fullCross.length,ambiguous,examples:conflicts}));
