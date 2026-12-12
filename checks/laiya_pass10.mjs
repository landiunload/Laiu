// Run from the repository root: node checks/laiya_pass10.mjs
// Exploratory emotional roots and dialogue; no canonical changes.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const letters="аэиоупбтквсмнрл";
const read=p=>readFileSync(p,'utf8');
const morph=read("Lean/Laiu/Morphology.lean"),lex=read("Lean/Laiu/Lexicon.lean");
const extract=n=>[...morph.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
const vs=extract("verbs"),ns=extract("nouns"),adjs=extract("adjectives"),digits=extract("digits"),rank=extract("rankSuffixes").slice(1),suffix=["ри","ур","ас","ив","ум","эвэ"];
const roots=[...lex.matchAll(/^\s*\("([^"]+)",/gm)].map(x=>x[1]);
const p=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ"],clear=["имэ","амэ","авэ","умэ","омэ","эмэ"],nums=digits.flatMap(d=>rank.map(s=>d+s));
const inv=[...new Set([...roots,...vs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...ns.map(n=>n+"ам"),...adjs.flatMap(a=>[a+"ал",a+"алам",a+"у",a.replace(/[аэиоу]/,x=>x+x)]),"наау",...nums,...p.map(x=>"сул"+x),...clear.flatMap(x=>[x,"сул"+x]),...["нэ",...digits,...nums,"эмки"].map(x=>x+"вэ"),...ns.map(n=>n+(/[аэиоу]/.test(n.at(-1))?"л":"")+"ун")])];



const selected=[["тим","понимать"],["ро","помнить"],["мэло","скучать по кому-либо"],["рэл","доверять"],["нэм","бояться"],["мэу","надеяться"]];
const squash=s=>s.replace(/(.)\1+/gu,"$1"),family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const forms=selected.flatMap(([v])=>family(v)),old=new Set(inv.map(squash));
const shape=w=>{const runs=w.split(/[аэиоу]/);return runs.length>1&&runs[0].length<=1&&runs.at(-1).length<=1&&runs.slice(1,-1).every(r=>r.length<=2)&&!/(.)\1{3}/u.test(w)&&[...w].every(c=>letters.includes(c))};
assert.equal(inv.length,709);
assert.equal(forms.length,78);
assert.equal(new Set(forms).size,78);
assert.equal(new Set(forms.map(squash)).size,78);
assert(forms.every(w=>!old.has(squash(w))&&shape(w)));
const syll=w=>(w.match(/([аэиоу])\1*/g)||[]).length;
const hope=["мэву","мэу"].map(w=>({w,letters:w.length,syllables:syll(w),vowelBeats:(w.match(/[аэиоу]/g)||[]).length}));
console.log(JSON.stringify({selected,forms:forms.length,totalUnique:inv.length+forms.length,hope,shapePassed:true},null,2));
