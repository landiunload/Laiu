// Run from the repository root: node checks/laiya_pass09.mjs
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


const squash=s=>s.replace(/(.)\1+/gu,"$1"),family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const selected=["тим","мэло","нэм","рэл","мэву"];
const selectedForms=selected.flatMap(family);
assert.equal(inv.length,709);assert.equal(selectedForms.length,65);
const base=new Set(inv),baseProfiles=new Set(inv.map(squash));
assert(selectedForms.every(w=>!base.has(w)&&!baseProfiles.has(squash(w))));
assert.equal(new Set(selectedForms.map(squash)).size,65);
const old=new Set([...inv,...selectedForms]),profiles=new Map;
for(const w of old){const k=squash(w);if(!profiles.has(k))profiles.set(k,[]);profiles.get(k).push(w)}
const near=(a,b)=>a.length===b.length&&[...a].filter((x,i)=>x!==b[i]).length===1;
const candidates=["тор","торэ","тори","тору","тол","толи","толо","томэ","томи","томо","тому","тэро","лото","лот","лом","ром","ро","рон","ромэ","роми","роти","тон","тос","топ","ток","моро","мори","моло","мору","моли","мото","моти","мот","торм","тони","тону","тоно","това","тови","тола","толу","от","оти","отэ","оту","отам","ом","омэ","омир","олим","олар","орим","отир","отэл","тэло","тэри","рэто"];
const results=candidates.map(v=>{const f=family(v);return {v,exact:f.filter(w=>old.has(w)),sound:f.flatMap(w=>(profiles.get(squash(w))||[]).filter(x=>x!==w).map(x=>w+"/"+x)),self:f.length-new Set(f.map(squash)).size,near:[...old].filter(w=>near(v,w)),split:[...old].flatMap(a=>v.startsWith(a)&&old.has(v.slice(a.length))?[a+" "+v.slice(a.length)]:[])}});
const clean=results.filter(r=>!r.exact.length&&!r.sound.length&&!r.self&&!r.split.length);
assert.equal(results.length,57);assert.equal(clean.length,23);
for(const v of ["ро","ром","ромэ","рон","тор","торэ"])assert(clean.some(r=>r.v===v));
console.log(JSON.stringify({selected,selectedForms:selectedForms.length,base:inv.length,candidates:results.length,clean,results},null,2));
