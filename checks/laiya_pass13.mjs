// Run from the repository root: node checks/laiya_pass13.mjs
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




const sound=w=>w.replace(/(.)\1+/gu,"$1"),roles=vs.flatMap(v=>[v+"эвэ",v+"эвэам"]),older=[...new Set(inv.filter(w=>!roles.includes(w)).map(sound))],oldset=new Set(older);
const splits=s=>Array.from({length:s.length-1},(_,i)=>[s.slice(0,i+1),s.slice(i+1)]).concat(Array.from({length:s.length},(_,i)=>[s.slice(0,i+1),s.slice(i)]));
function matches(s,n){if(n===1)return oldset.has(s)?[s]:null;for(const [a,b] of splits(s)){if(!oldset.has(a))continue;const tail=matches(b,n-1);if(tail)return [a,...tail]}return null}
let direct=[],adjacent=[],count=0;
for(const r of roles){for(const n of [1,2,3]){const m=matches(sound(r),n);if(m)direct.push({r,m})}for(const o of older)for(const seq of [[r,o],[o,r]]){count++;const m=matches(sound(seq.join("")),2);if(m)adjacent.push({seq,m})}}
const newRoots=["тим","ро","мэло","рэл","нэм","мэу"];
const newForms=newRoots.flatMap(v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])]),rest=inv.filter(w=>!newForms.includes(w)),idx=new Map();for(const w of rest){const k=sound(w);if(!idx.has(k))idx.set(k,[]);idx.get(k).push(w)}
const collisions=newForms.flatMap(w=>(idx.get(sound(w))||[]).map(x=>[w,x]));
const rootSplits=[];const previous=new Set(rest.map(sound));
for(const v of newRoots)for(const [a,b] of splits(v))if(previous.has(a)&&previous.has(b))rootSplits.push({v,a,b});
const shape=w=>{const runs=w.split(/[аэиоу]/);return runs.length>1&&runs[0].length<=1&&runs.at(-1).length<=1&&runs.slice(1,-1).every(r=>r.length<=2)&&!/(.)\1{3}/u.test(w)&&[...w].every(c=>letters.includes(c))};
assert.equal(roots.length,186);assert.equal(vs.length,30);assert.equal(inv.length,787);
assert(newRoots.every(v=>vs.includes(v)&&roots.includes(v)));assert(newForms.every(w=>inv.includes(w)&&shape(w)));
assert.equal(new Set(newForms).size,78);assert.equal(new Set(newForms.map(sound)).size,78);assert.equal(collisions.length,0);
assert.equal(roles.length,60);assert.equal(count,83520);assert.equal(direct.length,0);assert.equal(adjacent.length,0);
// Record genuine stress-model collisions rather than ignoring them.
assert.deepEqual(rootSplits,[{v:"тим",a:"ти",b:"им"},{v:"нэм",a:"нэ",b:"эм"}]);
console.log(JSON.stringify({entries:roots.length,verbs:vs.length,inventory:inv.length,newForms:newForms.length,roles:roles.length,older:older.length,adjacentCount:count,direct,adjacent,collisions,rootSplits},null,2));
