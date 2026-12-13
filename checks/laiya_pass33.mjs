// Run from the repository root: node checks/laiya_pass33.mjs
// Alternatives for voice, with approved би, бис and бэ reserved jointly.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { inv, vs, suffix } from "./laiya_inventory.mjs";
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const extract=n=>[...source.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const ns=extract("nouns"),adjs=extract("adjectives");
const sound=w=>w.replace(/(.)\1+/gu,"$1"),vf=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const accepted=[...inv,...vf("би"),...vf("бис"),"бэ","бэам","бэлун"],known=new Set(accepted.map(sound));
const family=n=>[n,n+"ам",n+(/[аэиоу]/.test(n.at(-1))?"л":"")+"ун"];
const shape=w=>{let r=w.split(/[аэиоу]/);return r.length>1&&r[0].length<=1&&r.at(-1).length<=1&&r.slice(1,-1).every(x=>x.length<=2)&&!/(.)\1{3}/u.test(w)};
const splits=w=>Array.from({length:w.length-1},(_,i)=>[w.slice(0,i+1),w.slice(i+1)]).concat(Array.from({length:w.length},(_,i)=>[w.slice(0,i+1),w.slice(i)]));
const vowels="аэиоу",cs="пбтквсмнрл";
const cands=[...new Set([...vowels].flatMap(v=>["м"+v,v+"м",...[...cs].flatMap(c=>["м"+v+c,c+v+"м"]),...[...vowels].flatMap(u=>["м"+v+u,v+"м"+u,v+u+"м"])]))];
const results=cands.map(v=>{const f=family(v),sf=f.map(sound);return {v,ok:f.every(shape)&&new Set(sf).size===f.length&&!sf.some(w=>known.has(w)),splits:splits(sound(v)).filter(([a,b])=>known.has(a)&&known.has(b)),near:accepted.filter(w=>w.length===v.length&&[...w].filter((c,i)=>c!==v[i]).length===1)}});
const pass=results.filter(x=>x.ok&&!x.splits.length);
const roles=[...vs,"би","бис"].flatMap(v=>[v+"эвэ",v+"эвэам"]);
const nounForms=[...new Set([...ns.flatMap(n=>[n,n+"ам"]),...[...vs,"би","бис"].flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...adjs.flatMap(a=>[a+"ал",a+"алам"]),"бэ","бэам"])];
const pron=["и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ"],verbs=["би","бис","пи","рис","ро","тим","нэм","мит"];
const oldNP=new Set(["",...adjs].flatMap(a=>nounForms.map(n=>sound(a+n))));
const oldClauses=new Map;let oldClauseRecords=0;
for(const s of pron)for(const verb of verbs)for(const t of ["","ло","лэ","лу"])for(const n of ["",...nounForms,...pron]){const k=sound(s+verb+t+n);if(!oldClauses.has(k))oldClauses.set(k,[s,verb,t,n]);oldClauseRecords++;}
function run(v){
 const f=family(v),set=new Set([...accepted,...f].filter(w=>!roles.includes(w)).map(sound));let direct=0,adj=0;
 function matches(s,n){if(n===1)return set.has(s);for(const [a,b] of splits(s)){if(set.has(a)&&matches(b,n-1))return true;}return false;}
 for(const r of roles){for(const n of [1,2,3])if(matches(sound(r),n))direct++;for(const o of set)for(const seq of [[r,o],[o,r]])if(matches(sound(seq.join("")),2))adj++;}
 const nps=adjs.flatMap(a=>f.slice(0,2).map(n=>[a,n]));
 const npCollision=nps.filter(([a,n])=>known.has(sound(a+n))||oldNP.has(sound(a+n)));
 let c=0,checked=0;for(const s of pron)for(const verb of verbs)for(const t of ["","ло","лэ","лу"])for(const n of f.slice(0,2)){checked++;if(oldClauses.has(sound(s+verb+t+n)))c++;}
 return {v,f,direct,adj,pairs:roles.length*set.size*2,npChecked:nps.length,npCollision:npCollision.length,clauseChecked:checked,clauseCross:c,near:results.find(x=>x.v===v).near};
}
const shortlist=["мэ","мэл","мэр","мэм","мон","мун","моб","бом","ром"].map(run);
assert.equal(inv.length,787);assert.equal(new Set(accepted).size,816);assert.equal(cands.length,180);assert.equal(pass.length,62);
assert(shortlist.every(x=>pass.some(r=>r.v===x.v)&&x.direct===0&&x.adj===0&&x.pairs===92672));
assert.equal(shortlist.find(x=>x.v==="мэ").clauseCross,377);
assert.equal(shortlist.find(x=>x.v==="мун").npCollision,1);
assert(shortlist.filter(x=>!["мэ","мун"].includes(x.v)).every(x=>x.npCollision===0&&x.clauseCross===0));
console.log(JSON.stringify({tested:cands.length,passed:pass.length,oldClauseRecords,shortlist}));
