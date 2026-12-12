// Run from the repository root: node checks/laiya_pass28.mjs
// Exploratory root selection for auditory perception, not an approved lexeme.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { inv, vs, suffix } from "./laiya_inventory.mjs";
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const extract=n=>[...source.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const ns=extract("nouns"),adjs=extract("adjectives");
const sound=w=>w.replace(/(.)\1+/gu,"$1"),old=new Set(inv.map(sound));
const shape=w=>{let r=w.split(/[аэиоу]/);return r.length>1&&r[0].length<=1&&r.at(-1).length<=1&&r.slice(1,-1).every(x=>x.length<=2)&&!/(.)\1{3}/u.test(w)};
const family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const splits=w=>Array.from({length:w.length-1},(_,i)=>[w.slice(0,i+1),w.slice(i+1)]).concat(Array.from({length:w.length},(_,i)=>[w.slice(0,i+1),w.slice(i)]));
const vowels="аэиоу",cs="пбтквсмнрл";
const candidates=[...new Set([...vowels].flatMap(v=>["б"+v,v+"б",...[...cs].flatMap(c=>["б"+v+c,c+v+"б"]),...[...vowels].flatMap(u=>["б"+v+u,v+"б"+u,v+u+"б"])]))];
const results=candidates.map(v=>{
 const f=family(v),sf=f.map(sound);
 return {v,ok:f.every(shape)&&new Set(sf).size===f.length&&!sf.some(w=>old.has(w)),splits:splits(sound(v)).filter(([a,b])=>old.has(a)&&old.has(b)),near:inv.filter(w=>w.length===v.length&&[...w].filter((c,i)=>c!==v[i]).length===1)};
});
const pass=results.filter(x=>x.ok&&!x.splits.length);
const roles=vs.flatMap(v=>[v+"эвэ",v+"эвэам"]);
const nounForms=[...new Set([...ns.flatMap(n=>[n,n+"ам"]),...vs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...adjs.flatMap(a=>[a+"ал",a+"алам"])])];
const persons=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ","имэ","амэ","авэ","умэ","омэ","эмэ"];
function run(v){
 const f=family(v),all=[...inv,...f],rr=[...roles,v+"эвэ",v+"эвэам"],non=[...new Set(all.filter(w=>!rr.includes(w)).map(sound))],set=new Set(non);
 function matches(s,n){if(n===1)return set.has(s);for(const [a,b] of splits(s)){if(set.has(a)&&matches(b,n-1))return true;}return false;}
 let direct=0,adj=0;
 for(const r of rr){for(const n of [1,2,3])if(matches(sound(r),n))direct++;for(const o of non)for(const seq of [[r,o],[o,r]])if(matches(sound(seq.join("")),2))adj++;}
 const no=new Set([...nounForms,...f.slice(1)].map(sound)),np=[...nounForms,...persons];
 const clashes=np.filter(n=>no.has(sound(v+n)));
 return {v,direct,adj,pairs:rr.length*non.length*2,verbObjectAsNoun:clashes,near:results.find(r=>r.v===v).near};
}
const shortlist=["бир","бур","бэл","бэр","бил","бин","бун","лэб","би"].map(run);
assert.equal(inv.length,787);assert.equal(candidates.length,180);assert.equal(pass.length,151);
assert(shortlist.every(x=>pass.some(r=>r.v===x.v)));
assert(shortlist.filter(x=>!["бин","бун"].includes(x.v)).every(x=>x.direct===0&&x.adj===0));
assert(shortlist.filter(x=>["бин","бун"].includes(x.v)).every(x=>x.direct===3&&x.adj===1));
assert(shortlist.every(x=>x.pairs===87668));
console.log(JSON.stringify({tested:candidates.length,rootFamilyPass:results.filter(x=>x.ok).length,passed:pass.length,shortlist}));
