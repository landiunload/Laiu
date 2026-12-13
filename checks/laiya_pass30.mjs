// Run from the repository root: node checks/laiya_pass30.mjs
// Alternatives for intentional listening, screened with author-approved би.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { inv, vs, suffix } from "./laiya_inventory.mjs";
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const extract=n=>[...source.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const ns=extract("nouns"),adjs=extract("adjectives");
const sound=w=>w.replace(/(.)\1+/gu,"$1"),family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const accepted=[...inv,...family("би")],known=new Set(accepted.map(sound));
const shape=w=>{let r=w.split(/[аэиоу]/);return r.length>1&&r[0].length<=1&&r.at(-1).length<=1&&r.slice(1,-1).every(x=>x.length<=2)&&!/(.)\1{3}/u.test(w)};
const splits=w=>Array.from({length:w.length-1},(_,i)=>[w.slice(0,i+1),w.slice(i+1)]).concat(Array.from({length:w.length},(_,i)=>[w.slice(0,i+1),w.slice(i)]));
const cands=[...new Set([..."пбтквсмнрл"].flatMap(c=>["би"+c,c+"би","би"+c+"и","би"+c+"а","би"+c+"у","би"+c+"э","би"+c+"о"]).concat(["биа","биэ","био","биу","мэби","миби"]))];
const results=cands.map(v=>{
 const f=family(v),sf=f.map(sound);
 return {v,ok:f.every(shape)&&new Set(sf).size===f.length&&!sf.some(w=>known.has(w)),conflicts:f.filter(w=>known.has(sound(w))),splits:splits(sound(v)).filter(([a,b])=>known.has(a)&&known.has(b)),near:accepted.filter(w=>w.length===v.length&&[...w].filter((c,i)=>c!==v[i]).length===1)};
});
const passing=results.filter(x=>x.ok&&!x.splits.length);
const roles=[...vs,"би"].flatMap(v=>[v+"эвэ",v+"эвэам"]);
const nounForms=[...new Set([...ns.flatMap(n=>[n,n+"ам"]),...[...vs,"би"].flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...adjs.flatMap(a=>[a+"ал",a+"алам"])])];
const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ"];
const allPersons=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ","имэ","амэ","авэ","умэ","омэ","эмэ"];
const objects=["",...persons,"ил","ну","ир","ур","урам","тив"];
function run(v){
 const f=family(v),all=[...accepted,...f],rr=[...roles,v+"эвэ",v+"эвэам"],non=[...new Set(all.filter(w=>!rr.includes(w)).map(sound))],set=new Set(non);
 function matches(s,n){if(n===1)return set.has(s);for(const [a,b] of splits(s)){if(set.has(a)&&matches(b,n-1))return true;}return false;}
 let direct=0,adj=0;
 for(const r of rr){for(const n of [1,2,3])if(matches(sound(r),n))direct++;for(const o of non)for(const seq of [[r,o],[o,r]])if(matches(sound(seq.join("")),2))adj++;}
 const no=new Set([...nounForms,...f.slice(1)].map(sound)),np=[...nounForms,...allPersons];
 const clashes=np.filter(n=>no.has(sound(v+n)));
 const profile=w=>sound(w.join(""));
 const index=new Map;let fresh=[],records=0;
 for(const a of persons)for(const verb of [...vs,"би",v])for(const t of ["","ло","лэ","лу"])for(const neg of [[],["ли"]])for(const o of objects){
  if(a===o)continue;const w=[a,...neg,verb,...(t?[t]:[]),...(o?[o]:[])];const k=profile(w);
  if(!index.has(k))index.set(k,[]);index.get(k).push({verb,w});if(verb===v)fresh.push(w);records++;
 }
 const cross=fresh.filter(w=>index.get(profile(w)).some(r=>r.verb!==v));
 return {v,direct,adj,pairs:rr.length*non.length*2,records,fresh:fresh.length,verbObjectAsNoun:clashes,clauseCross:cross.length,examples:cross.slice(0,4).map(w=>({w,other:index.get(profile(w)).filter(r=>r.verb!==v)}))};
}
const shortlist=["бик","бис","бип","биб","мэби","бику","бису","бирэ"].map(run);
assert.equal(inv.length,787);assert.equal(new Set(accepted).size,800);assert.equal(cands.length,76);assert.equal(passing.length,13);
assert(shortlist.every(x=>passing.some(p=>p.v===x.v)&&x.direct===0&&x.adj===0&&x.pairs===91904&&x.records===63232&&x.fresh===1976));
assert.equal(shortlist.find(x=>x.v==="мэби").clauseCross,360);
assert(shortlist.filter(x=>x.v!=="мэби").every(x=>x.clauseCross===0));
assert(results.find(x=>x.v==="бил").splits.some(([a,b])=>a==="би"&&b==="ил"));
console.log(JSON.stringify({tested:cands.length,passing:passing.map(x=>x.v),shortlist,excluded:results.filter(x=>["бил","бим","бир","бин"].includes(x.v))}));
