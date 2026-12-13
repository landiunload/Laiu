// Run from the repository root: node checks/laiya_pass35.mjs
// Alternative restriction markers; no canonical change.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import {inv, vs, suffix, roots} from "./laiya_inventory.mjs";
const oldMarker="бэло",fold=w=>w.replace(/(.)\1+/gu,"$1"),vf=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const words=[...inv.filter(w=>w!==oldMarker),...vf("би"),...vf("бис"),"бэ","бэам","бэлун","мон","монам","монун"];
const set=new Set(words.map(fold)),starts=[..."пбтквсмнрл"].filter(c=>words.every(w=>w.at(-1)!==c));
function splits(w,n,known=set){if(n===1)return known.has(w);for(let i=1;i<=w.length;i++)for(const j of [i,i-1]){const a=w.slice(0,i),b=w.slice(j);if(a&&b&&known.has(a)&&fold(a+b)===w&&splits(b,n-1,known))return true;}return false;}
const candidates=starts.flatMap(c=>[..."аэиоу"].flatMap(v=>[c+v,...[..."пбтквсмнрл"].map(d=>c+v+d),...[..."аэиоу"].map(u=>c+v+u)]));
const pass=candidates.filter(w=>![1,2,3].some(n=>splits(fold(w),n)));
const phon=readFileSync("Lean/Laiu/Phonology.lean","utf8");
const avoided=new Set([...phon.split("def avoidedProfiles : List String :=")[1].split("/--")[0].matchAll(/"([^"]+)"/g)].map(x=>x[1]));
const vow=w=>w.replace(/([аэиоу])\1+/gu,"$1");
const persons=["и","имэ","ила","инэ","а","амэ","авэ","у","умэ","о","омэ","э","эмэ"];
const arrangements=[[null,null],...persons.flatMap(p=>[[p,null],[null,p],[p,"и"]])];
const events=[];
for(const actor of persons)for(const item of ["ил","вус"])for(const action of ["кэ","му"])for(const time of ["ло","лэ","лу"])for(const neg of [false,true])for(const [source,recipient] of arrangements){
  for(const scope of ["none","actor","action","item",...(source?["source"]:[]),...(recipient?["recipient"]:[])])events.push({actor,item,action,time,neg,source,recipient,scope});
}
function render(e,m){
 const mark=s=>e.scope===s?[m]:[];
 return [e.actor,...mark("actor"),...(e.neg?["ли"]:[]),e.action,e.time,...mark("action"),e.item,...mark("item"),...(e.source?["эн",e.source,...mark("source")]:[]),...(e.recipient?["куа",e.recipient,...mark("recipient")]:[])];
}
function reverse(m){
 const newer=new Set([...set,fold(m)]);
 return [...roots.filter(w=>w!==oldMarker),"би","бис","бэ","мон"].filter(w=>{
  const k=fold(w);return [2,3].some(n=>!splits(k,n)&&splits(k,n,newer));
 });
}
function test(m){
 const seen=new Set;let duplicate=0,boundary=0,unwanted=0;
 const examples={};
 for(const e of events){
  const w=render(e,m),k=fold(w.join(""));
  if(seen.has(k)){duplicate++;examples.duplicate??=w;}
  seen.add(k);
  if(w.some((t,i)=>i>0&&(t===m||w[i-1]===m)&&w[i-1].at(-1)===t[0])){boundary++;examples.boundary??=w;}
  if(w.some((t,i)=>[1,2,3,4].some(n=>i+n<=w.length&&avoided.has(vow(w.slice(i,i+n).join("")))))){unwanted++;examples.unwanted??=w;}
 }
 return {m,duplicate,boundary,unwanted,reverse:reverse(m),near:words.filter(w=>w.length===m.length&&[...w].filter((c,i)=>c!==m[i]).length===1),examples};
}
const selected=[oldMarker,"бу","бэк","бэс","бэр","бур","бан","бун","бэв","буа","буэ","буи","буо"];
const results=selected.map(test);
assert.equal(starts.join(""),"б");
assert.equal(candidates.length,80);assert.equal(pass.length,38);
assert.equal(events.length,66144);
assert([2,3].every(n=>splits(fold(oldMarker),n)));
console.log(JSON.stringify({starts,tested:candidates.length,pass:pass.length,events:events.length,marked:events.filter(e=>e.scope!=="none").length,results}));

const roleForms=[...vs,"би","бис"].flatMap(v=>[v+"эвэ",v+"эвэам"]);
function roleCheck(m){
 const known=new Set([...words,m].filter(w=>!roleForms.includes(w)).map(fold));
 let direct=0,adj=0,pairs=0;
 for(const r of roleForms){
  if([1,2,3].some(n=>splits(fold(r),n,known)))direct++;
  for(const o of known)for(const w of [r+o,o+r]){pairs++;if(splits(fold(w),2,known))adj++;}
 }
 return {m,direct,adj,pairs};
}
const roleChecks=["бу","бур","бан","бун","бэр","бэс","буо"].map(roleCheck);
assert(roleChecks.every(x=>x.direct===0&&x.adj===0&&x.pairs===92672));
assert(results.filter(x=>["бу","бур","бун","буо"].includes(x.m)).every(x=>x.duplicate===0&&x.boundary===0&&x.unwanted===0&&x.reverse.length===0));
console.log(JSON.stringify({roleChecks}));
