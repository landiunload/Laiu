// Run from the repository root: node checks/laiya_pass36.mjs
// Joint pre-integration regression for the five author decisions.
import assert from "node:assert/strict";
import {inv, vs, suffix} from "./laiya_inventory.mjs";
const fold=w=>w.replace(/(.)\1+/gu,"$1"),vf=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const additions=[...vf("би"),...vf("бис"),"бэ","бэам","бэлун","мон","монам","монун","бу"];
const retained=inv.filter(w=>w!=="бэло"),words=[...retained,...additions];
const olds=new Set(inv.map(fold)),news=new Set(words.map(fold)),retainedProfiles=new Set(retained.map(fold));
assert.equal(words.length,819);
assert.equal(new Set(words).size,819);
assert.equal(new Set(additions.map(fold)).size,33);
assert(additions.every(w=>!retainedProfiles.has(fold(w))));
assert(words.every(w=>w!=="бэло"&&w.at(-1)!=="б"));
function split(w,known,n){
 if(n===1)return known.has(w)?[[w]]:[];
 const out=[];
 for(let i=1;i<=w.length;i++)for(const j of [i,i-1]){
  const a=w.slice(0,i),b=w.slice(j);
  if(a&&b&&known.has(a)&&fold(a+b)===w)for(const r of split(b,known,n-1))out.push([a,...r]);
 }
 return [...new Map(out.map(x=>[x.join(" "),x])).values()];
}
const reverse=[];
let priorChecks=0;
for(const w of retained){const k=fold(w);for(const n of [2,3]){
 priorChecks++;
 const before=new Set(split(k,olds,n).map(x=>x.join(" ")));
 const delta=split(k,news,n).filter(x=>!before.has(x.join(" ")));
 if(delta.length)reverse.push({w,n,delta});
}}
assert.equal(reverse.length,0);
const ownFamily=w=>w==="би"?vf(w):w==="бис"?vf(w):w==="бэ"?["бэ","бэам","бэлун"]:w==="мон"?["мон","монам","монун"]:[w];
const rootChecks=["би","бис","бэ","мон","бу"].map(w=>{
 const others=new Set(words.filter(x=>!ownFamily(w).includes(x)).map(fold));
 return {w,splits:[2,3].flatMap(n=>split(fold(w),others,n))};
});
assert(rootChecks.every(r=>r.splits.length===0));
assert([2,3].every(n=>split("бэло",news,n).length>0));
console.log(JSON.stringify({inventory:words.length,retained:retained.length,added:additions.length,priorChecks,reverse,rootChecks,retiredMarkerSplits:[2,3].flatMap(n=>split("бэло",news,n))}));
