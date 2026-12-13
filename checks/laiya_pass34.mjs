// Run from the repository root: node checks/laiya_pass34.mjs
// Joint pre-integration regression on the base used in the Laiya lab.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { inv, vs, suffix, roots } from "./laiya_inventory.mjs";
const verbs=["би","бис"],nouns=["бэ","мон"];
const vf=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const nf=n=>[n,n+"ам",n+(/[аэиоу]/.test(n.at(-1))?"л":"")+"ун"];
const families=[...verbs.map(vf),...nouns.map(nf)],added=families.flat();
const collapse=w=>w.replace(/(.)\1+/gu,"$1"),vowelLength=w=>w.replace(/([аэиоу])\1+/gu,"$1");
const old=new Set(inv.map(collapse)),all=new Set([...inv,...added].map(collapse));
const shape=w=>{let r=w.split(/[аэиоу]/);return [...w].every(c=>"аэиоупбтквсмнрл".includes(c))&&r.length>1&&r[0].length<=1&&r.at(-1).length<=1&&r.slice(1,-1).every(x=>x.length<=2)&&!/(.)\1{3}/u.test(w)};
const source=readFileSync("Lean/Laiu/Phonology.lean","utf8");
const avoided=new Set([...source.split("def avoidedProfiles : List String :=")[1].split("/--")[0].matchAll(/"([^"]+)"/g)].map(x=>x[1]));
assert.equal(avoided.size,16);
assert.equal(added.length,32);assert.equal(new Set(added.map(collapse)).size,32);
assert(added.every(w=>shape(w)&&!old.has(collapse(w))&&!avoided.has(vowelLength(w))));
assert.equal(new Set([...inv,...added]).size,819);
function splits(w,set){
 const result=new Set;
 for(let i=1;i<=w.length;i++)for(const j of [i,i-1]){
  const a=w.slice(0,i),b=w.slice(j);
  if(a&&b&&set.has(a)&&set.has(b)&&collapse(a+b)===w)result.add(a+" "+b);
 }
 return [...result];
}
const delta=[];
for(const r of roots){
 const w=collapse(r),before=new Set(splits(w,old)),after=splits(w,all).filter(x=>!before.has(x));
 if(after.length)delta.push({root:r,newSplits:after});
}
const newRootSplits=families.map(f=>{
 const set=new Set([...inv,...added.filter(w=>!f.includes(w))].map(collapse));
 return {root:f[0],splits:splits(collapse(f[0]),set)};
});
assert(newRootSplits.every(x=>x.splits.length===0));
const roles=[...vs,...verbs].flatMap(v=>[v+"эвэ",v+"эвэам"]);
const non=new Set([...inv,...added].filter(w=>!roles.includes(w)).map(collapse));
function matches(s,n){if(n===1)return non.has(s);for(let i=1;i<=s.length;i++)for(const j of [i,i-1]){
 const a=s.slice(0,i),b=s.slice(j);if(a&&b&&non.has(a)&&collapse(a+b)===s&&matches(b,n-1))return true;
 }return false;}
let pairs=0;for(const r of roles){
 assert(![1,2,3].some(n=>matches(collapse(r),n)),r);
 for(const o of non)for(const seq of [[r,o],[o,r]]){assert(!matches(collapse(seq.join("")),2),seq.join(" "));pairs++;}
}
const affection=[...nouns.map(n=>nf(n)[2])];
assert(affection.every(w=>!old.has(collapse(w))));
console.log(JSON.stringify({base:inv.length,added:added.length,projected:new Set([...inv,...added]).size,newRootSplits,delta,roles:roles.length,pairs,avoided:avoided.size,affection}));

// Regression for an existing restriction marker, not a proof of grammatical ambiguity.
const marker="бэло",set=new Set([...all].filter(w=>w!==marker));
const parts=[...set].filter(w=>w.length<=marker.length&&marker.includes(w));const three=[];
for(const a of parts)for(const b of parts)for(const c of parts)if(collapse(a+b+c)===marker)three.push([a,b,c]);
assert.equal(three.length,4);
assert(delta.some(x=>x.root===marker&&x.newSplits.includes("бэ ло")));
console.log(JSON.stringify({restrictionThree:three}));
