// Run from the repository root: node checks/laiya_pass29.mjs
// Author-approved би, preintegration audit, not the actual Lean parser.
import assert from "node:assert/strict";
import {inv, vs, suffix} from "./laiya_inventory.mjs";
const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ"];
const objects=["","и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ","ил","ну","ир","ур","урам","тив"];
const times=["","ло","лэ","лу"],negatives=[false,true];
const sound=w=>w.join("").replace(/(.)\1+/gu,"$1");
const raw=w=>w.join("");
const family=["би",...suffix.flatMap(s=>["би"+s,"би"+s+"ам"])];
const oldProfiles=new Set(inv.map(w=>sound([w])));
assert.equal(new Set(family.map(w=>sound([w]))).size,13);
assert(family.every(w=>!oldProfiles.has(sound([w]))));
function render(subject,verb,time,negative,object){
 return [subject,...(negative?["ли"]:[]),verb,...(time?[time]:[]),...(object?[object]:[])];
}
const records=[];
for(const subject of persons)for(const verb of [...vs,"би"])for(const time of times)for(const negative of negatives)for(const object of objects){
 // Deliberately broad lexical screening: not a claim that every verb takes every object.
 if(subject===object)continue;
 records.push({subject,verb,time,negative,object,words:render(subject,verb,time,negative,object)});
}
assert.equal(records.length,61256);
const key=r=>JSON.stringify([r.subject,r.verb,r.time==="лэ"?"":r.time,r.negative,r.object]);
const index=(profile)=>{const map=new Map;
 for(const r of records){const k=profile(r.words);if(!map.has(k))map.set(k,[]);map.get(k).push(r);}
 return map;
};
const exactIndex=index(w=>w.join(" ")),rawIndex=index(raw),soundIndex=index(sound);
const hearing=records.filter(r=>r.verb==="би");
assert.equal(hearing.length,1976);
function contrasts(map,profile){
 const cross=[],internal=[];
 for(const h of hearing){
  const bucket=map.get(profile(h.words));
  if(bucket.some(r=>r.verb!=="би"))cross.push({hearing:h.words,other:bucket.filter(r=>r.verb!=="би").map(r=>r.words)});
  if(bucket.some(r=>r.verb==="би"&&key(r)!==key(h)))internal.push({hearing:h.words,other:bucket.filter(r=>r.verb==="би"&&key(r)!==key(h)).map(r=>r.words)});
 }
 return {cross:cross.length,internal:internal.length,crossExamples:cross.slice(0,8),internalExamples:internal.slice(0,8)};
}
const exact=contrasts(exactIndex,w=>w.join(" ")),joined=contrasts(rawIndex,raw),merged=contrasts(soundIndex,sound);
assert.equal(exact.cross,0);assert.equal(exact.internal,0);
assert.equal(joined.cross,0);assert.equal(joined.internal,0);
assert.equal(merged.cross,0);
// Known model-only ambiguity when length and word boundaries are both discarded.
assert.equal(merged.internal,192);
const bToP=w=>sound(w.map(t=>t.replaceAll("б","п")));
const devoiced=index(bToP);
const pairs=hearing.filter(h=>devoiced.get(bToP(h.words)).some(r=>r.verb==="пи"&&r.subject===h.subject&&r.time===h.time&&r.negative===h.negative&&r.object===h.object));
assert.equal(pairs.length,hearing.length);
const example=["и","би","а"],seeing=["и","пи","а"];
assert(sound(example)!==sound(seeing));assert.equal(bToP(example),bToP(seeing));
console.log(JSON.stringify({family,records:records.length,hearing:hearing.length,exact,joined,merged,voicingPairs:pairs.length}));
