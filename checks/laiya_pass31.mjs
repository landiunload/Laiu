// Run from the repository root: node checks/laiya_pass31.mjs
// Test shared-context contrasts for the approved perception roots.
// Finite lexical model, not an actual grammatical or acoustic decoder.
import assert from "node:assert/strict";
import {inv, vs, suffix} from "./laiya_inventory.mjs";
const approved=["би","бис"],family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const old=new Set(inv.map(w=>w.replace(/(.)\1+/gu,"$1")));
const add=approved.flatMap(family);
const sound=w=>w.join("").replace(/(.)\1+/gu,"$1");
assert.equal(add.length,26);assert.equal(new Set(add.map(w=>sound([w]))).size,26);
assert(add.every(w=>!old.has(sound([w]))));
assert.equal(new Set([...inv,...add]).size,813);
const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ"];
const objects=["",...persons,"ил","ну","ир","ур","урам","тив"];
const times=["","ло","лэ","лу"];
const records=[];
for(const subject of persons)for(const verb of [...vs,...approved])for(const time of times)for(const negative of [false,true])for(const object of objects){
 if(subject===object)continue;
 records.push({subject,verb,time,negative,object,words:[subject,...(negative?["ли"]:[]),verb,...(time?[time]:[]),...(object?[object]:[])]});
}
const perception=records.filter(r=>approved.includes(r.verb));
function audit(profile){
 const index=new Map;for(const r of records){const k=profile(r.words);if(!index.has(k))index.set(k,[]);index.get(k).push(r);}
 const cross=perception.filter(r=>index.get(profile(r.words)).some(x=>x.verb!==r.verb));
 return {count:cross.length,examples:cross.slice(0,3).map(r=>({words:r.words,others:index.get(profile(r.words)).filter(x=>x.verb!==r.verb).map(x=>x.words)}))};
}
const exact=audit(w=>w.join(" ")),joined=audit(w=>w.join("")),merged=audit(sound);
// Explicitly simulate one consonant lost, not a measured auditory process.
const lostS=audit(w=>sound(w.map(t=>t==="бис"?"би":t)));
const devoiced=audit(w=>sound(w.map(t=>t.replaceAll("б","п"))));
assert.equal(exact.count,0);assert.equal(joined.count,0);assert.equal(merged.count,0);
assert.equal(lostS.count,perception.length);
assert.equal(devoiced.count,perception.filter(r=>r.verb==="би").length);
const dialogue=[
 ["бис эм","Слушаешь?"],
 ["ла","Да."],
 ["би и эм","Слышишь меня?"],
 ["ли","Нет."],
 ["и бис а на ли би а","Я слушаю тебя, но не слышу тебя (буквально: и не слышу)."],
 ["и би а на ли тим а","Я слышу тебя, но не понимаю тебя (буквально: и не понимаю)."]
];
console.log(JSON.stringify({forms:add,records:records.length,perception:perception.length,exact,joined,merged,lostS,devoiced,dialogue}));
