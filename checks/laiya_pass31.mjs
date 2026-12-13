// Shared-context contrast test for the author-approved perception roots.
// This finite lexical model is not a grammatical or acoustic decoder.
import assert from "node:assert/strict";
import {inv, vs, suffix} from "./laiya_inventory.mjs";

const approved=["би","бис"];
const family=root=>[root,...suffix.flatMap(s=>[root+s,root+s+"ам"])];
const old=new Set(inv.map(word=>word.replace(/(.)\1+/gu,"$1")));
const added=approved.flatMap(family);
const sound=words=>words.join("").replace(/(.)\1+/gu,"$1");

assert.equal(added.length,26);
assert.equal(new Set(added.map(word=>sound([word]))).size,26);
assert(added.every(word=>!old.has(sound([word]))));
assert.equal(new Set([...inv,...added]).size,813);

const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ"];
const objects=["",...persons,"ил","ну","ир","ур","урам","тив"];
const times=["","ло","лэ","лу"];
const records=[];
for(const subject of persons)for(const verb of [...vs,...approved])for(const time of times)for(const negative of [false,true])for(const object of objects){
  if(subject===object)continue;
  records.push({subject,verb,time,negative,object,words:[subject,...(negative?["ли"]:[]),verb,...(time?[time]:[]),...(object?[object]:[])]});
}
assert.equal(records.length,63232);
const perception=records.filter(record=>approved.includes(record.verb));
assert.equal(perception.length,3952);

function audit(profile){
  const index=new Map;
  for(const record of records){
    const key=profile(record.words);
    if(!index.has(key))index.set(key,[]);
    index.get(key).push(record);
  }
  const cross=perception.filter(record=>index.get(profile(record.words)).some(other=>other.verb!==record.verb));
  return {count:cross.length,examples:cross.slice(0,3).map(record=>({
    words:record.words,
    others:index.get(profile(record.words)).filter(other=>other.verb!==record.verb).map(other=>other.words)
  }))};
}

const exact=audit(words=>words.join(" "));
const joined=audit(words=>words.join(""));
const merged=audit(sound);
// Simulate lost final /s/ and /b/ devoicing; these are predictions, not listener data.
const lostS=audit(words=>sound(words.map(word=>word==="бис"?"би":word)));
const devoiced=audit(words=>sound(words.map(word=>word.replaceAll("б","п"))));

assert.equal(exact.count,0);
assert.equal(joined.count,0);
assert.equal(merged.count,0);
assert.equal(lostS.count,perception.length);
assert.equal(devoiced.count,perception.filter(record=>record.verb==="би").length);

const dialogue=[
  ["а бис и эм","Ты слушаешь меня?"],
  ["ла","Да."],
  ["бис и эм","Ты слушаешь меня? (при известном адресате)"],
  ["и бис а на ли би а","Я слушаю тебя, но не слышу тебя."],
  ["и би а на ли тим а","Я слышу тебя, но не понимаю тебя."]
];

console.log(JSON.stringify({forms:added,records:records.length,perception:perception.length,
  exact,joined,merged,lostS,devoiced,dialogue}));
