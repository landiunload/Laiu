// Run from the repository root: node checks/laiya_pass05.mjs
// Exploratory sound-chain model, not a Lean parser or a listening experiment.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const morph=readFileSync('Lean/Laiu/Morphology.lean','utf8');
const extract=n=>[...morph.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
const verbs=extract("verbs"),ns=extract("nouns"),adjs=extract("adjectives"),suffix=["ри","ур","ас","ив","ум","эвэ"];
const nouns=[...new Set([...ns,...ns.map(n=>n+"ам"),...verbs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...adjs.flatMap(a=>[a+"ал",a+"алам"])])];
const eligible=verbs.filter(v=>!["ки","роки","ру","но","мут","ми","лип","тал","тил","мэру"].includes(v));
const squash=s=>s.replace(/(.)\1+/gu,"$1"),vSquash=s=>s.replace(/([аэиоу])\1+/gu,"$1");
const modes={raw:ws=>ws.join(""),vowels:ws=>vSquash(ws.join("")),all:ws=>squash(ws.join("")),restart:ws=>ws.reduce((a,w,i)=>a+(i&&"аэиоу".includes(w[0])&&ws[i-1].at(-1)===w[0]?"|":"")+squash(w),""),boundary:ws=>ws.map(squash).join("|")};
const results=[];
for(const [mode,profile] of Object.entries(modes)){
 const index=new Map; for(const n of nouns){const k=profile([n]);if(!index.has(k))index.set(k,[]);index.get(k).push(n)}
 const lookup=words=>index.get(profile(words))||[];
 const collisions=[];
 let selected={bare:0,frame:0,unresolved:0};
 for(const v of eligible)for(const o of nouns){
  const bare=[v,o],frame=["тэ",v,o,"эт"];
  // No standalone ас is ever inserted; the instrumental suffix remains.
  if(!lookup(bare).length){selected.bare++;continue}
  if(!lookup(frame).length)selected.frame++;else selected.unresolved++;
  for(const n of lookup(bare))collisions.push({v,o,n,frameConflicts:lookup(frame),markedConflicts:lookup([v,"ас",o])});
 }
 results.push({mode,collisions:collisions.length,ur:collisions.filter(x=>["ур","урам"].includes(x.o)).length,frameConflicts:collisions.filter(x=>x.frameConflicts.length).length,markedConflicts:collisions.filter(x=>x.markedConflicts.length).length,selected,examples:collisions});
}
assert.equal(nouns.length,362);
assert.equal(eligible.length,14);
assert.deepEqual(results.slice(0,3).map(x=>x.collisions),[30,39,55]);
assert.equal(results[2].markedConflicts,3);
assert(results.every(x=>x.frameConflicts===0&&x.selected.unresolved===0));
assert.equal(results[0].ur,28);
console.log(JSON.stringify({nouns:nouns.length,eligible,results},null,2));
