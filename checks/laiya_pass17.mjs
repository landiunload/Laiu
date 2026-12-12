// Run from the repository root: node checks/laiya_pass17.mjs
// Enumerate predicate bodies, not the entire Lean preference renderer.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const verbs=[...source.match(/def verbs : List String :=\s*\[([^\]]*)\]/)[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const sound=xs=>xs.join("").replace(/(.)\1+/gu,"$1");
const named=new Map;let simpleCount=0,continuingCount=0;
for(const v of verbs)for(const neg of [[],["ли"]])for(const rep of [[],["ролу"]])for(const phase of [[],["тиа"],["нэо"]])for(const time of [[],["ло"],["лэ"],["лу"]])for(const result of [[],["ка"]]){
 const w=[...neg,...rep,...phase,v,...time,...result],key=sound(w);
 if(!named.has(key))named.set(key,[]);
 named.get(key).push(w.join(" "));simpleCount++;
}
const hits=[];
for(const v of verbs)for(const neg of [[],["ли"]])for(const time of [[],["ло"],["лэ"],["лу"]]){
 const w=[...neg,v,...time,v],h=named.get(sound(w));continuingCount++;
 if(h)hits.push({continuing:w.join(" "),other:h});
}
assert.equal(simpleCount,2880);assert.equal(continuingCount,240);
assert.deepEqual(hits,[{continuing:"ро лу ро",other:["ролу ро"]},{continuing:"ли ро лу ро",other:["ли ролу ро"]}]);
for(const h of hits)assert(!named.has(sound(["тэ",...h.continuing.split(" "),"эт"])));
console.log(JSON.stringify({verbs:verbs.length,simpleCount,continuingCount,hits},null,2));
