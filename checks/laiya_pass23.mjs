// Run from the repository root: node checks/laiya_pass23.mjs
// Reference model for documented degree constructions; not a new grammar.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const extract=n=>[...source.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const adjectives=extract("adjectives"),nouns=extract("nouns");
const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","авэ","умэ","омэ","эмэ"];
const subjects=[...new Set([...persons,...nouns])];
const times=["ло","лэ","лу"],boosts=["ааму","иииу","мии","вио","ооу"];
const superlative=a=>a.replace(/[аэиоу]/,v=>v+v);
const supers=new Map(adjectives.map(a=>[superlative(a),a]));
const sound=w=>w.join("").replace(/(.)\1+/gu,"$1");
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function render(c){
 const head=[c.subject,...(c.negative?["ли"]:[]),"ри",...(c.time==="лэ"?[]:[c.time])];
 let tail=c.kind==="super"?[superlative(c.adjective)]:[...(c.kind==="plain"?[]:[c.kind]),c.adjective];
 if(c.reference)tail.push(...(c.kind==="нал"?[]:[c.kind==="super"?"ин":"эн"]),c.reference);
 return [...head,...tail];
}
function parse(words){
 const w=[...words],subject=w.shift();if(!subjects.includes(subject))return null;
 const negative=w[0]==="ли";if(negative)w.shift();if(w.shift()!=="ри")return null;
 const time=times.includes(w[0])?w.shift():"лэ";
 let kind="plain",adjective=w.shift(),reference="";
 if(supers.has(adjective)){kind="super";adjective=supers.get(adjective);
  if(w.length){if(w.shift()!=="ин")return null;reference=w.shift();if(!reference)return null;}
 }else if(["ув","ов","нал",...boosts].includes(adjective)){
  kind=adjective;adjective=w.shift();
  if(["ув","ов","нал"].includes(kind)){
   if(kind!=="нал"&&w.shift()!=="эн")return null;
   reference=w.shift();if(!reference)return null;
  }
 }
 if(!adjectives.includes(adjective)||w.length||reference&&!subjects.includes(reference))return null;
 return {subject,negative,time,kind,adjective,reference};
}
let checked=0;const collisions=new Map;
const refs=["и","а","умэ","тив","там"];
for(const subject of subjects)for(const negative of [false,true])for(const time of times)for(const adjective of adjectives){
 const variants=[["plain",""],["super",""],...boosts.map(b=>[b,""]),...refs.flatMap(r=>["ув","ов","нал","super"].map(k=>[k,r]))];
 for(const [kind,reference] of variants){
  const c={subject,negative,time,kind,adjective,reference},w=render(c);
  assert(equal(parse(w),c));checked++;
  const k=sound(w);const old=collisions.get(k)||[];old.push(c);collisions.set(k,old);
 }
}
const crossDegree=[...collisions.values()].filter(cs=>new Set(cs.map(c=>c.kind)).size>1);
const ordinaryVsSuper=crossDegree.filter(cs=>cs.some(c=>c.kind==="plain")&&cs.some(c=>c.kind==="super"));
let rejected=0;for(const adjective of adjectives)for(const w of [
 ["и","ри","ув",adjective,"а"],["и","ри","ов",adjective,"ин","а"],["и","ри","нал",adjective,"эн","а"],
 ["и","ри",superlative(adjective),"эн","а"],["и","ри","нал",adjective],["и","ри","ааму",adjective,"эн","а"]
]){assert.equal(parse(w),null);rejected++;}
assert.equal(ordinaryVsSuper.flatMap(cs=>cs.filter(c=>c.kind==="plain")).length,subjects.length*2*3*adjectives.length);
assert.equal(ordinaryVsSuper.length,2736);
assert.equal(checked,subjects.length*2*3*adjectives.length*27);
console.log(JSON.stringify({subjects:subjects.length,adjectives:adjectives.length,checked,rejected,profiles:collisions.size,crossDegree:crossDegree.length,ordinaryVsSuper:ordinaryVsSuper.length,example:ordinaryVsSuper[0].map(render)}));
