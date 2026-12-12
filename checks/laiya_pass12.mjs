// Run from the repository root: node checks/laiya_pass12.mjs
// Restricted structural prototype, NOT the current Laiu grammar or Lean parser.
// Flat same-level coordination with independent clause clocks.
import assert from 'node:assert/strict';
const persons=["и","а","у"],verbs=["ки","роки","мил","рэл"],times=["ло","лэ","лу"],connectors=["на","эу","эла"];
const objects={ки:[""],роки:[""],мил:["ну","а","и"],рэл:["ну","а","и"]};
const token=s=>s.split(" ").filter(Boolean);
const normalTime=t=>t||"лэ";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function renderClause(c,previous,share){
 return [...(share&&previous?.subject===c.subject?[]:[c.subject]),...(c.negative?["ли"]:[]),c.verb,...(c.time==="лэ"?[]:[c.time]),...(c.object?[c.object]:[])];
}
function render(chain,connector,share=false){
 return chain.flatMap((c,i)=>[...(i?[connector]:[]),...renderClause(c,chain[i-1],share)]);
}
function readClause(xs,previous){
 let rest=[...xs];
 const subject=persons.includes(rest[0])?rest.shift():previous?.subject;
 if(!subject)return null;
 const negative=rest[0]==="ли";if(negative)rest.shift();
 const verb=rest.shift();if(!verbs.includes(verb))return null;
 const time=normalTime(times.includes(rest[0])?rest.shift():"");
 const object=rest.join(" ");
 if(!objects[verb].includes(object))return null;
 // Ordinary independent pronominal object is not a reflexive.
 if(object===subject)return null;
 return {subject,negative,verb,time,object};
}
function parse(xs,connector){
 if(!connectors.includes(connector))return null;
 const chunks=[[]];
 for(const x of xs){if(x===connector)chunks.push([]);else if(connectors.includes(x))return null;else chunks.at(-1).push(x)}
 if(chunks.length<2)return null;
 const chain=[];
 for(const chunk of chunks){const c=readClause(chunk,chain.at(-1));if(!c)return null;chain.push(c)}
 return chain;
}
const clauses=[];
for(const subject of persons)for(const negative of [false,true])for(const verb of verbs)for(const time of times)for(const object of objects[verb])if(subject!==object)clauses.push({subject,negative,verb,time,object});
const syll=xs=>xs.reduce((n,w)=>n+(w.match(/([аэиоу])\1*/g)||[]).length,0);
const statistics={pairs:0,shortened:0,saved:0,triples:0,triplesShortened:0,triplesSaved:0};
for(const connector of connectors){
 const seen=new Map;
 for(const a of clauses)for(const b of clauses){
  const chain=[a,b],full=render(chain,connector),short=render(chain,connector,true);
  assert.deepEqual(parse(full,connector),chain);assert.deepEqual(parse(short,connector),chain);
  const k=short.join(" ");assert(!seen.has(k)||seen.get(k)===JSON.stringify(chain));seen.set(k,JSON.stringify(chain));
  statistics.pairs++;if(short.length<full.length)statistics.shortened++;statistics.saved+=syll(full)-syll(short);
 }
 // 18 representative clauses spanning the 3 subjects, 3 times, 2 polarities, 2 verbs.
 const subset=clauses.filter(c=>c.verb==="ки"||c.verb==="роки").filter(c=>c.negative===(c.verb==="роки"));
 assert.equal(subset.length,18);
 for(const a of subset)for(const b of subset)for(const c of subset){
  const chain=[a,b,c],full=render(chain,connector),short=render(chain,connector,true);
  assert.deepEqual(parse(short,connector),chain);
  statistics.triples++;if(short.length<full.length)statistics.triplesShortened++;statistics.triplesSaved+=syll(full)-syll(short);
 }
}
assert.equal(clauses.length,120);
assert.equal(statistics.pairs,43200);
assert.equal(statistics.shortened,14400);
assert.equal(statistics.triples,17496);
assert.equal(statistics.triplesShortened,9720);
assert.deepEqual(parse(token("и ки ло на роки"),"на").map(c=>c.time),["ло","лэ"]);
assert.deepEqual(parse(token("и ки ло на роки ло"),"на").map(c=>c.time),["ло","ло"]);
assert.deepEqual(parse(token("и мил а на а мил и"),"на").map(c=>c.subject),["и","а"]);
assert.equal(parse(token("и мил а на мил и"),"на"),null);
for(const invalid of ["ки на роки","и ки на","и ки на тэ а роки эт","и ки на роки эу ки","и мил на рэл а","и ми ки на роки"])assert.equal(parse(token(invalid),"на"),null);
const sample=[
 ["I love you and trust you","и мил а на и рэл а"],
 ["I love you and you love me","и мил а на а мил и"],
 ["I walked and am returning","и ки ло на и роки"],
 ["I walked and returned","и ки ло на и роки ло"],
 ["I'll go and return","и ки лу на и роки лу"],
 ["Either I walk or I return, not both","и ки эла и роки"]
].map(([meaning,s])=>{
 const full=token(s),connector=full.find(w=>connectors.includes(w)),chain=parse(full,connector);
 assert(chain);const short=render(chain,connector,true);
 return {meaning,full:s,short:short.join(" "),before:syll(full),after:syll(short)};
});
console.log(JSON.stringify({clauses:clauses.length,statistics,sample},null,2));
