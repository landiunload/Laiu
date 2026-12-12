// Run from the repository root: node checks/laiya_pass25.mjs
// Restricted relative-frame body model. No new canonical omission rule.
import assert from "node:assert/strict";
const pronouns=["и","а","у"],nouns=["ну","ил"],depthWords=["кати","кити","коти"];
const motion=["ки","роки"],transitive=["пи","мил","рэл","ро"],verbs=[...motion,...transitive];
const times=["ло","лэ","лу"],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ref=d=>({depth:d}),isRef=x=>typeof x==="object"&&x!==null;
const spell=x=>x===null?[]:isRef(x)?["тэр",...(x.depth===1?[]:[depthWords[x.depth-1]])]:[x];
function readParticipant(w,depth,subject){
 if(w[0]==="тэр"){
  w.shift();let d=1;if(depthWords.includes(w[0]))d=depthWords.indexOf(w.shift())+1;
  return d<=depth?ref(d):undefined;
 }
 if((subject?pronouns:[...pronouns,...nouns]).includes(w[0]))return w.shift();
 return undefined;
}
function valid(c,depth){
 if(!verbs.includes(c.verb)||!times.includes(c.time))return false;
 if(motion.includes(c.verb)&&c.object!==null)return false;
 if(eq(c.subject,c.object))return false;
 const participants=[c.subject,c.object];
 if(participants.some(x=>isRef(x)&&!(x.depth>=1&&x.depth<=depth)))return false;
 return participants.some(x=>isRef(x)&&x.depth===1);
}
function render(c,short=false){
 return [...(short&&eq(c.subject,ref(1))?[]:spell(c.subject)),...(c.negative?["ли"]:[]),c.verb,...(c.time==="лэ"?[]:[c.time]),...spell(c.object)];
}
function parse(context,words){
 const w=[...words];if(context.kind!=="relative"||context.depth<1)return null;
 let subject=readParticipant(w,context.depth,true);
 // Only a missing initial subject, not a missing object or a deeper reference.
 if(subject===undefined){if(w[0]!=="ли"&&!verbs.includes(w[0]))return null;subject=ref(1)}
 const negative=w[0]==="ли";if(negative)w.shift();
 const verb=w.shift(),time=times.includes(w[0])?w.shift():"лэ";
 let object=null;
 if(w.length){object=readParticipant(w,context.depth,false);if(object===undefined)return null;}
 const c={subject,negative,verb,time,object};
 return !w.length&&valid(c,context.depth)?c:null;
}
const syll=w=>w.reduce((s,t)=>s+(t.match(/([аэиоу])\1*/g)||[]).length,0);
const sound=w=>w.join("").replace(/(.)\1+/gu,"$1");
let checked=0,shortened=0,saved=0,blocked=0,profileCollisions=0;const collisionExamples=[];
for(let depth=1;depth<=3;depth++){
 const ctx={kind:"relative",depth},refs=Array.from({length:depth},(_,i)=>ref(i+1));
 const profiles=new Map;
 for(const subject of [...pronouns,...refs])for(const verb of verbs)for(const negative of [false,true])for(const time of times)for(const object of [null,...pronouns,...nouns,...refs]){
  const c={subject,negative,verb,time,object};if(!valid(c,depth))continue;
  const full=render(c),short=render(c,true);
  assert(eq(parse(ctx,full),c));assert(eq(parse(ctx,short),c));checked++;
  if(short.length<full.length){shortened++;saved+=syll(full)-syll(short);}
  for(const other of [{kind:"content",depth},{kind:"independent",depth:0}]){
   assert.equal(parse(other,short),null);blocked++;
  }
  const k=sound(short),old=profiles.get(k);
  if(old&&!eq(old,c)){profileCollisions++;if(collisionExamples.length<8)collisionExamples.push([render(old,true).join(' '),short.join(' ')]);}else profiles.set(k,c);
 }
}
// Nearest versus outer reference; no recovery of missing object.
const ctx={kind:"relative",depth:2};
const good=[
 ["пи","ло","ну"],["а","пи","ло","тэр"],["пи","тэр","кити"],["тэр","кити","пи","тэр"]
];
for(const w of good)assert(parse(ctx,w));
const bad=[["а","пи"],["а","пи","ну"],["тэр","кити","пи"],["тэр","коти","пи","тэр"],["тэр","нэ","пи"],["ки","тэр"],["а","пи","тэр","кити"]];
for(const w of bad)assert.equal(parse(ctx,w),null);
assert.equal(checked,828);assert.equal(shortened,540);assert.equal(blocked,1656);
assert.equal(profileCollisions,42);
console.log(JSON.stringify({checked,shortened,saved,blocked,profileCollisions,collisionExamples,negativeCases:bad.length,examples:good.map(w=>({short:w.join(" "),expanded:render(parse(ctx,w)).join(" ")}))}));
