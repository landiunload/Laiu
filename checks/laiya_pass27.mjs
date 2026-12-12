// Run from the repository root: node checks/laiya_pass27.mjs
// A deliberately small recursive grammar for relative/content frame contrasts.
// Not the production Lean parser. IDs are local to the parsed utterance.
import assert from "node:assert/strict";
const nouns=["ир","иру","тив","ну","ил"],persons=["и","а","у","о"];
const verbs=["пи","мил","рэл","ро","та","ра","мит","мэу","ки","роки","му"];
const contentVerbs=["та","ра","мит","мэу","ро"],motion=["ки","роки"],times=["ло","лэ","лу"];
const questions=["эм","лам","лим"];
const depthWords=["кати","кити","коти","оти"];
function parse(tokens,short=false){
 let i=0,nextId=0;
 const peek=()=>tokens[i],take=()=>tokens[i++];
 const expect=w=>{if(take()!==w)throw Error("expected "+w)};
 function participant(scope){
  const w=take();
  if(w==="тэр"){
   const n=depthWords.includes(peek())?depthWords.indexOf(take())+1:1;
   if(n>scope.length)throw Error("unbound reference");
   return {type:"ref",id:scope[n-1]};
  }
  if(persons.includes(w))return {type:"person",word:w};
  if(!nouns.includes(w))throw Error("expected participant");
  const p={type:"noun",word:w};
  if(peek()==="тэ"){
   take();p.id=nextId++;
   p.relative=clause([p.id,...scope],true);
   expect("эт");
   // The relative clause must actually constrain its own nominal binder.
   if(!mentions(p.relative,p.id))throw Error("unused relative binder");
  }
  return p;
 }
 function mentions(x,id){
  if(x===null||typeof x!=="object")return false;
  if(x.type==="ref"&&x.id===id)return true;
  return Object.values(x).some(v=>mentions(v,id));
 }
 function clause(scope,relative){
  const subject=short&&relative&&(verbs.includes(peek())||peek()==="ли")?
   {type:"ref",id:scope[0]}:participant(scope);
  const negative=peek()==="ли";if(negative)take();
  const verb=take();if(!verbs.includes(verb))throw Error("unknown predicate");
  const time=times.includes(peek())?take():"лэ";
  const result=peek()==="ка";if(result)take();
  let object=null,content=null,role=null,contentQuestion=null;
  if(contentVerbs.includes(verb)&&peek()==="тэ"){
   take();content=clause(scope,false);if(verb==="та"&&questions.includes(peek()))contentQuestion=take();expect("эт");
  }else if(!motion.includes(verb)&&peek()!==undefined&&peek()!=="эт"&&!["ин","куа","эн",...questions].includes(peek())){
   object=participant(scope);
  }
  if(["ин","куа","эн"].includes(peek())){
   const marker=take();role={marker,value:participant(scope)};
  }
  if(verb==="му"&&!object)throw Error("missing transferred object");
  return {subject,negative,verb,time,result,object,content,role,contentQuestion};
 }
 try{const c=clause([],false);const question=questions.includes(peek())?take():null;return i===tokens.length?{clause:c,question}:null}catch{return null}
}
function render(tree,short=false){
 function participant(p,scope){
  if(!p)return [];
  if(p.type==="ref"){
   const depth=scope.indexOf(p.id);if(depth<0)throw Error("unbound");
   return ["тэр",...(depth===0?[]:[depthWords[depth]])];
  }
  return [p.word,...(p.relative?["тэ",...clause(p.relative,[p.id,...scope],true),"эт"]:[])];
 }
 function clause(c,scope,relative){
  const omit=short&&relative&&c.subject.type==="ref"&&c.subject.id===scope[0];
  return [...(omit?[]:participant(c.subject,scope)),...(c.negative?["ли"]:[]),c.verb,...(c.time==="лэ"?[]:[c.time]),...(c.result?["ка"]:[]),
    ...participant(c.object,scope),...(c.content?["тэ",...clause(c.content,scope,false),...(c.contentQuestion?[c.contentQuestion]:[]),"эт"]:[]),...(c.role?[c.role.marker,...participant(c.role.value,scope)]:[])];
 }
 return [...clause(tree.clause,[],false),...(tree.question?[tree.question]:[])];
}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);

// Only complete missing closing tokens at a known end of the utterance.
function finish(words){
 let depth=0;for(const w of words){if(w==="тэ")depth++;if(w==="эт"&&--depth<0)return null;}
 return [...words,...Array(depth).fill("эт")];
}
function readFinished(w,knownEnd=true){if(!knownEnd)return parse(w,true);const full=finish(w);return full?parse(full,true):null}
function terminal(w){let i=w.length;while(i>0&&w[i-1]==="эт")i--;return w.slice(0,i)}
const syll=w=>w.reduce((s,t)=>s+(t.match(/([аэиоу])\1*/g)||[]).length,0);
let checked=0,closures=0,shortened=0,wordsSaved=0,syllSaved=0,nonterminalRejected=0;
const canonical=new Map,shortIndex=new Map;
function check(w){
 const tree=parse(w);assert(tree,w.join(" "));
 assert(eq(render(tree),w));
 const short=terminal(render(tree,true));assert(eq(readFinished(short),tree),short.join(" "));
 const k=short.join(" "),v=shortIndex.get(k);assert(!v||eq(v,tree),"ambiguous shortened tree");
 shortIndex.set(k,tree);canonical.set(w.join(" "),tree);
 checked++;
 if(short.length<w.length){shortened++;wordsSaved+=w.length-short.length;syllSaved+=syll(w)-syll(short);}
 const relativeShort=render(tree,true);closures+=relativeShort.length-short.length;
 // An incomplete frame must not be accepted without a confirmed end.
 if(relativeShort.length!==short.length){assert.equal(readFinished(short,false),null);nonterminalRejected++;}
}
for(const speaker of ["и","а"])for(const person of ["ир","иру"])for(const verb of ["пи","мил","рэл","ро"])for(const obj of ["ну","ил","а"])for(const time of ["","ло","лу"])for(const neg of [[],["ли"]]){
 const rel=[person,"тэ","тэр",...neg,verb,...(time?[time]:[]),obj,"эт"];
 const proposition=["а","пи",...rel];
 for(const inner of [null,...questions])for(const outer of [null,...questions]){
  check([speaker,"та","тэ",...proposition,...(inner?[inner]:[]),"эт",...(outer?[outer]:[])]);
 }
}
// Test exactly the documented scope distinction, now with a relative clause.
const q1="и та тэ а пи ир тэ пи ну эт эм".split(" ");
const q2="и та тэ а пи ир тэ пи ну эт эт эм".split(" ");
const q3="и та тэ а пи ир тэ пи ну эт эм эт эм".split(" ");
const a=readFinished(q1),b=readFinished(q2),c=readFinished(q3);
assert(a&&b&&c);assert.equal(a.clause.contentQuestion,"эм");assert.equal(a.question,null);
assert.equal(b.clause.contentQuestion,null);assert.equal(b.question,"эм");
assert.equal(c.clause.contentQuestion,"эм");assert.equal(c.question,"эм");
assert(!eq(a,b)&&!eq(b,c)&&!eq(a,c));
const invalid=[
 "и та тэ а пи ир тэ пи ну эм", // inner question inside relative frame is unsupported
 "и та тэ а пи ир тэ пи ну эт эт эт", // extra closer
 "и та тэ а пи ир тэ пи ну эт эм эт эм эт", // extra closer
 "и та тэ а пи ир тэ пи ну эт эм эм", // two markers inside one content frame
 "и та тэ а пи ир тэ а пи ну эт" // no own relative referent
];
for(const x of invalid)assert.equal(readFinished(x.split(" ")),null,x);
assert.equal(checked,4608);
console.log(JSON.stringify({checked,unique:shortIndex.size,shortened,closures,wordsSaved,syllSaved,nonterminalRejected,invalid:invalid.length,scope:[a,b,c].map(x=>({inner:x.clause.contentQuestion,outer:x.question}))}));
