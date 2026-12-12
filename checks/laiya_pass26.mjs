// Run from the repository root: node checks/laiya_pass26.mjs
// A deliberately small recursive grammar for relative/content frame contrasts.
// Not the production Lean parser. IDs are local to the parsed utterance.
import assert from "node:assert/strict";
const nouns=["ир","иру","тив","ну","ил"],persons=["и","а","у","о"];
const verbs=["пи","мил","рэл","ро","та","ра","мит","мэу","ки","роки","му"];
const contentVerbs=["та","ра","мит","мэу","ро"],motion=["ки","роки"],times=["ло","лэ","лу"];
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
  let object=null,content=null,role=null;
  if(contentVerbs.includes(verb)&&peek()==="тэ"){
   take();content=clause(scope,false);expect("эт");
  }else if(!motion.includes(verb)&&peek()!==undefined&&peek()!=="эт"&&!["ин","куа","эн"].includes(peek())){
   object=participant(scope);
  }
  if(["ин","куа","эн"].includes(peek())){
   const marker=take();role={marker,value:participant(scope)};
  }
  if(verb==="му"&&!object)throw Error("missing transferred object");
  return {subject,negative,verb,time,result,object,content,role};
 }
 try{const c=clause([],false);return i===tokens.length?c:null}catch{return null}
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
    ...participant(c.object,scope),...(c.content?["тэ",...clause(c.content,scope,false),"эт"]:[]),...(c.role?[c.role.marker,...participant(c.role.value,scope)]:[])];
 }
 return clause(tree,[],false);
}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const examples=[
 "ир тэ тэр пи ло ну эт ки лу",
 "ир тэ а пи ло тэр эт ки лу",
 "тив тэ и ки ло ин тэр эт ри", // replaced below with supported outer predicate
 "тив тэ и ки ло ка куа тэр эт ки",
 "ир тэ и му ил куа тэр эт ки",
 "и пи ир тэ тэр пи иру тэ тэр мил тэр кити эт эт",
 "и пи ир тэ тэр та тэ а мил тэр эт эт",
 "и пи ир тэ тэр та тэ а пи иру тэ тэр мил тэр кити эт эт эт",
 "и та тэ а пи ир тэ тэр мил и эт эт",
 "и пи ир тэ тэр ро тэ а пи тэр эт эт"
];
examples[2]="и пи тив тэ и ки ло ин тэр эт";
examples[3]="и пи тив тэ и ки ло ка куа тэр эт";
const verified=[];
for(const sentence of examples){
 const full=sentence.split(" "),tree=parse(full);assert(tree,sentence);
 assert(eq(render(tree),full));const short=render(tree,true);
 assert(eq(parse(short,true),tree),short.join(" "));
 verified.push({full:sentence,short:short.join(" "),saved:full.length-short.length});
}
const invalid=[
 "и та тэ пи ну эт",
 "и пи ир тэ тэр та тэ мил тэр эт эт",
 "и пи ир тэ тэр та тэ а мил тэр кити эт эт",
 "и пи ир тэ а пи ну эт",
 "и пи ир тэ тэр пи иру тэ тэр мил тэр коти эт эт",
 "и пи ир тэ тэр пи ну",
 "и пи ир тэ тэр пи ну эт эт",
 "тэр пи ну"
];
for(const sentence of invalid)assert.equal(parse(sentence.split(" "),true),null,sentence);
// The same visible word 'ир' may label two different binders.
const nested=parse("и пи ир тэ тэр пи ир тэ тэр мил тэр кити эт эт".split(" "));
assert(nested);const outer=nested.object,inner=outer.relative.object;
assert.equal(inner.relative.subject.id,inner.id);
assert.equal(inner.relative.object.id,outer.id);
assert(outer.id!==inner.id);
assert(eq(parse(render(nested,true),true),nested));
console.log(JSON.stringify({examples:verified,invalid:invalid.length,distinctBinders:true,saved:verified.reduce((s,x)=>s+x.saved,0)}));
