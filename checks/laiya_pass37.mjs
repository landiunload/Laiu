// Run from the repository root: node checks/laiya_pass37.mjs
// Checks fixture provenance and annotated binding, not grammatical parsing.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
const corpus=JSON.parse(readFileSync("checks/laiya_relative_fixtures.json","utf8"));
const read=p=>readFileSync(p,"utf8");
const tokens=s=>s.toLowerCase().replace(/[.,?!]/gu,"").trim().split(/\s+/u);
const numbers=new Map([["нэ",0],["кати",1],["кити",2],["коти",3],["оти",4]]);
function inspect(input,labels,knownEnd=false){
 const w=tokens(input),stack=[],frames=[],refs=[];
 for(let i=0;i<w.length;i++){
  if(w[i]==="тэ"){
   const label=labels[frames.length];if(!label)throw Error("missing-frame-annotation");
   const [kind,name]=label.split(":");
   if(kind==="relative"&&name!==w[i-1])throw Error("relative-name-mismatch");
   const f={id:frames.length,kind,name,open:i,close:null};
   frames.push(f);stack.push(f);
  }else if(w[i]==="эт"){
   if(!stack.length)throw Error("unmatched-close");
   stack.pop().close=i;
  }else if(w[i]==="тэр"){
   const depth=numbers.has(w[i+1])?numbers.get(w[++i]):1;
   if(depth===0)throw Error("zero-relative-depth");
   const target=stack.filter(x=>x.kind==="relative").reverse()[depth-1];
   if(!target)throw Error("unbound-relative-reference");
   refs.push({target:target.id,depth});
  }
 }
 if(stack.length&&!knownEnd)throw Error("unclosed-frame");
 const restored=stack.length;
 if(knownEnd)while(stack.length)stack.pop().close=w.length+restored-stack.length-1;
 if(frames.length!==labels.length)throw Error("unused-frame-annotation");
 return {frames,refs,restored};
}
let documented=0,constructed=0,refs=0,frames=0,terminalSaved=0;
const categories={},frameKinds={},roles={};
for(const c of corpus.cases){
 if(c.source){
  assert(read(c.source).toLowerCase().includes(c.text.toLowerCase()),c.id+" source missing");
  documented++;
 }else constructed++;
 const parsed=inspect(c.text,c.frames);
 const expected=c.refs.map(x=>{const [role,id,depth]=x.split(":");roles[role]=(roles[role]||0)+1;return {target:Number(id),depth:Number(depth)};});
 assert.deepEqual(parsed.refs,expected,c.id+" binder mismatch");
 // The annotated role is an independent expected value for the future typed parser.
 // This checker only verifies depth and target under the annotated frame kinds.
 refs+=parsed.refs.length;frames+=parsed.frames.length;
 for(const f of parsed.frames)frameKinds[f.kind]=(frameKinds[f.kind]||0)+1;
 categories[c.category]=(categories[c.category]||0)+1;
 const w=tokens(c.text);let n=0;while(w.at(-1)==="эт"){w.pop();n++;}
 if(n&&c.category==="clause"){
  const short=inspect(w.join(" "),c.frames,true);
  assert.deepEqual(short.frames,parsed.frames);
  assert.deepEqual(short.refs,parsed.refs);
  assert.equal(short.restored,n);
  terminalSaved+=n;
 }
}
let rejected=0;
for(const c of corpus.invalid){
 try{inspect(c.text,c.frames|| (c.text.includes("тэ")?["relative:ир"]:[]),c.knownEnd===true);}
 catch(e){assert.equal(e.message,c.reason,c.text);rejected++;continue;}
 throw Error("negative fixture accepted: "+c.text);
}
assert.equal(documented,21);assert.equal(constructed,4);assert.equal(rejected,5);
console.log(JSON.stringify({documented,constructed,frames,refs,frameKinds,categories,roles,terminalSaved,rejected}));
