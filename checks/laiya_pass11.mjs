// Run from the repository root: node checks/laiya_pass11.mjs
// Structural prototype: no change to the canonical Lean parser.
// An utterance's known end can complete only the unmatched terminal frames.
import assert from 'node:assert/strict';
const open="тэ",close="эт";
const words=s=>s.trim().split(/\s+/);
function depth(tokens){
 let d=0;
 for(const t of tokens){
  if(t===open)d++;
  else if(t===close&&--d<0)return null;
 }
 return d;
}
function restore(tokens){
 const d=depth(tokens);
 return d===null?null:[...tokens,...Array(d).fill(close)];
}
function compact(tokens){
 if(depth(tokens)!==0)return null;
 let end=tokens.length;
 while(end>0&&tokens[end-1]===close)end--;
 return tokens.slice(0,end);
}
const wrap=xs=>[open,...xs,close];
const syll=tokens=>tokens.reduce((n,w)=>n+(w.match(/([аэиоу])\1*/g)||[]).length,0);
// Exhaustive structural strings, not necessarily grammatical Laiu.
let balanced=0,shortened=0,saved=0;
const seen=new Map;
function visit(xs,d,left){
 if(xs.length&&d===0){
  balanced++;
  const short=compact(xs),key=JSON.stringify(short);
  assert.deepEqual(restore(short),xs);
  assert(!seen.has(key)||seen.get(key)===JSON.stringify(xs));
  seen.set(key,JSON.stringify(xs));
  if(short.length<xs.length)shortened++;
  saved+=xs.length-short.length;
 }
 if(!left)return;
 for(const t of ["и","ки",open,close]){
  if(t===close&&!d)continue;
  const next=d+(t===open?1:t===close?-1:0);
  visit([...xs,t],next,left-1);
 }
}
visit([],0,9);
assert.equal(restore(["эт","и"]),null);
const sample=[
 ["I know that you have water","и та тэ а сум ил эт"],
 ["I remember that you love me","и ро тэ а мил и эт"],
 ["I hope you will return","и мэу тэ а роки лу эт"],
 ["I fear you won't return","и нэм тэ а ли роки лу эт"],
 ["I want you to be here","и ми тэ а ри тоу эт"],
 ["I want you to be able to go","и ми тэ а лип ки эт"],
 ["Nested content","и та тэ а ра тэ у ки лу эт эт"],
 ["I know whether he is walking","и та тэ у ки эм эт"],
 ["Do I know that he is walking?","и та тэ у ки эт эм"],
 ["Do I know whether he is walking?","и та тэ у ки эм эт эм"],
 ["Time after the frame","и ми тэ ву на нум эт лу"],
 ["Relative frame, followed by main verb","ир тэ а пи тэр эт ки лу"],
 ["Coordination outside the cause","и ки риа тэ а ки эт на у ки"],
 ["Coordination inside the cause","и ки риа тэ а ки на у ки эт"]
].map(([meaning,s])=>{
 const full=words(s),short=compact(full);
 assert.deepEqual(restore(short),full);
 return {meaning,full:s,short:short.join(" "),before:syll(full),after:syll(short),saved:full.length-short.length};
});
assert.notDeepEqual(compact(words("и та тэ у ки эм эт")),compact(words("и та тэ у ки эт эм")));
assert.notDeepEqual(compact(words("и ки риа тэ а ки эт на у ки")),compact(words("и ки риа тэ а ки на у ки эт")));
assert.deepEqual(compact(words("и ми тэ ву на нум эт лу")),words("и ми тэ ву на нум эт лу"));
// Counterexample to removing an internal closing frame:
// these distinct scopes become identical when internal closure is allowed to disappear.
const inside=words("и ки риа тэ а ки на у ки эт");
const outside=words("и ки риа тэ а ки эт на у ки");
assert.deepEqual(inside.filter(t=>t!==close),outside.filter(t=>t!==close));
console.log(JSON.stringify({balanced,shortened,saved,sample},null,2));
