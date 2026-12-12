// Run from the repository root: node checks/laiya_pass24.mjs
// A proposed common comparison-reference construction, NOT current grammar.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const adjs=[...source.match(/def adjectives : List String :=\s*\[([^\]]*)\]/)[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const subjects=["и","а","у","о","э"], refs=["и","а","у","там","тив"];
const times=["ло","лэ","лу"], connectors=["на","эу","эла"];
const props=adjs.flatMap(adjective=>["ув","ов"].map(degree=>({degree,adjective})));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const timeWords=t=>t==="лэ"?[]:[t];
const join=(xs,sep)=>xs.flatMap((x,i)=>i?[sep,...x]:x);
function baseline(c){
 return [c.subject,"тэ",...join(c.members.map((p,i)=>["ри",...(i===0?timeWords(c.time):[]),p.degree,p.adjective,"эн",c.reference]),c.connector),"эт"];
}
function render(c){
 return [c.subject,"ри",...timeWords(c.time),"тэ",...join(c.members.map(p=>[p.degree,p.adjective]),c.connector),"эт","эн",c.reference];
}
function parse(words){
 const w=[...words],subject=w.shift();
 if(!subjects.includes(subject)||w.shift()!=="ри")return null;
 const time=times.includes(w[0])?w.shift():"лэ";
 if(w.shift()!=="тэ")return null;
 const members=[];let connector;
 for(;;){
  const degree=w.shift(),adjective=w.shift();
  if(!["ув","ов"].includes(degree)||!adjs.includes(adjective))return null;
  members.push({degree,adjective});
  const sep=w.shift();
  if(sep==="эт")break;
  if(!connectors.includes(sep)||connector&&sep!==connector)return null;
  connector=sep;
 }
 if(members.length<2||w.shift()!=="эн")return null;
 const reference=w.shift();
 if(!refs.includes(reference)||w.length)return null;
 return {subject,time,connector,members,reference};
}
const syll=w=>w.reduce((s,t)=>s+(t.match(/([аэиоу])\1*/g)||[]).length,0);
const sound=w=>w.join("").replace(/(.)\1+/gu,"$1");
const evalConnector=(c,b)=>c==="на"?b.every(Boolean):c==="эу"?b.some(Boolean):b.filter(Boolean).length===1;
let checked=0,pairs=0,triples=0,savedWords=0,savedSyllables=0,truthCases=0;
const profiles=new Map;let ambiguous=0;
function check(c){
 const w=render(c),back=parse(w),b=baseline(c);assert(eq(back,c));
 checked++;savedWords+=b.length-1-w.length; // baseline also allowed to omit final эт
 savedSyllables+=syll(b)-1-syll(w);
 const k=sound(w),v=profiles.get(k);
 if(v&&!eq(v,c))ambiguous++;else profiles.set(k,c);
 for(let mask=0;mask<2**c.members.length;mask++){
  const t=c.members.map((_,i)=>Boolean(mask&(1<<i)));
  assert.equal(evalConnector(c.connector,t),evalConnector(back.connector,t));truthCases++;
 }
}
for(const subject of subjects)for(const time of times)for(const connector of connectors)for(const reference of refs){
 for(const a of props)for(const b of props){check({subject,time,connector,members:[a,b],reference});pairs++}
 // Fixed triple subset: every fourth degree/property pair.
 const sub=props.filter((_,i)=>i%4===0);
 for(const a of sub)for(const b of sub)for(const c of sub){check({subject,time,connector,members:[a,b,c],reference});triples++}
}
const sample={subject:"и",time:"лэ",connector:"на",members:[{degree:"ув",adjective:"лик"},{degree:"ов",adjective:"сим"}],reference:"а"};
const invalid=[
 ["и","ри","тэ","ув","лик","на","ов","сим","эн","а"], // no closing frame
 ["и","ри","тэ","ув","лик","эн","у","на","ов","сим","эт","эн","а"], // mixed reference
 ["и","ри","тэ","ув","лик","на","ли","ов","сим","эт","эн","а"], // individual negation not supported
 ["и","ри","тэ","ув","лик","на","ов","сим","эу","ув","ви","эт","эн","а"],
 ["и","ри","тэ","ув","лик","эт","эн","а"],
 ["и","ри","тэ","ув","лик","на","ов","сим","эт"],
 ["и","ли","ри","тэ","ув","лик","на","ов","сим","эт","эн","а"]
];
for(const w of invalid)assert.equal(parse(w),null);
assert.equal(pairs,129600);assert.equal(triples,48600);
console.log(JSON.stringify({checked,pairs,triples,truthCases,savedWords,savedSyllables,profiles:profiles.size,ambiguous,invalid:invalid.length,sample:{baseline:baseline(sample).slice(0,-1).join(" "),short:render(sample).join(" ")}}));
