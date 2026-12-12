// Run from the repository root with Node.js. Finite surface/context models only.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const lex=readFileSync('Lean/Laiu/Lexicon.lean','utf8');
const morph=readFileSync('Lean/Laiu/Morphology.lean','utf8');
const verbs=[...morph.match(/def verbs : List String :=\s*\[([^\]]*)\]/)[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const roots=[...lex.matchAll(/^\s*\("([^"]+)",/gm)].map(x=>x[1]);
const p=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ"];
const clear=["и","имэ","ила","инэ","а","амэ","авэ","у","умэ","о","омэ","э","эмэ"];
const loc=["тоу","воу","боу","ниу","ину","эну"];
const join=xs=>xs.filter(Boolean).join(" ");
const raw=s=>s.replaceAll(" ","");
const profile=s=>raw(s).replace(/(.)\1+/gu,"$1");
const metrics=s=>({letters:raw(s).length,syllables:(s.replace(/([аэиоу])\1+/g,"$1").match(/[аэиоу]/g)||[]).length,doles:(s.match(/[аэиоу]/g)||[]).length,joins:s.split(" ").slice(1).filter((w,i)=>w[0]===s.split(" ")[i].at(-1)).length});
const corpus=[
["эмбо а ри","эмбо ри","эмбо"],
["и ри тоу","и ри тоу","и тоу"],
["и ри тоу","и ри тоу","тоу"],
["и му лу ил куа а эм","и му лу ил эм"],
["а му лу ил куа и эм","му лу ил эм"],
["а ми ил эм","ми ил эм","ми ас ил эм"],
["а мо но","мо но","но"],
["и ми тэ а ри тоу эт","и ми тэ а ри тоу эт","и ми тэ а тоу эт"],
["и ролу му лу ил куа а эм","лу ролу эм"],
["ила ки лу эм","ила ки лу эм","ила мо ки"]
];
const rows=corpus.map(forms=>({forms,metrics:forms.map(metrics)}));
const copula=[];
for(const persons of [p,clear]){
 const forms=[];
 for(const s of persons)for(const l of loc)for(const n of ["","ли"])for(const t of ["","ло","лэ","лу"])forms.push({full:join([s,n,"ри",t,l]),short:join([s,n,t,l])});
 const groups=(field,key)=>{const m=new Map;for(const f of forms){const k=key(f[field]);if(!m.has(k))m.set(k,[]);m.get(k).push(f[field])}return [...m.values()].filter(g=>g.length>1)};
 const candidate=persons.flatMap(s=>loc.map(l=>join([s,l])));
 const existing=persons.flatMap(s=>verbs.map(v=>join([s,v])));
 const exact=candidate.filter(s=>roots.includes(raw(s))||existing.includes(s));
 const cross=candidate.flatMap(s=>existing.filter(x=>profile(x)===profile(s)).map(x=>[s,x]));
 copula.push({forms:forms.length,fullGroups:groups("full",profile).length,shortGroups:groups("short",profile).length,shortExactGroups:groups("short",raw).length,shortExamples:groups("short",profile).slice(0,6),exact,cross});
}
assert.equal(copula[0].forms,624);
assert.equal(copula[0].fullGroups,240);
assert.equal(copula[0].shortGroups,240);
assert.equal(copula[1].fullGroups,0);
assert.equal(copula[1].shortGroups,0);
assert(copula.every(c=>c.shortExactGroups===0&&c.exact.length===0&&c.cross.length===0));
// Recipients and times are abstract roles, not a claim all generated events are idiomatic.
const events=["и","а","у","о","э"].flatMap(r=>["ло","лэ","лу"].flatMap(time=>["ил","вус"].map(obj=>({r,time,obj}))));
const long=e=>join(["и","му",e.time,e.obj,"куа",e.r,"эм"]);
const short=e=>join(["и","му",e.time,e.obj,"эм"]);
let counts={total:0,unique:0,ambiguous:0};
for(const a of events)for(const b of events){counts.total++;const recovered=[...new Set([a,b].filter(e=>short(e)===short(a)).map(long))];counts[recovered.length===1?"unique":"ambiguous"]++}
assert.deepEqual(counts,{total:900,unique:780,ambiguous:120});
console.log(JSON.stringify({rows,copula,recipientProbe:counts},null,2));
