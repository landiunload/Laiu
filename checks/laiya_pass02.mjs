// Run from the repository root: node checks/laiya_pass02.mjs
// Exploratory finite surface tests, NOT a Lean parser or a speech experiment.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const lex=readFileSync('Lean/Laiu/Lexicon.lean','utf8');
const morph=readFileSync('Lean/Laiu/Morphology.lean','utf8');
const extract=name=>[...morph.match(new RegExp("def "+name+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
const roots=[...lex.matchAll(/^\s*\("([^"]+)",/gm)].map(x=>x[1]);
const vs=extract("verbs"),ns=extract("nouns"),as=extract("adjectives"),digits=extract("digits"),rank=extract("rankSuffixes").slice(1);
const vowel=/[аэиоу]/,suff=["ри","ур","ас","ив","ум","эвэ"];
const p=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ"],clear=["имэ","амэ","авэ","умэ","омэ","эмэ"];
const vp=v=>suff.map(s=>v+s),vpp=v=>vp(v).map(n=>n+"ам"),ap=a=>[a+"ал",a+"у",a.replace(vowel,x=>x+x)];
const nums=digits.flatMap(d=>rank.map(s=>d+s));
const reserved=new Set([...roots,...vs.flatMap(vp),...ns.map(n=>n+"ам"),...as.flatMap(ap),"наау",...vs.flatMap(vpp),...as.map(a=>a+"алам"),...nums,...p.map(x=>"сул"+x),...clear.flatMap(x=>[x,"сул"+x]),...["нэ",...digits,...nums,"эмки"].map(x=>x+"вэ"),...ns.map(n=>n+(vowel.test(n.at(-1))?"л":"")+"ун")]);
assert.equal(reserved.size,709, 'Snapshot inventory changed; re-audit the model before comparing.');
const squash=s=>s.replace(/(.)\1+/gu,"$1");
let profiles=new Map; for(let w of reserved){let k=squash(w);if(!profiles.has(k))profiles.set(k,[]);profiles.get(k).push(w)}
const proposed={понимать:["тим","тима","тэли","тила","там","тил"],помнить:["тол","тор","толо","толи","том"],скучать:["мол","мор","моли","моло","мэло","молэ"]};
const proposals=[];
for(let [meaning,opts] of Object.entries(proposed))for(let v of opts){let forms=[v,...vp(v),...vpp(v)];proposals.push({meaning,v,exact:forms.filter(w=>reserved.has(w)),sound:forms.flatMap(w=>(profiles.get(squash(w))||[]).filter(x=>x!==w).map(x=>w+"/"+x)),pairs:[...reserved].flatMap(a=>v.startsWith(a)&&reserved.has(v.slice(a.length))?[a+" "+v.slice(a.length)]:[]),self:forms.length-new Set(forms.map(squash)).size})}
const objects=["","и","имэ","ила","инэ","а","амэ","авэ","у","умэ","о","омэ","э","эмэ","ну","ил","там","вим"];
const boundaries=[];
for(let v of ["тим","тол","тор","мол","мор","мэло"])for(let mark of ["","ас"]){let m=new Map;for(let t of ["","ло","лэ","лу"])for(let o of objects){let phrase=["и",v,t,o?mark:"",o].filter(Boolean).join(" ");let key=squash(phrase.replaceAll(" ",""));if(!m.has(key))m.set(key,[]);m.get(key).push(phrase)}boundaries.push({v,mark,groups:[...m.values()].filter(x=>x.length>1)})}
const corpus=[
["мали","привет","hello",2],
["малу","спасибо","thank you",2],
["и мил а","я люблю тебя","I love you",3],
["мил и эм","любишь меня?","Do you love me?",4],
["ми нум эм","хочешь пить?","Want to drink?",3],
["ми ил эм","хочешь воды?","Want some water?",4],
["эмбо ри","где ты?","Where are you?",3],
["и ри тоу","я здесь","I'm here",2],
["ила мил наа","мы любим друг друга","We love each other",5],
["мо но","спи","Sleep",1],
["и мил сии","я люблю себя","I love myself",4],
["и ли ми ки","я не хочу идти","I don't want to go",5],
["и ми тэ а ри тоу эт","я хочу, чтобы ты был здесь","I want you to be here",6],
["и тал кэ ил эм","можно взять воды?","May I get some water?",6],
["и му лу ил куа а эм","дать тебе воды?","Shall I give you water?",6],
["ила ки лу эм","пойдём вместе?","Shall we go together?",6]
];
const letters=s=>(s.match(/\p{L}/gu)||[]).length;
const vowels=s=>(s.match(/[аэиоу]/g)||[]).length;
const syll=s=>vowels(s.replace(/([аэиоу])\1+/g,"$1"));
const ruSyl=s=>(s.match(/[аеёиоуыэюя]/gi)||[]).length;
const records=corpus.map(([l,r,e,es])=>({l,r,e,letters:[letters(l),letters(r),letters(e)],syllables:[syll(l),ruSyl(r),es],vowelSlots:vowels(l)}));
const totals=records.reduce((a,r)=>({letters:a.letters.map((v,i)=>v+r.letters[i]),syllables:a.syllables.map((v,i)=>v+r.syllables[i]),vowelSlots:a.vowelSlots+r.vowelSlots}),{letters:[0,0,0],syllables:[0,0,0],vowelSlots:0});
assert.deepEqual(totals,{letters:[116,162,184],syllables:[62,65,62],vowelSlots:64});
console.log(JSON.stringify({reserved:reserved.size,proposals,boundaries,records,totals},null,2));
