// Run from the repository root: node checks/laiya_pass08.mjs
// Exploratory emotional roots and dialogue; no canonical changes.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const letters="аэиоупбтквсмнрл";
const read=p=>readFileSync(p,'utf8');
const morph=read("Lean/Laiu/Morphology.lean"),lex=read("Lean/Laiu/Lexicon.lean");
const extract=n=>[...morph.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
const vs=extract("verbs"),ns=extract("nouns"),adjs=extract("adjectives"),digits=extract("digits"),rank=extract("rankSuffixes").slice(1),suffix=["ри","ур","ас","ив","ум","эвэ"];
const roots=[...lex.matchAll(/^\s*\("([^"]+)",/gm)].map(x=>x[1]);
const p=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ"],clear=["имэ","амэ","авэ","умэ","омэ","эмэ"],nums=digits.flatMap(d=>rank.map(s=>d+s));
const inv=[...new Set([...roots,...vs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...ns.map(n=>n+"ам"),...adjs.flatMap(a=>[a+"ал",a+"алам",a+"у",a.replace(/[аэиоу]/,x=>x+x)]),"наау",...nums,...p.map(x=>"сул"+x),...clear.flatMap(x=>[x,"сул"+x]),...["нэ",...digits,...nums,"эмки"].map(x=>x+"вэ"),...ns.map(n=>n+(/[аэиоу]/.test(n.at(-1))?"л":"")+"ун")])];

const choices={understand:["тим","тимэ"],remember:["тор","торэ"],miss:["мэло"],trust:["рэл","рэли"],fear:["нэм","нэр"],hope:["мэу","мэву"]};
const squash=s=>s.replace(/(.)\1+/gu,"$1"),family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const old=new Set(inv),profiles=new Map;for(const w of old){const k=squash(w);if(!profiles.has(k))profiles.set(k,[]);profiles.get(k).push(w)}
const near=(a,b)=>a.length===b.length&&[...a].filter((x,i)=>x!==b[i]).length===1;
const results=[];for(const [meaning,opts] of Object.entries(choices))for(const v of opts){const f=family(v);assert([...v].every(c=>letters.includes(c)));results.push({meaning,v,exact:f.filter(w=>old.has(w)),sound:f.flatMap(w=>(profiles.get(squash(w))||[]).filter(x=>x!==w).map(x=>w+"/"+x)),self:f.length-new Set(f.map(squash)).size,near:[...old].filter(w=>near(v,w)),split:[...old].flatMap(a=>v.startsWith(a)&&old.has(v.slice(a.length))?[a+" "+v.slice(a.length)]:[])})}
let combos=[[]];for(const opts of Object.values(choices))combos=combos.flatMap(c=>opts.map(v=>[...c,v]));
for(const c of combos){const f=c.flatMap(family);assert.equal(f.length,new Set(f.map(squash)).size)}
assert.equal(inv.length,709);assert.equal(results.length,11);assert.equal(combos.length,32);assert(results.every(r=>!r.exact.length&&!r.sound.length&&!r.self&&!r.split.length));
// Proposed meanings and syntax, not a claim that the current Lean parser accepts them.
const phrases=[
["и тим а","я понимаю тебя","I understand you",5],
["тим и эм","понимаешь меня?","Do you understand me?",6],
["и тор а","я помню тебя","I remember you",5],
["и мэло а","я скучаю по тебе","I miss you",3],
["и рэл а","я доверяю тебе","I trust you",3],
["и нэм","мне страшно","I'm scared",2],
["и мэву тэ а роки лу эт","надеюсь, ты вернёшься","I hope you\'ll come back",5],
["и ли тим","я не понимаю","I don't understand",5],
["и тор тэ а мил и эт","я помню, что ты любишь меня","I remember that you love me",8],
["и нэм тэ а ли роки лу эт","боюсь, что ты не вернёшься","I'm afraid you won't return",7],
["и мэло а на и мил а","я скучаю по тебе и люблю тебя","I miss you and love you",7],
["и рэл а эна и ли тим а","я доверяю тебе, но не понимаю тебя","I trust you but don't understand you",9]
];
const lettersCount=s=>(s.match(/\p{L}/gu)||[]).length;
const ls=s=>s.split(" ").reduce((n,w)=>n+(w.match(/([аэиоу])\1*/g)||[]).length,0),rs=s=>(s.match(/[аеёиоуыэюя]/gi)||[]).length;
const counts=phrases.map(([l,r,e,es])=>({l,r,e,letters:[l,r,e].map(lettersCount),syll:[ls(l),rs(r),es]}));
const totals=counts.reduce((a,r)=>({letters:a.letters.map((v,i)=>v+r.letters[i]),syll:a.syll.map((v,i)=>v+r.syll[i])}),{letters:[0,0,0],syll:[0,0,0]});
assert.deepEqual(totals,{letters:[111,190,191],syll:[63,92,65]});
console.log(JSON.stringify({inventory:inv.length,results,combos:combos.length,counts,totals},null,2));
