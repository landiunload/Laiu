// Run from the repository root: node checks/laiya_pass07.mjs
// Exploratory ligature inventory: no phonological or grammatical change.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const read=p=>readFileSync(p,'utf8');
const formal=read("Формальный анализ.md");
const rows=formal.split("## Краткость в сопоставимых фразах")[1].split("\n## ")[0].split("\n").filter(x=>/^\|\s*`[^`]+`\s*\|/.test(x)).slice(0,24).map(x=>x.match(/`([^`]+)`/)[1]);
const dialog=s=>s.split("\n").filter(x=>/^\|\s*[АБ]\s*\|\s*\*\*/.test(x)).map(x=>x.match(/\*\*([^*]+)\*\*/)[1]);
const corpus=[...rows,...dialog(read("Разговор в саду.md")),...dialog(read("Обладание и передача.md"))];
const live=["мали нулун","мали","ми ил эм","ла малу","и му лу ил","и мил а","на и","ила ки лу эм","ла им а ми","и ри тоу","и ми тэ а ри тоу эт","лаиу","и мэло а"];
const letters="аэиоупбтквсмнрл",words=s=>s.toLowerCase().match(/[аэиоупбтквсмнрл]+/g)||[],groups=w=>w.match(/(.)\1*/gu)||[];
const base=["ки","ли","эм","вэ","лу"],extra=["ил","тэ","ла","ми","иу"];
const pairs=[...letters].flatMap(a=>[...letters].filter(b=>a!==b).map(b=>a+b));
const morph=read("Lean/Laiu/Morphology.lean"),lex=read("Lean/Laiu/Lexicon.lean");
const extract=n=>[...morph.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
const vs=extract("verbs"),ns=extract("nouns"),adjs=extract("adjectives"),digits=extract("digits"),rank=extract("rankSuffixes").slice(1),suffix=["ри","ур","ас","ив","ум","эвэ"];
const roots=[...lex.matchAll(/^\s*\("([^"]+)",/gm)].map(x=>x[1]);
const p=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ"],clear=["имэ","амэ","авэ","умэ","омэ","эмэ"],nums=digits.flatMap(d=>rank.map(s=>d+s));
const inv=[...new Set([...roots,...vs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...ns.map(n=>n+"ам"),...adjs.flatMap(a=>[a+"ал",a+"алам",a+"у",a.replace(/[аэиоу]/,x=>x+x)]),"наау",...nums,...p.map(x=>"сул"+x),...clear.flatMap(x=>[x,"сул"+x]),...["нэ",...digits,...nums,"эмки"].map(x=>x+"вэ"),...ns.map(n=>n+(/[аэиоу]/.test(n.at(-1))?"л":"")+"ун")])];
function encode(w,set) {
 const g=groups(w),out=[];
 for(let i=0;i<g.length;i++){
  const pair=g[i]+(g[i+1]||"");
  if(g[i].length===1&&g[i+1]?.length===1&&set.includes(pair)){out.push({pair});i++}
  else out.push({run:g[i]});
 }
 return out;
}
const decode=gs=>gs.map(g=>g.pair??g.run).join("");
const cost=(ws,set)=>ws.reduce((a,w)=>a+encode(w,set).length,0);
const w=corpus.flatMap(words),h=live.flatMap(words);
const ranked=pairs.filter(p=>!base.includes(p)).map(p=>({p,corpus:cost(w,base)-cost(w,[...base,p]),live:cost(h,base)-cost(h,[...base,p]),inventory:cost(inv,base)-cost(inv,[...base,p])})).sort((a,b)=>b.corpus-a.corpus||b.live-a.live||b.inventory-a.inventory);
const configs=[[],base,[...base,"иу"],[...base,...extra],[...base,"ил","тэ","ум","ку","эт"]];
const totals=configs.map(set=>({set,corpus:cost(w,set),live:cost(h,set),inventory:cost(inv,set)}));
// Reversible per word; encoded tokens keep type, so no collision with literal Unicode.
const probes=[...new Set([...inv,...w,...h,"лаиу","иииу","киив","вэм","иу","ииу","иуу","и","у"])];
for(const set of configs)for(const word of probes){
 const code=encode(word,set);
 assert.equal(decode(code),word);
 assert(code.every(g=>!g.pair||g.pair[0]!==g.pair[1]));
 assert(code.length<=groups(word).length);
}
// Check all strings of up to four letters, including overlaps and long runs.
let exhaustive=0;
function visit(s,depth){
 if(s){assert.equal(decode(encode(s,[...base,...extra])),s);exhaustive++}
 if(depth)for(const c of letters)visit(s+c,depth-1);
}
visit("",4);
assert.equal(exhaustive,54240);
assert.equal(corpus.length,39);
assert.equal(inv.length,709);
assert.deepEqual(totals.map(t=>t.corpus),[421,361,361,329,318]);
assert.deepEqual(totals.map(t=>t.live),[85,76,75,64,70]);
assert.deepEqual(encode("лаиу",[...base,...extra]),[{pair:"ла"},{pair:"иу"}]);
assert.deepEqual(encode("ииу",[...base,...extra]),[{run:"ии"},{run:"у"}]);
console.log(JSON.stringify({corpusCount:corpus.length,wordOccurrences:w.length,liveCount:live.length,inventory:inv.length,probes:probes.length,exhaustive,totals,ranked},null,2));
