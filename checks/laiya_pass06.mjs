// Run from the repository root: node checks/laiya_pass06.mjs
// Idealized accent profiles: marks are abstract, not acoustic measurements.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const morph=readFileSync('Lean/Laiu/Morphology.lean','utf8');
const extract=n=>[...morph.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
const verbs=extract("verbs"),ns=extract("nouns"),adjs=extract("adjectives"),suffix=["ри","ур","ас","ив","ум","эвэ"];
const nouns=[...new Set([...ns,...ns.map(n=>n+"ам"),...verbs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...adjs.flatMap(a=>[a+"ал",a+"алам"])])];
const eligible=verbs.filter(v=>!["ки","роки","ру","но","мут","ми","лип","тал","тил","мэру","мэу"].includes(v));
const vowels=/[аэиоу]+/g;
// Different adjacent vowels are separate nuclei; identical runs are one nucleus.
const nuclei=w=>[...w.matchAll(/([аэиоу])\1*/g)].map(m=>m.index);
function accented(w,mode) {
 const n=nuclei(w);
 if(mode==="weak")return w;
 const i=mode==="first"?n[0]:n.at(-1);
 return i===undefined?w:w.slice(0,i)+"^"+w.slice(i);
}
const rows=[];
for(const [left,right] of [["first","first"],["last","last"],["first","last"],["last","first"],["weak","first"],["first","weak"],["weak","last"],["last","weak"]]){
 let index=new Map; for(const n of nouns)for(const mode of ["first","last"]){const k=accented(n,mode);if(!index.has(k))index.set(k,new Set);index.get(k).add(n)}
 let pairs=[];
 for(const v of eligible)for(const o of nouns){let key=accented(v,left)+accented(o,right);for(const n of index.get(key)||[])pairs.push({v,o,n})}
 rows.push({left,right,collisions:pairs.length,examples:pairs.slice(0,8)});
}
assert.equal(nouns.length,458);
assert.equal(eligible.length,21);
assert.deepEqual(rows.map(r=>r.collisions),[0,0,0,0,21,56,54,52]);
assert(rows.slice(0,4).every(r=>r.collisions===0));
assert(rows.slice(4).some(r=>r.collisions>0));
const examples=[
 ["пиур",["пи","ур"]],["милур",["мил","ур"]],["ики",["и","ки"]],["иру",["и","ру"]],["уки",["у","ки"]],["оки",["о","ки"]]
].map(([n,ws])=>({noun:n,phrase:ws.join(" "),oneAccent:accented(n,"first"),twoAccents:ws.map(w=>accented(w,"first")).join(""),weakFirst:accented(ws[0],"weak")+accented(ws[1],"first"),weakSecond:accented(ws[0],"first")+accented(ws[1],"weak")}));
console.log(JSON.stringify({nouns:nouns.length,verbs:eligible.length,rows,examples},null,2));
