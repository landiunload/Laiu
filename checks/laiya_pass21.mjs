// Run from the repository root: node checks/laiya_pass21.mjs
// Exploratory alternatives to сул; no canonical changes.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
import { inv, letters, vs, suffix } from './laiya_inventory.mjs';
const source=readFileSync("Lean/Laiu/Morphology.lean","utf8");
const extract=n=>[...source.match(new RegExp("def "+n+" : List String :=\\s*\\[([^\\]]*)\\]"))[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
const ns=extract("nouns"),adjs=extract("adjectives");
const clear=["имэ","амэ","авэ","умэ","омэ","эмэ"];
const persons=["и","ии","ила","инэ","а","аа","ааа","у","уу","о","оо","э","ээ",...clear];
const clearPersons=["и","а","у","о","э","ила","инэ",...clear];
const sound=w=>w.replace(/(.)\1+/gu,"$1");
const base=inv.filter(w=>!persons.some(x=>w==="сул"+x));
const hasShape=w=>{let r=w.split(/[аэиоу]/);return r.length>1&&r[0].length<=1&&r.at(-1).length<=1&&r.slice(1,-1).every(x=>x.length<=2)&&!/(.)\1{3}/u.test(w)};
const index=new Set(base.map(sound));
function evaluate(q){
 const forms=persons.map(x=>q+x),clean=clearPersons.map(x=>sound(q+x));
 return {q,shape:forms.every(hasShape),exact:forms.filter(x=>base.includes(x)),compressed:forms.filter(x=>index.has(sound(x))),clearUnique:new Set(clean).size===13,distinct:new Set(forms).size===19,syll:forms.reduce((n,w)=>n+(w.match(/([аэиоу])\1*/g)||[]).length,0),letters:forms.reduce((n,w)=>n+w.length,0)};
}
const all=[...letters,...[...letters].flatMap(a=>[...letters].map(b=>a+b))].map(evaluate);
const passed=all.filter(x=>x.shape&&x.distinct&&x.clearUnique&&!x.exact.length&&!x.compressed.length);
const nouns=[...new Set([...ns.flatMap(n=>[n,n+"ам"]),...vs.flatMap(v=>suffix.flatMap(s=>[v+s,v+s+"ам"])),...adjs.flatMap(a=>[a+"ал",a+"алам"])])];
const bare=new Set(inv.map(sound)),adjNoun=new Set(adjs.flatMap(a=>nouns.map(n=>sound(a+n))));
function groups(q){let profiles=new Map,hits=[],other=[],adj=[],exact=new Set;
 for(const noun of nouns)for(const owner of clearPersons){
  let words=[noun,q+owner],key=sound(words.join(""));exact.add(words.join(" "));
  if(profiles.has(key))hits.push([profiles.get(key),words]);else profiles.set(key,words);
  if(bare.has(key))other.push(words);if(adjNoun.has(key))adj.push(words);
 }
 return {count:exact.size,profiles:profiles.size,collisions:hits.length,bare:other.length,adjectiveNoun:adj.length};
}
const baseline=evaluate("сул"),candidate=evaluate("су"),oldGroups=groups("сул"),newGroups=groups("су");
assert.equal(all.length,240);assert.equal(passed.length,52);assert(passed.every(x=>x.q.length===2));
assert(passed.some(x=>x.q==="су"));assert.equal(nouns.length,434);
assert.deepEqual(oldGroups,newGroups);assert.equal(newGroups.count,5642);assert.equal(newGroups.collisions,0);assert.equal(newGroups.bare,0);assert.equal(newGroups.adjectiveNoun,0);
console.log(JSON.stringify({tested:all.length,passed:passed.length,baseline,candidate,si:evaluate("си"),oldGroups,newGroups}));
