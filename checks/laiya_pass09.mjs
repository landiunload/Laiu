// Run from the repository root: node checks/laiya_pass09.mjs
// Exploratory emotional roots and dialogue; no canonical changes.
import assert from 'node:assert/strict';
import {baseline as inv, letters, suffix} from './laiya_inventory.mjs';
const squash=s=>s.replace(/(.)\1+/gu,"$1"),family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const selected=["тим","мэло","нэм","рэл","мэву"];
const selectedForms=selected.flatMap(family);
assert.equal(inv.length,709);assert.equal(selectedForms.length,65);
const base=new Set(inv),baseProfiles=new Set(inv.map(squash));
assert(selectedForms.every(w=>!base.has(w)&&!baseProfiles.has(squash(w))));
assert.equal(new Set(selectedForms.map(squash)).size,65);
const old=new Set([...inv,...selectedForms]),profiles=new Map;
for(const w of old){const k=squash(w);if(!profiles.has(k))profiles.set(k,[]);profiles.get(k).push(w)}
const near=(a,b)=>a.length===b.length&&[...a].filter((x,i)=>x!==b[i]).length===1;
const candidates=["тор","торэ","тори","тору","тол","толи","толо","томэ","томи","томо","тому","тэро","лото","лот","лом","ром","ро","рон","ромэ","роми","роти","тон","тос","топ","ток","моро","мори","моло","мору","моли","мото","моти","мот","торм","тони","тону","тоно","това","тови","тола","толу","от","оти","отэ","оту","отам","ом","омэ","омир","олим","олар","орим","отир","отэл","тэло","тэри","рэто"];
const results=candidates.map(v=>{const f=family(v);return {v,exact:f.filter(w=>old.has(w)),sound:f.flatMap(w=>(profiles.get(squash(w))||[]).filter(x=>x!==w).map(x=>w+"/"+x)),self:f.length-new Set(f.map(squash)).size,near:[...old].filter(w=>near(v,w)),split:[...old].flatMap(a=>v.startsWith(a)&&old.has(v.slice(a.length))?[a+" "+v.slice(a.length)]:[])}});
const clean=results.filter(r=>!r.exact.length&&!r.sound.length&&!r.self&&!r.split.length);
assert.equal(results.length,57);assert.equal(clean.length,23);
for(const v of ["ро","ром","ромэ","рон","тор","торэ"])assert(clean.some(r=>r.v===v));
console.log(JSON.stringify({selected,selectedForms:selectedForms.length,base:inv.length,candidates:results.length,clean,results},null,2));
