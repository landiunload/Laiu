// Run from the repository root: node checks/laiya_pass10.mjs
// Exploratory emotional roots and dialogue; no canonical changes.
import assert from 'node:assert/strict';
import {baseline as inv, letters, suffix} from './laiya_inventory.mjs';
const selected=[["тим","понимать"],["ро","помнить"],["мэло","скучать по кому-либо"],["рэл","доверять"],["нэм","бояться"],["мэу","надеяться"]];
const squash=s=>s.replace(/(.)\1+/gu,"$1"),family=v=>[v,...suffix.flatMap(s=>[v+s,v+s+"ам"])];
const forms=selected.flatMap(([v])=>family(v)),old=new Set(inv.map(squash));
const shape=w=>{const runs=w.split(/[аэиоу]/);return runs.length>1&&runs[0].length<=1&&runs.at(-1).length<=1&&runs.slice(1,-1).every(r=>r.length<=2)&&!/(.)\1{3}/u.test(w)&&[...w].every(c=>letters.includes(c))};
assert.equal(inv.length,709);
assert.equal(forms.length,78);
assert.equal(new Set(forms).size,78);
assert.equal(new Set(forms.map(squash)).size,78);
assert(forms.every(w=>!old.has(squash(w))&&shape(w)));
const syll=w=>(w.match(/([аэиоу])\1*/g)||[]).length;
const hope=["мэву","мэу"].map(w=>({w,letters:w.length,syllables:syll(w),vowelBeats:(w.match(/[аэиоу]/g)||[]).length}));
console.log(JSON.stringify({selected,forms:forms.length,totalUnique:inv.length+forms.length,hope,shapePassed:true},null,2));
