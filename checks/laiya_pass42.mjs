// Run from the repository root: node checks/laiya_pass42.mjs
// Expanded focus model and assignment of distinct speech profiles.
// Not the production Lean parser or a measured acoustic decoder.
import assert from "node:assert/strict";
const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ"];
const objects=["","и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ","ар","ари","боа","са","со","сок","ти","ил","или","лап","ир","ур","ор","иру","кам","пэ","кув","ник","вим","тив","там","вус","кири","лури","мири","рари","лиил","бэ","мон","биур","бисур","бири","бисри","биив","биум","бисум","ал бэ","ол мон","ва ил","мэли ир"];
const verbs=["би","бис","пи","рис","тим","ро","мит","мил","рэл","та","ра","мэло","нэм"];
const fold=w=>w.replace(/(.)\1+/gu,"$1"),profile=w=>fold(w.join(""));
// Even an explicit object marker can erase a contrast under compression.
const you = ["и","бис","ас","а"], earth = ["и","бис","ас","са"];
assert.notEqual(you.join(""), earth.join(""));
assert.equal(profile(you), profile(earth));
function run(marker){
 const records=[];const key=r=>JSON.stringify([r.a,r.v,r.t||"лэ",r.neg,r.o,r.scope]);
 for(const a of persons)for(const v of verbs)for(const t of ["","ло","лэ","лу"])for(const neg of [false,true])for(const o of objects){
  if(a===o)continue;
  for(const scope of ["none","subject","action",...(o?["object"]:[])]){
   const head=[a,...(scope==="subject"?[marker]:[]),...(neg?["ли"]:[]),v,...(t?[t]:[]),...(scope==="action"?[marker]:[])],tail=[...o?o.split(" "):[],...(scope==="object"?[marker]:[])];
   records.push({a,v,t,neg,o,scope,raw:[...head,...tail],marked:o?[...head,"ас",...tail]:[...head,...tail]});
  }
 }
 function index(render){
  const map=new Map;
  for(const r of records){const k=profile(render(r));if(!map.has(k))map.set(k,[]);map.get(k).push(r);}
  return map;
 }
 const raw=index(r=>r.raw);
 const ambiguous=rs=>new Set(rs.map(key)).size>1;
 let ambiguousRecords=0,scopeAmbiguous=0,markerCross=0,boundary=0;
 for(const rs of raw.values()){
  if(!ambiguous(rs))continue;
  ambiguousRecords+=rs.length;
  if(new Set(rs.map(r=>r.scope)).size>1)scopeAmbiguous+=rs.length;
  if(rs.some(r=>r.scope==="none")&&rs.some(r=>r.scope!=="none"))markerCross+=rs.length;
 }
 for(const r of records)if(r.raw.some((w,i)=>i>0&&(w===marker||r.raw[i-1]===marker)&&r.raw[i-1].at(-1)===w[0]))boundary++;
 const need=r=>r.o&&ambiguous(raw.get(profile(r.raw)));
 const markedAll=index(r=>r.marked),selective=index(r=>need(r)?r.marked:r.raw);
 const needed=records.filter(need).length;
 const fullMarkers=records.filter(r=>r.o).length;
 const remaining=[...selective.values()].filter(ambiguous).length;
 const fullRemaining=[...markedAll.values()].filter(ambiguous).length;
 const example=records.find(r=>r.a==="и"&&r.v==="би"&&r.t==="ло"&&!r.neg&&r.o==="у"&&r.scope==="action");
 assert(example);
 const witness=raw.get(profile(example.raw)).map(r=>({raw:r.raw,selective:need(r)?r.marked:r.raw}));
 return {marker,records:records.length,ambiguousRecords,scopeAmbiguous,markerCross,boundary,needed,fullMarkers,remaining,fullRemaining,witness,remainingExamples:[...selective.values()].filter(ambiguous).slice(0,3).map(rs=>rs.map(r=>({raw:r.raw,chosen:need(r)?r.marked:r.raw}))),fullExamples:[...markedAll.values()].filter(ambiguous).slice(0,3).map(rs=>rs.map(r=>r.marked)),assignment:assignProfiles(records,key)};
}

/** Each meaning may use either existing time spelling and optional object
 * marking. This is a finite codebook assignment, not a general decoder.
 * Augmenting paths find a maximum-cardinality matching, NOT minimum cost.
 */
function assignProfiles(records,key){
 const choices=new Map;
 for(const r of records){
  const k=key(r);if(!choices.has(k))choices.set(k,new Map);
  for(const w of [r.raw,r.marked]){
   const p=profile(w),prev=choices.get(k).get(p);
   if(!prev||w.length<prev.length)choices.get(k).set(p,w);
  }
 }
 const entries=[...choices].map(([k,opts])=>({k,opts:[...opts].sort((a,b)=>a[1].length-b[1].length)}));
 entries.sort((a,b)=>a.opts.length-b.opts.length);
 const owner=new Map,chosen=new Map;
 function assign(e,seen){
  for(const [p,w] of e.opts){
   if(seen.has(p))continue;seen.add(p);
   const other=owner.get(p);
   if(!other||assign(other,seen)){owner.set(p,e);chosen.set(e.k,{p,w});return true;}
  }
  return false;
 }
 const unmatched=[];
 for(const e of entries)if(!assign(e,new Set))unmatched.push(e);
 const lengths=entries.reduce((a,e)=>{
  const c=chosen.get(e.k);
  if(c){a.extra+=c.w.length-e.opts[0][1].length;a.marked+=Number(c.w.includes("ас"));}
  return a;
 },{extra:0,marked:0});
 assert.equal(chosen.size,new Set([...chosen.values()].map(x=>x.p)).size);
 // Decode only the selected codebook, recomputing each profile from its words.
 for (const [meaning,{w}] of chosen) assert.equal(owner.get(profile(w))?.k, meaning);
 assert(entries.every(e=>!chosen.has(e.k)||e.opts.some(([p,w])=>p===chosen.get(e.k).p&&w===chosen.get(e.k).w)));
 const chosenExamples=entries.filter(e=>[
  JSON.stringify(["и","би","лэ",false,"са","none"]),
  JSON.stringify(["и","бис","лэ",false,"а","none"]),
  JSON.stringify(["и","бис","лэ",false,"са","none"])
 ].includes(e.k)).map(e=>({meaning:JSON.parse(e.k),words:chosen.get(e.k)?.w}));
 return {meanings:entries.length,matched:chosen.size,unmatched:unmatched.length,lengths,chosenExamples};
}
const result=run("бу");
assert.equal(result.records,285272);
assert.equal(result.remaining,432);
assert.equal(result.fullRemaining,9984);
assert.equal(result.assignment.meanings,213954);
assert.equal(result.assignment.unmatched,0);
assert.equal(result.assignment.lengths.extra,5129);
assert.equal(result.assignment.lengths.marked,4472);
console.log(JSON.stringify(result));
