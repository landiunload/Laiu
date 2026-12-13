// Run from the repository root: node checks/laiya_pass41.mjs
// Restricted, synthetically enumerated focus and object-boundary model.
// Not the production Lean parser or a measured acoustic decoder.
import assert from "node:assert/strict";
const persons=["и","а","у","о","э","ила","инэ","имэ","амэ","умэ","омэ","эмэ","авэ"];
const objects=["",...persons,"бэ","мон","бэам","монам","ну","ил","ир","ур","урам","тив","ви бэ","мэли мон"];
const verbs=["би","бис","пи","рис","тим","ро","мит","мил"];
const fold=w=>w.replace(/(.)\1+/gu,"$1"),profile=w=>fold(w.join(""));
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
 return {marker,records:records.length,ambiguousRecords,scopeAmbiguous,markerCross,boundary,needed,fullMarkers,remaining,fullRemaining,witness};
}
const results=["бу","бэло"].map(run);
assert(results.every(r=>r.records===82368&&r.needed===3528&&r.remaining===0&&r.fullRemaining===0&&r.markerCross===0));
assert.equal(results[0].ambiguousRecords,5630);
assert.equal(results[0].scopeAmbiguous,1978);
assert.equal(results[0].boundary,3200);
assert.equal(results[1].ambiguousRecords,5628);
assert.equal(results[1].scopeAmbiguous,1980);
assert.equal(results[1].boundary,1536);
console.log(JSON.stringify(results));
