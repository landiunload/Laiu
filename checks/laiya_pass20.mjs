// Run from the repository root: node checks/laiya_pass20.mjs
// Restricted token model for emotional correction replies, not the Lean parser.
const persons=["и","а"], verbs=["тим","ро","мэло","рэл","нэм","мэу"], times=["ло","лэ","лу"];
const swap=p=>p==="и"?"а":p==="а"?"и":p;
const valid=c=>persons.includes(c.subject)&&verbs.includes(c.verb)&&times.includes(c.time)&&["","и","а","ну","ил"].includes(c.object)&&c.object!==c.subject&&(c.verb!=="мэу"||!c.object);
const shift=c=>({...c,subject:swap(c.subject),object:swap(c.object)});
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const render=(c,explicitSubject=true,defaultTime="лэ")=>[...(explicitSubject?[c.subject]:[]),...(c.negative?["ли"]:[]),c.verb,...(c.time!==defaultTime?[c.time]:[]),...(c.object?[c.object]:[])];
function read(context,words){
 const w=[...words];
 const explicit=persons.includes(w[0]);
 if(!explicit&&(!context||context.pending.length!==1||!context.samePair||!context.sameClock))return null;
 const q=explicit?null:shift(context.pending[0]);
 if(!explicit&&w.length===1&&["ла","ли"].includes(w[0]))return {...q,negative:w[0]==="ли"?!q.negative:q.negative};
 const subject=explicit?w.shift():q.subject;
 const negative=w[0]==="ли";if(negative)w.shift();
 const verb=w.shift();const time=times.includes(w[0])?w.shift():explicit?"лэ":q.time;
 const object=w.shift()||"";
 const c={subject,negative,verb,time,object};
 return !w.length&&valid(c)?c:null;
}
function compact(context,target){
 const full=render(target);
 if(!context||context.pending.length!==1||!context.samePair||!context.sameClock)return full;
 const q=shift(context.pending[0]);
 const choices=[["ла"],["ли"],render(target,false,q.time),full].filter(w=>equal(read(context,w),target));
 return choices.sort((a,b)=>a.length-b.length||a.join("").length-b.join("").length)[0]||full;
}
const clauses=[];
for(const subject of persons)for(const negative of [false,true])for(const verb of verbs)for(const time of times)for(const object of ["","и","а","ну","ил"]){const c={subject,negative,verb,time,object};if(valid(c))clauses.push(c)}
const syll=w=>w.reduce((s,t)=>s+(t.match(/([аэиоу])\1*/g)||[]).length,0);
let checked=0,polarity=0,corrections=0,shortened=0,saved=0,blocked=0,explicitClock=0;
for(const q of clauses)for(const target of clauses){
 const ctx={pending:[q],samePair:true,sameClock:true},full=render(target),short=compact(ctx,target);
 if(!equal(read(ctx,short),target))throw Error("roundtrip");
 checked++;
 if(short.length<full.length){shortened++;saved+=syll(full)-syll(short);}
 if(short.length===1&&["ла","ли"].includes(short[0]))polarity++;
 else if(!persons.includes(short[0])){corrections++;if(target.time!==q.time)explicitClock++}
 for(const bad of [{...ctx,samePair:false},{...ctx,sameClock:false},{...ctx,pending:[q,q]},{...ctx,pending:[]}]){
  if(!equal(compact(bad,target),full)||!equal(read(bad,full),target))throw Error("context guard");
  if(!persons.includes(short[0])&&read(bad,short)!==null)throw Error("unsafe short recovery");
  blocked++;
 }
}
const q={subject:"а",negative:false,verb:"рэл",time:"лу",object:"и"};
const ctx={pending:[q],samePair:true,sameClock:true};
const sample=[
 {subject:"и",negative:false,verb:"рэл",time:"лэ",object:"а"},
 {subject:"и",negative:false,verb:"рэл",time:"ло",object:"а"},
 {subject:"и",negative:false,verb:"тим",time:"лу",object:"а"},
 {subject:"и",negative:false,verb:"рэл",time:"лу",object:""},
 {subject:"а",negative:false,verb:"рэл",time:"лу",object:"и"}
].map(c=>({full:render(c).join(" "),short:compact(ctx,c).join(" ")}));
if(checked!==63504||shortened!==24696||blocked!==254016)throw Error("Unexpected matrix size");
console.log(JSON.stringify({clauses:clauses.length,checked,polarity,corrections,shortened,saved,blocked,explicitClock,sample}));
