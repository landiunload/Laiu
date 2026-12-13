// Build the offline index from the same inventory as the lexical audit.
import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';
import {createContext,runInContext} from 'node:vm';
import {activeInv, activeRoots, activeVs, letters, suffix} from './laiya_inventory.mjs';

const read = file => readFileSync(file, 'utf8').replaceAll('\r', '');
const morph = read('Lean/Laiu/Morphology.lean');
const list = name => JSON.parse(morph.split('def '+name+' : List String :=')[1].match(/\[[^\]]+\]/)[0]);
const entries = [...read('Lean/Laiu/Lexicon.lean').matchAll(/^\s*\("([^"]+)", "([^"]+)"\)/gm)];
const words = Object.fromEntries(entries.map(([,w,d])=>[w,{d}]));
assert.deepEqual(Object.keys(words), activeRoots);
const clean = s => s.replace(/\[\[([^\]|]*\|)?([^\]]*)\]\]/g,'$2').replace(/[\x60*]/g,'').trim();
const rows = s => s.split('\n').filter(l=>l.startsWith('| ')).map(l=>l.split('|').slice(1,-1).map(clean));
let section, category;
for(const line of read('Лексика.md').split('\n')){
  if(line.startsWith('## ')) category=section=line.slice(3);
  if(line.startsWith('### ')) category=line.slice(4);
  if(!line.startsWith('| '))continue;
  const [first,second,detail]=rows(line)[0];
  const w=/^\d$/.test(first)?second:first;
  if(!Object.hasOwn(words,w))continue;
  words[w].group=section;
  words[w].theme=category;
  if(detail && detail!=='—' && ['Существительные','Прилагательные','Глаголы'].includes(section))
    words[w].detail=detail;
}
assert(Object.values(words).every(w=>w.group));
const phono=read('Фоносемантика.md');
const sounds=Object.fromEntries(rows(phono).filter(([w])=>w.length===1 && letters.includes(w)).map(([w,...d])=>[w,d.join(' · ')]));
assert.equal(Object.keys(sounds).length,15);
const shapes=Object.fromEntries(rows(read('Письменность.md')).filter(([w])=>w.length===1 && letters.includes(w)));
const examples = {};
for(const [w,d] of rows(read('Деривация.md'))) if(activeInv.includes(w) && !d.includes('+'))examples[w]=d;
for(const line of read('Деривация.md').split('\n')){
 if(line.startsWith('| '))for(const [,w,d] of line.matchAll(/\x60([а-я]+)\x60 — ([^|\n]+)/gu)){
   if(activeInv.includes(w))examples[w]??=clean(d);
 }
}
Object.assign(examples,{нулун:'луночка',пэлун:'глазик',киурам:'путники',пиурам:'наблюдатели',киэвэам:'роли путника',пиэвэам:'роли наблюдателя'});
const affixes={'-ри':'состояние или процесс','-ур':'тот, кто действует','-эвэ':'роль исполнителя','-ас':'орудие','-ив':'место действия','-ум':'результат','-ал':'свойство','-у':'наречие','-ам':'множественное число','-ун':'ласковое обращение','сул-':'принадлежность','-мэ':'явное множество','-вэ':'число повторений','долгота':'превосходная степень','-л-':'связка после гласной'};
affixes['эм-']='начало вопросительного слова';
for(const [w,,parts] of rows(read('Вопросительные слова.md'))){
  if(!parts?.startsWith('эм + '))continue;
  const units=parts.split(' (')[0].split(' + ').slice(1);
  assert.equal('эм'+units.join(''),w);
  words[w].question=units.map(s=>s.length===1?'@'+s:s);
}
assert.equal(Object.values(words).filter(r=>r.question).length,9);
const add=(w,base,op,d,parts)=>{
  assert(words[base],base);
  assert(affixes[op],op);
  const known=words[w];
  const meaning=examples[w] || d || affixes[op]+' · '+words[base].d;
  const row=words[w]??={d:meaning,group:'Производные',theme:words[base].theme};
  if(known?.base)assert.equal(known.base,base);
  Object.assign(row,{base,op,parts:parts || [base,op],derived:!known&&!examples[w]&&!d});
};
const attach=(w,s)=>add(w+s,w,'-'+s);
for(const v of activeVs)for(const s of suffix){attach(v,s);attach(v+s,'ам')}
for(const a of list('adjectives')){
  attach(a,'ал');attach(a+'ал','ам');attach(a,'у');
  add(a.replace(/[аэиоу]/,v=>v+v),a,'долгота');
}
for(const n of list('nouns')){
  const link=/[аэиоу]$/.test(n);
  if(!words[n+'ам']?.base)attach(n,'ам');
  add(n+(link?'л':'')+'ун',n,'-ун',null,link?[n,'-л-','-ун']:null);
}
attach('наа','у');
const pronouns=activeRoots.filter(w=>words[w].group==='Местоимения');
for(const [w,standard] of Object.entries({имэ:'ии',амэ:'аа',умэ:'уу',омэ:'оо',эмэ:'ээ',авэ:'ааа'})){
  words[w]={d:words[standard].d,group:'Ясные формы',theme:'Местоимения',alias:standard};
  if(w!=='авэ')words[w].parts=[w[0],'-мэ'];
  pronouns.push(w);
}
for(const w of pronouns)add('сул'+w,w,'сул-',({и:'мой',а:'твой',ила:'наш с тобой',инэ:'наш без тебя',ии:'наш',имэ:'наш',у:'его',о:'её'})[w],['сул-',w]);
const nums=['нэ',...list('digits')];
list('rankSuffixes').slice(1).forEach((s,i)=>{
  const factor=10**(i+1);
  affixes['-'+s]='разряд × '+factor;
  list('digits').forEach((w,k)=>{add(w+s,w,'-'+s,'число '+(k+1)*factor);nums.push(w+s)});
});
for(const w of [...nums,'эмки'])add(w+'вэ',w,'-вэ',w==='эмки'?'сколько раз':'повторений · '+words[w].d.slice(6));
assert.deepEqual(new Set(Object.keys(words)),new Set(activeInv));
for(const [w,row] of Object.entries(words)){
  assert(row.d && row.theme && [...w].every(c=>sounds[c]),w);
  if(row.base && row.op!=='долгота')assert.equal(row.parts.join('').replaceAll('-',''),w);
}
const ext={};
const font=read('checks/make_extended_font.py');
const notes=Object.fromEntries([...read('Письмо/Имена.js').matchAll(/^  "?([^\s":]+)"?: \["[^"]*", "([^"]+)"\]/gm)].map(([,s,d])=>[s,d]));
for(const [,s,letter] of font.matchAll(/^    "([^"]+)": \("([а-я])", "/gm))ext[s]={letter,d:notes[s]};
const ipa='aɛioupbtkvsmnrl';
for(const [,pair] of font.matchAll(/"([^"]{2})": "\w+\.join"/g)){
  const s=[...pair].join('͡');
  ext[s]={pair,d:notes[s]||'Два звука под общей дугой'};
}
assert.equal(Object.keys(ext).length,48);
assert(Object.values(ext).every(x=>x.d));
const lore=phono.split('## Домен силы')[1].split('## Примеры композиции')[0].split('\n')
  .filter(line=>line.trim()).map(line=>clean(line.split('[[')[0]));
const en=JSON.parse(read('Атлас/en.json'));
const glosses={
  'действие':'action','исток движения':'start of motion','движущая сила':'driving force','память о прежнем':'memory of the past',
  'идти':'walk','сила':'force','вперёд':'forward','ночь':'night','спад, покой':'decline, rest','вода':'water','рост':'growth',
  'полнота':'fullness','жизнь':'life','материя':'matter','действие, хват':'action, grasp','извне':'from outside',
  'давать':'give','форма действия':'form of action','вспышка, свет':'flash, light','исток':'origin','тело':'body',
  'внутреннее':'inner life','форма':'form','разум':'mind','явь':'reality','дух':'spirit','связь':'connection',
  'намерение':'intention','неизвестный исход':'unknown outcome','движение':'motion','порядок':'order','явленность':'manifestation',
  'незримая сила':'unseen force','память':'memory','чувство':'feeling','за гранью':'beyond','вне себя':'outside oneself',
  'тьма, глубина':'darkness, depth','неизвестное':'unknown','желание':'desire','будущее':'future','новое':'new',
  'воздух':'air','твердь':'ground','старое':'old','вершина':'peak','огонь':'fire','хват':'grip','свет':'light',
  'внешний мир':'outside world','низ':'below','очаг':'hearth','вещество':'substance','желать':'desire',
  'вовне':'outward','благо':'goodness','основа':'foundation','не-':'negation','холод':'cold',
  'образ звука, приходящего по воздуху':'Sound travels through air.',
  'образ внимания к звуку; значение закреплено словарём':'Attention to sound. The dictionary supplies the meaning.',
  'то, что слышно':'What can be heard.','голос может звучать и без слов':'A voice can be heard even without words.'
};
for(const r of Object.values(words)){
  if(!r.detail||r.detail.includes('#')||r.detail.startsWith('домен'))continue;
  r.detailEn=glosses[r.detail]||r.detail.replace(/\(([^)]+)\)/g,(_,s)=>{
    assert(glosses[s],s);
    return '('+glosses[s]+')';
  });
  assert(!/[а-я]{3}/i.test(r.detailEn),r.detailEn);
}
for(const w of Object.keys(sounds))assert(en['@'+w],w);
for(const w of Object.keys(ext))assert(en['~'+w],w);
for(const [w,label] of Object.entries(affixes)){
  if(label.includes('×'))en[w]=label.replace('разряд','place value');
  assert(en[w],w);
}
for(const [w,r] of Object.entries(words)){
  assert(en[r.group]&&en[r.theme],w);
  if(r.alias)en[w]=en[r.alias];
  if(r.d.startsWith('число '))en[w]=r.d.replace('число ','number ');
  if(r.d.startsWith('повторений · '))en[w]=r.d.replace('повторений','repetitions');
  if(r.derived)en[w]=en[r.op]+' · '+en[r.base];
  assert(en[w]&&!en[w].includes('undefined'),w);
}
const data={words,sounds,shapes,affixes,ext,ipa,letters,lore,en};
globalThis.window={LAIU:data};
await import('../Атлас/graph.js');
const {nodes,route,roman}=globalThis.laiuGraph;
const reached=new Set(['мэли']);
for(const id of reached){
  const n=nodes.get(id);
  assert(n.ru && n.english && n.notes.every(pair=>pair.every(Boolean)),id);
  for(const e of n.edges){
    assert(nodes.get(e.id).edges.some(back=>back.id===id),id);
    reached.add(e.id);
  }
}
assert.equal(reached.size,nodes.size);
for(const [a,b,rel] of [['нулун','ну','base'],['нулун','-л-','operator'],['нулун','-ун','operator'],
  ['пиас','-ас','operator'],['-ас','ас','homograph'],['мэли','!л','evokes'],['лип','+липервичная сила','motif'],
  ['мэли','=ли','tie'],['=ли','@и','letter'],['мэли','мил','related']]){
  assert(nodes.get(a).edges.some(e=>e.id===b&&e.rel===rel),a+' / '+b);
}
assert(!nodes.get('мэли').edges.some(e=>['ли','+липервичная сила'].includes(e.id)));
assert(!nodes.get('пиас').edges.some(e=>e.id==='ас'));
assert(!nodes.get('эмас').edges.some(e=>['ас','-ас','эм'].includes(e.id)));
assert(nodes.get('эмас').edges.some(e=>e.id==='эм-'));
assert(nodes.get('киив').edges.some(e=>e.id==='=ии'));
assert(!nodes.get('киив').edges.some(e=>e.id==='=ки'));
assert.equal(route('нулун','пэлун').length,3);
assert.deepEqual(route('мэли','нулун',true).map(p=>p.id),['мэли',':привязанность','-ун','нулун']);
assert.deepEqual(route('@и','@л',true),[]);
assert.equal(roman('мэли'),'meli');
assert.equal(new Set(activeInv.map(roman)).size,activeInv.length);
console.log(nodes.size,'nodes,',Array.from(nodes.values()).reduce((s,n)=>s+n.edges.length,0)/2,'links');
const file='Атлас/data.js';
const output='window.LAIU = '+JSON.stringify(data)+';\n';
if(process.argv.includes('--check'))assert(read(file)===output,'Обнови индекс командой node checks/atlas.mjs');
else writeFileSync(file,output);
// Exercise the offline scripts in the same order as in the HTML. This checks
// markup and actions only. Font shaping and actual layout have separate tests.
if(process.argv.includes('--check')){
  const events={},elements={};
  const document={
    documentElement:{style:{setProperty(){}}},
    getElementById(id){return elements[id]??={setAttribute(){},focus(){}}},
    fonts:{addEventListener(){}},
    addEventListener(k,f){events[k]=f},
    querySelector(){return null},querySelectorAll(){return []}
  };
  const page=createContext({window:{scrollTo(){}},document,requestAnimationFrame(){},ResizeObserver:class{disconnect(){}}});
  for(const [,file] of read('Атлас/index.html').matchAll(/<script src="([a-z]+\.js)">/g)){
    runInContext(read('Атлас/'+file),page,{filename:file});
  }
  const click=(dataset={},id='')=>events.click({target:{closest(sel){return sel==='button'?{id,dataset}:null}}});
  for(const lang of ['ru','en']){
    assert.equal(document.documentElement.lang,lang);
    for(const [id,n] of nodes){
      click({id});
      const html=elements.view.innerHTML;
      assert(html.includes('class="core"')&&!html.includes('undefined'),id);
      for(const edge of n.edges)assert(html.includes('data-id="'+edge.id+'"'),id);
    }
    for(const tab of ['signs','dictionary','senses','names','map'])click({tab});
    for(const term of ['moon','луночка','nulun']){
      elements.find.value=term;
      elements.find.oninput();
      assert(elements.results.innerHTML.includes('data-id="нулун"'));
    }
    click({id:'мэли'});click({},'connect');click({id:'нулун'});
    assert(elements.view.innerHTML.includes(':привязанность'));
    click({},'lang');
    assert(elements.view.innerHTML.includes(':привязанность'));
  }
}
console.log('Atlas:',activeRoots.length,'entries,',activeInv.length,'forms,',Object.keys(ext).length,'additional signs and ligatures.');
