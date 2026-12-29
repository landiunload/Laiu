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
const writing=read('Письменность.md');
function letterShapes(section, alphabet){
  const text=writing.split('\n## '+section+'\n')[1]?.split('\n## ')[0];
  assert(text,section);
  const entries=rows(text).slice(2);
  assert.equal(entries.length,alphabet.length,section);
  const result=Object.fromEntries(entries);
  for(const letter of alphabet)assert(result[letter],section+' · '+letter);
  return result;
}
const shapes=letterShapes('Печатные знаки Bloom Narrow',letters);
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
// Attested adverbs, not a licence to invent adverbs for every superlative.
for(const base of ['ваа','вии','то','во']){
  assert(words[base+'у']);
  attach(base,'у');
}
const pronouns=activeRoots.filter(w=>words[w].group==='Местоимения');
for(const [w,standard] of Object.entries({имэ:'ии',амэ:'аа',умэ:'уу',омэ:'оо',эмэ:'ээ',авэ:'ааа'})){
  words[w]={d:words[standard].d,group:'Ясные формы',theme:'Местоимения',alias:standard};
  if(w!=='авэ')Object.assign(words[w],{base:w[0],op:'-мэ',parts:[w[0],'-мэ']});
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
// Reading aids for existing forms. Never create a root or a new analysis here.
const daily=new Map();
for(const cells of rows(read('Слова на каждый день.md'))){
  const [ru,w,english,analysis]=cells;
  if(ru==='Русский'||ru==='---')continue;
  assert(ru && w && english && !daily.has(w),w);
  if(cells.length===3){
    const [adj,noun,...tail]=w.split(' ');
    assert(!tail.length && words[adj] && words[noun],w);
    daily.set(w,{id:noun,ru,english});
    (words[noun].phrases??=[]).push([w,ru,english]);
    continue;
  }
  const entry=words[w];
  assert(cells.length===4 && entry?.derived && !Object.hasOwn(en,w),w);
  const [base,...ops]=analysis.split(' ');
  let head=w;
  while(ops.length){
    const parts=words[head]?.parts;
    assert(parts?.length>1 && ops.length>=parts.length-1,w);
    assert.deepEqual(ops.splice(1-parts.length),parts.slice(1),w);
    head=parts[0];
  }
  assert.equal(head,base,w);
  assert(!words[head].base,'Incomplete derivation: '+w);
  daily.set(w,{id:w,ru,english});
  entry.d=ru;
  en[w]=english;
}
// A gloss on the singular must also reach unlisted regular plurals.
for(const [w,r] of Object.entries(words)){
  if(r.derived && !daily.has(w) && daily.has(r.base))r.d=affixes[r.op]+' · '+words[r.base].d;
}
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
  if(r.derived && !daily.has(w))en[w]=en[r.op]+' · '+en[r.base];
  assert(en[w]&&!en[w].includes('undefined'),w);
}
const data={words,sounds,shapes,affixes,ext,ipa,letters,lore,en};
const graph=createContext({window:{LAIU:data}});
runInContext(read('Атлас/graph.js'),graph,{filename:'graph.js'});
const {nodes,route,roman,wordIPA,edges,splits}=graph.laiuGraph;
assert.equal(nodes.size,1067);
assert.equal(edges.length,7775);
assert.equal(edges.some(e=>e.rel==='tie'||e.inverse==='tie'),false);
for(const pair of ['ки','ли','эм','вэ','лу'])assert.equal(nodes.has('='+pair),false);
const reached=new Set(['мэли']);
for(const id of reached){
  const n=nodes.get(id);
  assert(n.ru && n.english && n.notes.every(pair=>pair.every(Boolean)),id);
  for(const e of n.edges){
    const link=edges[e.key];
    const forward=link.a===id;
    assert.equal(forward?link.b:link.a,e.id);
    assert.equal(forward?link.rel:link.inverse,e.rel);
    assert(nodes.get(e.id).edges.some(back=>back.id===id&&back.key===e.key),id);
    reached.add(e.id);
  }
}
assert.equal(reached.size,nodes.size);
{
  assert.equal(Object.keys(shapes).length,15);
  for(const [letter,description] of Object.entries(shapes)){
    const notes=nodes.get('@'+letter).notes;
    assert(notes.some(([ru,en])=>ru==='Bloom Narrow · '+description &&
      /^Bloom Narrow · [A-Z]/.test(en) && !en.includes('undefined')),letter);
    assert(!notes.some(([ru,en])=>ru.includes('Hand')||en.includes('Hand')),letter);
  }
  for(const [letter,ru,en] of [['б','влево','left'],['о','вправо','right'],['в','бант','bow']]){
    assert(nodes.get('@'+letter).notes.some(([a,b])=>a.includes(ru)&&b.includes(en)),letter);
  }
}
assert.equal(Object.values(ext).filter(r=>r.pair).length,8);
for(const [sign,r] of Object.entries(ext)){
  const node=nodes.get('~'+sign);
  assert.equal(node.glyph,sign);
  const targets=r.pair?[...r.pair].map(s=>ipa.includes(s)?'@'+letters[ipa.indexOf(s)]:'~'+s):['@'+r.letter];
  assert.deepEqual(Array.from(node.edges.filter(e=>e.rel===(r.pair?'part':'shape')),e=>e.id),targets,sign);
}
for(const [a,b,rel] of [['нулун','ну','base'],['нулун','-л-','operator'],['нулун','-ун','operator'],
  ['пиас','-ас','operator'],['-ас','ас','homograph'],['мэли','!л','evokes'],['лип','+липервичная сила','motif'],
  ['мэли','@л','letter'],['мэли','@и','letter'],['мэли','мил','related']]){
  assert(nodes.get(a).edges.some(e=>e.id===b&&e.rel===rel),a+' / '+b);
}
assert(!nodes.get('мэли').edges.some(e=>['ли','+липервичная сила'].includes(e.id)));
assert(!nodes.get('пиас').edges.some(e=>e.id==='ас'));
assert(!nodes.get('эмас').edges.some(e=>['ас','-ас','эм'].includes(e.id)));
assert(nodes.get('эмас').edges.some(e=>e.id==='эм-'));
assert(nodes.get('киив').edges.some(e=>e.id==='=ии'));
assert(!nodes.get('киив').edges.some(e=>e.id==='=ки'));
assert.equal(route('нулун','пэлун').length,3);
for(const [v,n] of [['но','нори'],['мил','милри'],['рэл','рэлри'],['нэм','нэмри'],['мэу','мэури']]){
  assert.equal(en[v],'to '+en[n]);
  assert.equal(words[n].base,v);
}
assert(splits.get('милур').some(([a,b])=>a==='мил'&&b==='ур'));
assert.deepEqual(Array.from(route('мэли','нулун',true),p=>p.id),['мэли',':привязанность','-ун','нулун']);
assert.deepEqual(Array.from(route('@и','@л',true)),[]);
assert.equal(roman('мэли'),'meli');
assert.equal(roman('Мил, мэли.'),'Mil, meli.');
assert.equal(roman('Проверь перевод'),'Проверь перевод');
for(const [word,sound] of [['мэли','mɛ.li'],['эмкуа','ɛm.ku.a'],['киив','kiːv'],['ааа','aːː'],
  ['боа','bo.a'],['иииу','iːː.u'],['рэн','rɛn'],['нулун','nu.lun']])assert.equal(wordIPA(word),sound,word);
assert.equal(new Set(activeInv.map(roman)).size,activeInv.length);
for(const [w,r] of Object.entries(words)){
  for(const syllable of wordIPA(w).split('.'))
    assert.match(syllable,/^[pbtkvsmnrl]?[aɛiou]ː{0,2}[pbtkvsmnrl]?$/,w);
  for(const p of r.parts||[])assert(nodes.get(w).edges.some(e=>e.id===p),w+' / '+p);
  for(const c of letters)assert.equal(nodes.get(w).edges.some(e=>e.id==='@'+c&&e.rel==='letter'),w.includes(c));
}
assert(!nodes.get('долгота').edges.some(e=>e.id==='ии'));
assert(nodes.get('но').edges.some(e=>e.id==='!н:ночь'));
assert(!nodes.get('но').edges.some(e=>e.id==='!н'));
assert(!nodes.get('ул').edges.some(e=>e.id==='!л'));
assert.equal(words.ваау.base,'ваа');
assert.equal(words.вииу.base,'вии');
assert.deepEqual(structuredClone(splits.get('ила')),[['и','ла'],['ил','а']]);
assert.deepEqual(Array.from(route('ну','нуу',false,e=>e.layer==='length'),p=>p.id),['ну','нуу']);
assert.deepEqual(Array.from(route('ну','нуу',true,e=>e.layer==='length')),[]);
// Independent cross-product oracle for all pairs, including repeated tokens.
const collapsed=activeInv.map(w=>[...w].filter((c,i)=>!('аэиоу'.includes(c)&&w[i-1]===c)).join(''));
const pairs=new Set();
for(const e of edges)if(['length','change'].includes(e.layer))pairs.add([e.layer,...[e.a,e.b].sort()].join('/'));
let splitCount=0;
for(const [i,a] of activeInv.entries())for(const [j,b] of activeInv.entries()){
  if(words[a+b]){
    splitCount++;
    assert(splits.get(a+b).some(([x,y])=>a===x&&b===y));
  }
  if(i>=j)continue;
  if(collapsed[i]===collapsed[j])assert(pairs.delete(['length',...[a,b].sort()].join('/')));
  if(a.length===b.length&&[...a].filter((c,k)=>b[k]!==c).length===1)
    assert(pairs.delete(['change',...[a,b].sort()].join('/')));
}
assert.equal(pairs.size,0);
assert.equal(splitCount,[...splits.values()].flat().length);
const file='Атлас/data.js';
const output='window.LAIU = '+JSON.stringify(data)+';\n';
if(process.argv.includes('--check'))assert(read(file)===output,'Обнови индекс командой node checks/atlas.mjs');
else writeFileSync(file,output);
console.log('Atlas:',activeRoots.length,'entries,',activeInv.length,'forms,',Object.keys(ext).length,'additional signs and ligatures.');

console.log('Studio',nodes.size,'nodes,',Array.from(nodes.values()).reduce((s,n)=>s+n.edges.length,0)/2,'links');
// Exercise the offline scripts in the same order as in the HTML. This checks
// markup and actions only. Font shaping and actual layout have separate tests.
if(process.argv.includes('--check')){
  const events={},elements={};
  let strokes=0;
  const classList={toggle(){},contains(){return false}};
  const element=()=>({setAttribute(){},focus(){},addEventListener(){},classList,children:[],lastElementChild:{},
    getContext(){return {setTransform(){},moveTo(){},lineTo(){},stroke(){strokes++},beginPath(){}}},clientWidth:960,clientHeight:640});
  const document={
    documentElement:{style:{setProperty(){}},classList},createElement:element,
    getElementById(id){return elements[id]??=element()},
    fonts:{addEventListener(){}},
    addEventListener(k,f){events[k]=f},
    querySelector(){return null},querySelectorAll(){return []}
  };
  const page=createContext({window:{scrollTo(){},location:{search:""}},URLSearchParams,document,devicePixelRatio:1,matchMedia:()=>({addEventListener(){}}),
    requestAnimationFrame(){},ResizeObserver:class{
      constructor(callback){this.notify=callback}
      disconnect(){}
      observe(target){target.resize=this.notify}
    }});
  for(const [,file] of read('Атлас/index.html').matchAll(/<script src="([a-z]+\.js)">/g)){
    runInContext(read('Атлас/'+file),page,{filename:file});
  }
  const click=(dataset={},id='')=>events.click({target:{closest(sel){return sel==='button'?{id,dataset}:null}}});
  // The initial ResizeObserver delivery follows the synchronous first draw.
  // Never rasterize thousands of edges twice for the same size and density.
  const sky=elements.sky,first=strokes;
  assert(first>0);
  sky.resize();
  assert.equal(strokes,first);
  sky.clientWidth=0;
  sky.resize();
  assert.equal(strokes,first);
  sky.clientWidth=720;
  sky.resize();
  assert.equal(sky.width,720);
  assert.equal(strokes,first); // same cached line width
  page.devicePixelRatio=2;
  sky.resize();
  assert.equal(sky.width,1440);
  assert.equal(strokes,first);
  sky.clientWidth=4096;
  sky.clientHeight=3072;
  sky.resize();
  assert.equal(strokes,2*first); // a different line width
  sky.clientHeight=640;
  page.devicePixelRatio=1;
  sky.clientWidth=960;
  sky.resize();
  assert.equal(strokes,3*first);
  const layout=page.atlasLayout;
  const {nodes,edges,splits,roman,wordIPA}=page.laiuGraph;
  const activeInv=Object.keys(page.window.LAIU.words);
  assert.equal(activeInv.length,2136);
  assert.equal(nodes.size,2374);
  assert.equal(edges.length,16879);
  // Check clearance at both scales, including the radius changes between
  // a group of word families and the single entries that follow it.
  function checkSpacing(items,minDistance){
    for(let i=0;i<items.length;i++){
      const a=items[i];
      for(let j=0;j<i;j++){
        const b=items[j],distance=minDistance(a,b)-.001001;
        assert((a.x-b.x)**2+(a.y-b.y)**2 >= distance**2);
      }
    }
  }
  checkSpacing(layout.base.disks,(a,b)=>a.r+b.r+12);
  for(const disk of layout.base.disks)checkSpacing(disk.points,()=>28);
  // A slot that loses on score today can win later. Independently try
  // every tangency, both across radius changes and in a uniform group.
  function checkNearest(items,gap,aspect){
    const placed=[];
    for(const item of items){
      const score=(x,y)=>((x-items[0].x)/aspect)**2+(y-items[0].y)**2;
      const chosen=score(item.x,item.y);
      for(const p of placed)for(let k=0;k<32;k++){
        const a=2*Math.PI*k/32,d=p.r+item.r+gap;
        const x=p.x+d*Math.cos(a),y=p.y+d*Math.sin(a);
        if(score(x,y)+1e-6>=chosen)continue;
        assert(placed.some(q=>Math.hypot(q.x-x,q.y-y)<q.r+item.r+gap-.001),
          'Skipped a closer free position for '+(item.id||item.key));
      }
      placed.push(item);
    }
  }
  checkNearest(layout.base.disks,12,1.35);
  const imagery=layout.base.disks.find(d=>d.key==='image');
  checkNearest(imagery.points.map(p=>({...p,r:14})),5,1);
  const checkEnglish=(html,source)=>{
    const text=html.replace(/<b class="glyph [^"]+"[^>]*>[^<]*<\/b>/g,'').replace(/<[^>]+>/g,'');
    assert(!/[а-яё]/i.test(text),'Cyrillic text in '+source+': '+text.slice(0,120));
    for(const [,value] of html.matchAll(/(?:title|aria-label)="([^"]*)"/g))
      assert(!/[а-яё]/i.test(value),'Cyrillic label in '+source+': '+value);
  };
  const allLayers=new Set(edges.map(e=>e.layer));
  const all=layout.select('ну',allLayers,0);
  assert.equal(all.positions.size,nodes.size);
  assert.equal(all.paths.length,edges.length);
  for(const a of all.points)for(const b of all.points)if(a!==b)assert(Math.hypot(a.x-b.x,a.y-b.y)>20,'Overlap: '+a.id+' / '+b.id);
  for(const layer of allLayers){
    const view=layout.select('ну',new Set([layer]),0);
    assert.equal(view.paths.length,edges.filter(e=>e.layer===layer).length);
    assert(view.paths.every(p=>p.a&&p.b&&p.e.layer===layer));
  }
  const one=layout.select('мэли',allLayers,1);
  const two=layout.select('мэли',allLayers,2);
  assert.equal(one.points.length,new Set(nodes.get('мэли').edges.map(e=>e.id)).size+1);
  for(const p of one.points)for(const e of nodes.get(p.id).edges)assert(two.positions.has(e.id));
  for(const [w,options] of splits)assert.equal(layout.boundaries(w).points.length,1+2*options.length);
  for(const lang of ['ru','en']){
    assert.equal(document.documentElement.lang,lang);
    assert.equal(document.title,lang==='ru'?'Laiu · Карта смыслов':'Laiu · Meaning map');
    assert.equal(elements.kitTitle.textContent,lang==='ru'?'Все разделы':'All sections');
    click({tab:'net'});
    assert(elements.toolbar.innerHTML.includes('data-act="layers"'));
    click({tab:'map'});
    for(const [id,n] of nodes){
      click({id});
      const html=elements.view.innerHTML;
      assert(html.includes('class="core"')&&!html.includes('undefined'),id);
      if(lang==='en')checkEnglish(html,id);
      for(const edge of n.edges)assert(html.includes('data-id="'+edge.id+'"'),id);
      if(n.kind==='letter')assert(html.includes('Bloom Narrow · '),id);
    }
    click({tab:'names'});
    assert(elements.view.innerHTML.includes(lang==='ru'?'для Flow':'for Flow'));
    for(const family of ['Bloom','Mono'])assert(elements.view.innerHTML.includes(family));
    assert.equal(elements.view.innerHTML.includes('Extended'),false);
    click({tab:'signs'});
    assert.equal(elements.view.innerHTML.includes('Compact'),false);
    for(const tab of ['signs','dictionary','senses','names','map']){
      click({tab});
      if(lang==='en')checkEnglish(elements.view.innerHTML,tab);
    }
    if(lang==='en'){
      const latin='aeioupbtkvsmnrl';
      for(const word of activeInv){
        const key=[...word].map(c=>latin[letters.indexOf(c)]).join('');
        assert.equal(roman(word),key);
        for(const query of new Set([key,key.replaceAll('e','ɛ').replaceAll('r','ɾ'),'['+wordIPA(word)+']'])){
          elements.find.value=query;
          elements.find.oninput();
          const html=elements.results.innerHTML;
          assert.equal(/data-id="([^"]+)"/.exec(html)?.[1],word,query);
          checkEnglish(html,query);
        }
      }
    }
    for(const term of ['moon','луночка','nulun']){
      elements.find.value=term;
      elements.find.oninput();
      assert(elements.results.innerHTML.includes('data-id="нулун"'));
    }
    for(const [term,id] of [['доверие','рэлри'],['listener','бисур'],['нар ил','ил'],
      ['холодная вода','ил'],['cold water','ил'],['звездочка','арилун'],['memories','роумам']]){
      elements.find.value=term;
      elements.find.oninput();
      assert(elements.results.innerHTML.includes('data-id="'+id+'"'),term);
    }
    click({id:'ил'});
    assert(elements.view.innerHTML.includes(lang==='ru'?'холодная вода':'cold water'));
    click({id:'арилун'});
    assert(elements.view.innerHTML.includes(lang==='ru'?'Сделай паузу':'Pause after it'));
    for(const [w,{id,ru,english}] of daily){
      for(const query of [w,roman(w),ru,english]){
        elements.find.value=query;
        elements.find.oninput();
        assert(elements.results.innerHTML.includes('data-id="'+id+'"'),query+' / '+id);
      }
    }
    click({id:'мэли'});click({},'connect');click({id:'нулун'});
    assert(elements.view.innerHTML.includes(':привязанность'));
    if(lang==='en')checkEnglish(elements.view.innerHTML,'path');
    click({},'lang');
    assert(elements.view.innerHTML.includes(':привязанность'));
  }
}
