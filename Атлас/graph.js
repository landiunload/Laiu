// IDs distinguish a spelling, a sound, a meaning, a written ligature and an affix.
const {words,sounds,shapes,affixes,ext,ipa,letters,lore,en} = window.LAIU;
const nodes=new Map();
const strokes={л:'Two lines meet in a lower loop.',р:'An open spiral curls inward like an unseen force.',т:'A straight top and tight lower curl suggest order.',к:'A diagonal rises into a loop.',с:'A diagonal links two layers of earth.',б:'An arch opens to the right, leaving space for air.',п:'A tall, narrow loop resembles a flame.',н:'A small loop flows into a wave.',в:'A shoot rises from a low loop.',м:'An open bowl suggests fullness.'};
function make(id,kind,label,ru,english,glyph=''){
  if(nodes.has(id)||!ru||!english)throw Error('Missing or duplicate entry '+id);
  nodes.set(id,{id,kind,label,ru,english,glyph,edges:[],notes:[]});
}
function pair(a,b,relation,inverse=relation){
  const A=nodes.get(a),B=nodes.get(b);
  if(!A||!B)throw Error(a+' / '+b);
  if(A===B||A.edges.some(e=>e.id===b&&e.rel===relation))return;
  A.edges.push({id:b,rel:relation});
  B.edges.push({id:a,rel:inverse});
}
for(const [w,r] of Object.entries(words))make(w,'word',w,r.d.replaceAll('\x60',''),en[w],w);
for(const [l,meaning] of Object.entries(sounds)){
  make('@'+l,'letter',l,meaning,en['@'+l],l);
  const a=meaning.split(/[·,]/)[0].trim(),b=en['@'+l].split(/[·,]/)[0].trim();
  make('!'+l,'image','',a,b);
  pair('@'+l,'!'+l,'image','symbol');
  if(shapes[l])nodes.get('@'+l).notes.push([shapes[l],strokes[l]]);
  for(const count of [2,3]){
    const form=l.repeat(count);
    make('='+form,'repeat',form,count===2?'Одна дуга · два звука':'Две дуги · три звука',
        count===2?'One arc · two sounds':'Two arcs · three sounds',form);
    pair('='+form,'@'+l,'letter','repeat');
    nodes.get('='+form).notes.push(['Дуга отмечает повтор внутри слова, в том числе на стыке морфем. Сама по себе дуга не задаёт значения.',
      'An arc marks repetition within a word, including across a morpheme boundary. An arc alone does not determine meaning.']);
  }
}
for(const [s,d] of Object.entries(affixes)){
  make(s,'affix',s==='долгота'?'ː':s,d,en[s],s==='долгота'?'ии':s.replaceAll('-',''));
  for(const l of new Set(s==='долгота'?'иуаоэ':s.replaceAll('-','')))pair(s,'@'+l,'letter','affix');
}
const phoneId=s=>ipa.includes(s)?'@'+letters[ipa.indexOf(s)]:'~'+s;
for(const [s,r] of Object.entries(ext)){
  make('~'+s,'ipa',s,r.d,en['~'+s],s);
  if(r.letter)pair('~'+s,'@'+r.letter,'shape','extension');
  else for(const q of r.pair)pair('~'+s,phoneId(q),'part','joined');
}
const ties=['ки','ли','эм','вэ','лу'];
for(const t of ties){
  make('='+t,'tie',t,'Связка двух знаков','Two signs in one ligature',t);
  for(const l of t)pair('='+t,'@'+l,'letter','tie');
}
for(const [w,r] of Object.entries(words)){
  const theme='#'+r.theme;
  if(!nodes.has(theme))make(theme,'theme','',r.theme==='Единицы (1–9)'?'Цифры':r.theme,en[r.theme]);
  pair(w,theme,'theme','member');
  for(const l of new Set(w))pair(w,'@'+l,'letter','contains');
  if(r.alias)pair(w,r.alias,'standard','clear');
  if(r.question||w==='эмки'){
    pair(w,'эм-','operator','derived');
    for(const p of r.question||[])pair(w,p,'component','combination');
  }
  if(r.base)pair(w,r.base,'base','derived');
  if(r.detail?.includes(' + '))for(const item of r.detail.split(' + ')){
    const p=item.split(' ')[0];
    if(sounds[p])pair(w,'!'+p,'evokes','example');
    else if(words[p] && p!==r.base && !affixes['-'+p])pair(w,p,'component','combination');
  }
  for(const op of r.parts||[])if(affixes[op])pair(w,op,'operator','derived');
  const units=w.match(/(.)\1*/gu);
  for(const u of units)if(u.length>1)pair(w,'='+u,'repeat','contains');
  for(let i=0;i<units.length-1;i++){
    const t=units[i]+units[i+1];
    if(ties.includes(t)){pair(w,'='+t,'tie','contains');i++}
  }
}
// Only documented combinations have a semantic reading. Written substrings alone never create one.
const readings=[
 ['лип лиси лиил лик','ли','первичная сила','primal force','The link л and the origin и evoke a source of power in these four words.'],
 ['мэру','ру','движение к цели','motion towards a goal','Desire turns towards an unknown outcome, with ру suggesting movement.'],
 ['ролу роки','ро','возвращение','return','The image of return connects going back and doing something again.'],
 ['ло лэ лу нэлу','л','время','time','The vowels mark decline, the present boundary and forward movement. In нэлу, нэ rules out every occasion.'],
 ['мэви','мэ','множество','plurality','A group and the idea of smallness point to each member taken separately.'],
 ['эла','','','','Alternatives are narrowed to one choice.'],
 ['бу','','','','Only the group immediately to the left is restricted.'],
 ['ним','им','условие','condition','The initial н suggests absence in a condition seen as unreal.'],
 ['нэо нэлу','нэ','отсутствие','absence','In нэо, an absence of continuation combines with the fading phase о.'],
 ['сэ','','','','The body or object takes centre stage. The action comes from outside.'],
 ['рэн','эн','источник','source','The force р specifies the source of a passive action.'],
 ['мэн','эн','источник','source','The initial м of мит, “speak”, marks the source of a report.'],
 ['ила инэ','','','','In ила, л connects the speaker and listener. In инэ, нэ excludes the listener.'],
 ['ас -ас','','','','The independent marker ас identifies a direct object. The suffix -ас forms an instrument. Both evoke a concrete object.'],
 ['то во том вом тоу воу','','','','The forms contrast a nearby reference with one farther away. Their endings mark number or place.'],
 ['мали малу','ал','благо','goodness','Both evoke fullness and goodness. The final и begins a meeting, while у carries a kind act forward.'],
 ['лоло лэлэ лулу','','','','Repeating a tense syllable places the event close to the present.'],
 ['луви вилу','лу','время','time','In луви, smallness applies to duration. In вилу, it applies to frequency.'],
 ['сул-','','','','An object, growth and a link to the owner combine in сул-.'],
 ['-мэ авэ','','','','The м points to a group. In polite авэ the в highlights the listener’s presence.'],
 ['мэли мил','','','','In мэли, feeling turns outward and connects with an origin. Мил shares the images of feeling and connection.'],
 ['пэ пи пэлун','','','','The light of п links the eye and sight. The final э of пэ evokes the outside world.'],
 ['-ун нулун пэлун','','','','Growth and care meet the calm of night. A linking л follows a vowel.']
];
if(lore.length!==readings.length)throw Error('Review sound symbolism');
const anchors='первич мэру ролу грамматические Мэви эла бу ним нэо сэ рэн мэн ила ас указательных мали слога луви сул- -мэ мэли пэ -ун'.split(' ');
readings.forEach(([items,form,ru,english,note],i)=>{
  if(!lore[i].includes(anchors[i]))throw Error('Check reading for '+items);
  const id='+'+form+ru;
  if(form&&!nodes.has(id)){
    make(id,'motif',form,ru,english,form);
    for(const l of form)pair(id,'@'+l,'letter','motif');
  }
  for(const w of items.split(' ')){
    nodes.get(w).notes.push([lore[i],note]);
    if(form)pair(w,id,'motif','member');
  }
});
for(const [w,parts] of Object.entries({лоло:'ло',лулу:'лу',лэлэ:'лэ',вилу:'ви лу',луви:'лу ви',мэви:'-мэ ви',мали:'ал',малу:'ал',нэлу:'нэ лу',ним:'им'}))
  for(const p of parts.split(' '))pair(w,p,'component','combination');
pair('-л-','-л','homograph');
nodes.get('эм-').notes.push(['В вопросительном слове э и м передают желание узнать неизвестное. Отдельная частица эм стоит в конце общего вопроса.',
  'In question words, э and м evoke a wish to know the unknown. The independent particle эм ends a yes-or-no question.']);
const fields=[
 ['ночное небо','night sky','ну ари боа нуу нулун'],
 ['свет','light','ар лап пи пэ пэлун аруу'],
 ['вода','water','ил или нум'],
 ['время и повтор','time and repetition','лури ло лу лэ лоло лулу лэлэ ролу нэлу катии вилу луви'],
 ['слышать и говорить','hearing and speech','мон бэ би бис мит митум рис тим'],
 ['привязанность','affection','мил мэли вим мэло рэл -ун'],
 ['чувство и память','feeling and memory','мэу нэм мэло ми мири ро ра рари'],
 ['движение','motion','ки киур киив кири роки ру ник куа'],
 ['собеседники','conversation','и а ила инэ мали малу'],
 ['сравнение','comparison','ув ов нал эн долгота'],
 ['выбор','choice','эла эу на бу'],
 ['передача','transfer','кэ му сум си сул- куа эн'],
 ['ответ','answer','ла ли эм лам лим'],
 ['количество','quantity','ам мэви иам нэ эмки -ам'],
 ['возможность и воля','possibility and intention','лип ми мэру эли тал тил'],
 ['действие и результат','action and result','ко ка тиа нэо ри -ум'],
 ['сила','power','лип лик лиси лиил ликал'],
 ['человек','person','ир ур ор иру ирам'],
 ['размер','size','ви ва виал ваал'],
 ['температура','temperature','пар нар парал нарал']
];
for(const [ru,english,items] of fields){
  const id=':'+ru;make(id,'field','',ru,english);
  for(const w of items.split(' '))pair(w,id,'field','member');
}
for(const [a,b] of [['ви','ва'],['ул','ол'],['ал','эл'],['пар','нар'],['ли','ла'],['ув','ов'],['то','во'],['ила','инэ'],['сиу','носу'],['ни','бо'],['тиа','нэо'],['лоло','лулу'],['ло','лу']])pair(a,b,'opposite');
for(const [a,b] of [['бис','би'],['ми','мири'],['вим','мил'],['мэли','мил'],['пэ','пи'],['или','ил'],['мут','му'],['ир','иру'],['ки','роки'],['мон','митум'],['ла','лам'],['ли','лим'],['вилу','луви'],['мали','малу']])pair(a,b,'related');
for(const [id,n] of nodes)if(n.kind==='affix'&&words[n.glyph])pair(id,n.glyph,'homograph');
const semanticRelations=new Set(['opposite','related','field','member','base','derived','operator','component','combination','motif','clear','standard']);
function route(from,to,meaningOnly=false){
  const seen=new Map([[from,null]]), queue=[from];
  for(let i=0;i<queue.length&&!seen.has(to);i++){
    const here=queue[i];
    for(const e of nodes.get(here).edges)if(!seen.has(e.id)){
      if(meaningOnly&&(!semanticRelations.has(e.rel)||nodes.get(here).kind==='theme'))continue;
      seen.set(e.id,{from:here,rel:e.rel});queue.push(e.id);
    }
  }
  const path=[];
  if(!seen.has(to))return path;
  for(let id=to;id;id=seen.get(id)?.from)path.unshift({id,rel:seen.get(id)?.rel});
  return path;
}
function roman(label){
  return [...label].map(l=>letters.includes(l)?ipa[letters.indexOf(l)].replace('ɛ','e'):l).join('');
}
globalThis.laiuGraph={nodes,route,roman};
