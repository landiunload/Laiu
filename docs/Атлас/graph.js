// IDs distinguish a spelling, a sound, a meaning, a repeated sign and an affix.
const {words,sounds,shapes,affixes,ext,ipa,letters,lore,en} = window.LAIU;
const nodes=new Map();
const printStrokes={
  а:'A tall arch with a rounded top.',
  э:'A wavy line crosses a vertical stroke.',
  и:'Two strokes spread downward from a loop at the top.',
  о:'The curve opens to the right.',
  у:'A sharp point sits below a teardrop loop.',
  п:'A sharp tip sits to the left of the loop. The right stroke descends to the baseline.',
  б:'The curve opens to the left.',
  т:'One corner on the left and another higher on the right. The strokes cross at the bottom.',
  к:'Two diagonals meet in a loop on the right.',
  в:'Two loops form a bow.',
  с:'A curve joins two corners at the top. The strokes cross at the bottom.',
  м:'One loop above the crossbar. The lower stroke runs along the baseline to the right.',
  н:'A curve rises from the left loop to the right stem.',
  р:'A loop closes below the arch.',
  л:'A single vertical stroke joins the upper and lower loops.'
};
function make(id,kind,label,ru,english,glyph=''){
  if(nodes.has(id)||!ru||!english)throw Error('Missing or duplicate entry '+id);
  nodes.set(id,{id,kind,label,ru,english,glyph,edges:[],notes:[],usage:[]});
}
const edges=[];
function pair(a,b,relation,inverse=relation){
  const A=nodes.get(a),B=nodes.get(b);
  if(!A||!B)throw Error(a+' / '+b);
  if(A===B||A.edges.some(e=>e.id===b&&e.rel===relation))return;
  const key=edges.length;
  edges.push({a,b,rel:relation,inverse,key});
  A.edges.push({id:b,rel:relation,key});
  B.edges.push({id:a,rel:inverse,key});
}
for(const [w,r] of Object.entries(words))make(w,'word',w,r.d.replaceAll('\x60',''),en[w],w);
for(const [l,meaning] of Object.entries(sounds)){
  make('@'+l,'letter',l,meaning,en['@'+l],l);
  const a=meaning.split(/[·,]/)[0].trim(),b=en['@'+l].split(/[·,]/)[0].trim();
  make('!'+l,'image','',a,b);
  pair('@'+l,'!'+l,'image','symbol');
  nodes.get('@'+l).notes.push(['Bloom Narrow · '+shapes[l],'Bloom Narrow · '+printStrokes[l]]);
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
  make(s,'affix',s==='долгота'?'ː':s,d,en[s],s==='долгота'?'':s.replaceAll('-',''));
  for(const l of new Set(s==='долгота'?'иуаоэ':s.replaceAll('-','')))pair(s,'@'+l,'letter','affix');
}
const phoneId=s=>ipa.includes(s)?'@'+letters[ipa.indexOf(s)]:'~'+s;
for(const [s,r] of Object.entries(ext)){
  make('~'+s,'ipa',s,r.d,en['~'+s],s);
  if(r.letter)pair('~'+s,'@'+r.letter,'shape','extension');
  else for(const q of r.pair)pair('~'+s,phoneId(q),'part','joined');
}
for(const [w,r] of Object.entries(words)){
  const usage=nodes.get(w).usage;
  if(r.op==='-ун')usage.push(['Ласковое обращение. Сделай паузу после него. Малый размер передаёт отдельное слово ви.','An affectionate form of address. Pause after it. Use a separate ви for small size.']);
  for(const [phrase,ru,english] of r.phrases||[])usage.push([phrase+' — '+ru,phrase+' — '+english]);
  const theme='#'+r.theme;
  if(!nodes.has(theme))make(theme,'theme','',r.theme==='Единицы (1–9)'?'Числа':r.theme,r.theme==='Единицы (1–9)'?'Numbers':en[r.theme]);
  pair(w,theme,'theme','member');
  for(const l of new Set(w))pair(w,'@'+l,'letter','contains');
  if(r.alias)pair(w,r.alias,'standard','clear');
  if(r.question||w==='эмки'){
    pair(w,'эм-','operator','derived');
    for(const p of r.question||[])pair(w,p,'component','combination');
  }
  if(r.base)pair(w,r.base,'base','derived');
  if(r.detail?.includes(' + '))for(const [i,item] of r.detail.split(' + ').entries()){
    const p=item.split(' ')[0];
    if(sounds[p]){
      let id='!'+p;
      const meaning=item.match(/\((.+)\)/)?.[1];
      // Bare letters in a segmentation do not assert a particular reading.
      if(!meaning)continue;
      if(meaning!==nodes.get(id).ru){
        const contextual=id+':'+meaning;
        if(!nodes.has(contextual)){
          make(contextual,'image','',meaning,r.detailEn.split(' + ')[i].match(/\((.+)\)/)[1]);
          pair('@'+p,contextual,'image','symbol');
        }
        id=contextual;
      }
      pair(w,id,'evokes','example');
    }
    else if(words[p] && p!==r.base && !affixes['-'+p])pair(w,p,'component','combination');
  }
  for(const op of r.parts||[])if(affixes[op])pair(w,op,'operator','derived');
  const units=w.match(/(.)\1*/gu);
  for(const u of units)if(u.length>1)pair(w,'='+u,'repeat','contains');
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
for(const [w,parts] of Object.entries({том:'то',вом:'во',аруу:'ар',мии:'ми',вио:'ви',рэн:'эн',мэн:'эн',ила:'и а',инэ:'и',ааму:'=аа -у',иииу:'=иии -у',ооу:'=оо -у'}))
  for(const p of parts.split(' '))pair(w,p,'component','combination');
for(const [a,b] of [['том','вом'],['тоу','воу'],['боу','ниу'],['ину','эну'],['нуу','аруу'],['вииу','ваау']])pair(a,b,'opposite');
nodes.get('долгота').notes.push(['В превосходной степени удлиняется первая гласная прилагательного. Дуга повтора встречается и в других формах.','The superlative lengthens the first vowel of an adjective. Repetition arcs occur in other forms too.']);
pair('-л-','-л','homograph');
for(const [w,images] of Object.entries({
  'мил':['м:чувство'],'-ун':['у','н:ночь'],'рэн':['р:сила'],'ув':['у'],'ов':['о'],
  'сэ':['с:тело','э:извне'],'мали':['м:полнота'],'малу':['м:полнота'],'-ас':['а:вершина','с:материя']
}))for(const image of images)pair(w,'!'+image,'evokes','example');
nodes.get('эм-').notes.push(['В вопросительном слове э и м передают желание узнать неизвестное. Отдельная частица эм стоит в конце общего вопроса.',
  'In question words, э and м evoke a wish to know the unknown. The independent particle эм ends a yes-or-no question.']);
const fields=[
 ['ночное небо','night sky','ну ари боа нуу нулун ариам арилун'],
 ['свет','light','ар лап пи пэ пэлун аруу'],
 ['вода','water','ил или нум нумри нумас нумив нумум'],
 ['за столом','at the table','ву вус вури вуив вуас вуум нум ил нумас'],
 ['сон и отдых','sleep and rest','но нори ноур ноив ноас нуу'],
 ['мастерская','workshop','ко коур коив коас коум кори коэвэ'],
 ['зрение и восприятие','sight and perception','пэ пи пири пиур пиум пиас пиив рис рисри рисум'],
 ['время и повтор','time and repetition','лури ло лу лэ лоло лулу лэлэ ролу нэлу катии вилу луви'],
 ['слышать и говорить','hearing and speech','мон бэ би бири биум биур бис бисри бисур мит митри митур митум рис тим'],
 ['привязанность','affection','мил милри мэли вим мэло рэл рэлри -ун'],
 ['чувство и память','feeling and memory','мэу мэури нэм нэмри мэло мэлори ми мири ро рори роум ра рари'],
 ['движение','motion','ки киур киив кири роки рокири рокиур ру рури ник куа'],
 ['собеседники','conversation','и а ила инэ мали малу'],
 ['сравнение','comparison','ув ов нал эн долгота'],
 ['выбор','choice','эла эу на бу'],
 ['передача','transfer','кэ кэур кэум му муур муум муив сум сумур си сул- куа эн'],
 ['ответ','answer','ла ли эм лам лим'],
 ['количество','quantity','ам мэви иам нэ эмки -ам'],
 ['возможность и воля','possibility and intention','лип ми мэру эли тал тил'],
 ['действие и результат','action and result','ко ка тиа нэо ри -ум'],
 ['сила','power','лип лик лиси лиил ликал'],
 ['человек','person','ир ур ор иру ирам'],
 ['размер','size','ви ва виал ваал'],
 ['температура','temperature','пар нар парал нарал']
 ,['место и направление','location and direction','ин ба бо ни куа ину эну боу ниу тоу воу эмбо эмкуа эмэн']
 ,['указание','demonstratives','то во том вом тоу воу']
 ,['степень признака','degree of a quality','ааму иииу мии вио ваау вииу ооу ув ов нал долгота']
 ,['вложение','embedded clauses','тэ эт тэр']
 ,['связь событий','linking events','риа луа оту каи эна эни им ним на']
 ,['участники действия','participants in an action','сэ рэн ас сии наа мут']
 ,['строение числа','number structure','па ит тэл -м -ми -к -ки -л -ли']
 ,['модальность и побуждение','modality and commands','мо эли тал тил']
];
for(const [ru,english,items] of fields){
  const id=':'+ru;make(id,'field','',ru,english);
  for(const w of items.split(' '))pair(w,id,'field','member');
}
for(const [a,b] of [['ви','ва'],['ул','ол'],['ал','эл'],['пар','нар'],['ли','ла'],['ув','ов'],['то','во'],['ила','инэ'],['сиу','носу'],['ни','бо'],['тиа','нэо'],['лоло','лулу'],['ло','лу']])pair(a,b,'opposite');
for(const [a,b] of [['бис','би'],['ми','мири'],['вим','мил'],['мэли','мил'],['пэ','пи'],['или','ил'],['мут','му'],['ир','иру'],['ки','роки'],['мон','митум'],['ла','лам'],['ли','лим'],['вилу','луви'],['мали','малу']])pair(a,b,'related');
for(const [id,n] of nodes)if(n.kind==='affix'&&words[n.glyph])pair(id,n.glyph,'homograph');
// Synthetic contrast tests never imply shared meaning.
const lengthGroups=new Map(), slots=new Map(),splits=new Map();
for(const w of Object.keys(words)){
  // Keep the ordered pair together. It is not a derivation or a parse.
  for(let i=1;i<w.length;i++){
    const a=w.slice(0,i),b=w.slice(i);
    if(words[a]&&words[b]){
      if(!splits.has(w))splits.set(w,[]);
      splits.get(w).push([a,b]);
    }
  }
  const key=w.replace(/([иуэоа])\1+/g,'$1');
  if(!lengthGroups.has(key))lengthGroups.set(key,[]);
  const group=lengthGroups.get(key);
  for(const other of group)pair(other,w,'length');
  group.push(w);
  for(let i=0;i<w.length;i++){
    const mask=w.slice(0,i)+'*'+w.slice(i+1);
    if(!slots.has(mask))slots.set(mask,[]);
    for(const other of slots.get(mask))pair(other,w,'change');
    slots.get(mask).push(w);
  }
}
const layerFor={theme:'catalog',field:'sense',related:'sense',opposite:'sense',
  base:'form',operator:'form',standard:'form',component:'form',
  evokes:'image',image:'image',motif:'image',letter:'letter',
  part:'script',shape:'script',repeat:'script',homograph:'role',
  length:'length',change:'change'};
for(const e of edges){
  e.layer=layerFor[e.rel];
  if(!e.layer)throw Error('Missing layer '+e.rel);
}
function route(from,to,meaningOnly=false,allowed=()=>true){
  if(!nodes.has(from)||!nodes.has(to))return [];
  const seen=new Map([[from,null]]), queue=[from];
  for(let i=0;i<queue.length&&!seen.has(to);i++){
    const here=queue[i];
    for(const e of nodes.get(here).edges)if(!seen.has(e.id)){
      const link=edges[e.key];
      if(!allowed(link))continue;
      if(meaningOnly&&(!['sense','form','image'].includes(link.layer)||
         ['letter','repeat'].includes(nodes.get(e.id).kind)||['letter','repeat'].includes(nodes.get(here).kind)))continue;
      seen.set(e.id,{from:here,rel:e.rel,key:e.key});queue.push(e.id);
    }
  }
  const path=[];
  if(!seen.has(to))return path;
  for(let id=to;id;id=seen.get(id)?.from)path.unshift({id,rel:seen.get(id)?.rel,key:seen.get(id)?.key});
  return path;
}
function roman(label){
  // Only rewrite Laiu tokens. A missed Russian translation must remain detectable.
  return label.replace(/[а-яё]+/gi,word=>{
    const lower=word.toLowerCase();
    if(![...lower].every(c=>letters.includes(c)))return word;
    return [...lower].map((c,i)=>{
      const latin=ipa[letters.indexOf(c)].replace('ɛ','e');
      return c===word[i]?latin:latin.toUpperCase();
    }).join('');
  });
}
function wordIPA(word){
  // Vowel length counts beats. A single consonant starts the following syllable,
  // while a pair splits across the boundary (Фонология.md, «Структура слога»).
  return roman(word).replaceAll('e','ɛ')
    .replace(/([aɛiou])\1+/g,(run,v)=>v+'ː'.repeat(run.length-1))
    .replace(/([aɛiou]ː*)([pbtkvsmnrl]{0,2})(?=[aɛiou])/g,
      (_,v,between)=>v+(between.length===2?between[0]+'.'+between[1]:'.'+between));
}
globalThis.laiuGraph={nodes,edges,route,roman,wordIPA,lengthGroups,splits};
