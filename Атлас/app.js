(()=>{
const $=id=>document.getElementById(id);
// The adjacent wordmark already gives the name in both languages.
document.querySelector('.brand .glyph')?.setAttribute('aria-hidden','true');
const read=k=>{try{return localStorage.getItem('laiu.'+k)}catch{}};
const save=(k,v)=>{try{localStorage.setItem('laiu.'+k,v)}catch{}};
const requestedLang=new URLSearchParams(window.location?.search).get('lang');
const explicitLang=requestedLang==='ru'||requestedLang==='en';
let english=(explicitLang?requestedLang:read('language'))==='en', tab='net', start='',path=[],alternative=[],filter='',cursor=0,net;
if(explicitLang)save('language',requestedLang);
const t=(ru,en)=>english?roman(en):ru;
const typefaces=Array.from(document.querySelectorAll('#font option'),option=>[option,option.textContent]);
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const labels={
 repeat:'Повтор|Repeated sign',
 net:'Граф|Graph', map:'Карточка|Card', signs:'Буквы|Letters', dictionary:'Слова|Words', senses:'Смыслы|Meanings', names:'Имена|Names',
 change:'Одна замена|One substitution',length:'Долгота|Vowel length',
 word:'Слово|Word',letter:'Буква|Letter',image:'Образ|Image',ipa:'Звук МФА|IPA sound',
 theme:'Раздел|Category',field:'Тема|Topic',motif:'Сочетание|Motif',affix:'Формант|Word building',
 symbol:'Знак|Sign',shape:'Основа знака|Sign based on',extension:'Расширение|Additional sign',
 part:'Звук|Sound',joined:'Соединение|Joined sounds',member:'В группе|In this group',contains:'Входит в|Found in',
 standard:'Краткая форма|Short form',clear:'Ясная форма|Explicit form',base:'Основа|Base',derived:'Производное|Derivative',
 operator:'Образовано с|Formed with',opposite:'Контраст|Contrast',related:'По смыслу|Related',homograph:'Другая роль|Different role',
 evokes:'Образ в слове|Imagery',example:'Пример|Example',component:'Часть образа|Component',combination:'Сочетание|Combination'
};
const tr=k=>labels[k].split('|')[+english];
const kind=n=>words[n.id]?(english?en[words[n.id].group]:words[n.id].group):tr(n.kind);
const gloss=n=>t(n.ru,n.english);
const title=n=>n.label?t(n.label,n.label):gloss(n);
function reading(n){
  if(n.kind==='letter')return '/'+ipa[letters.indexOf(n.label)]+'/';
  if(english)return n.kind==='word'?'['+wordIPA(n.label)+']':'';
  return n.glyph&&n.kind!=='ipa'?roman(n.label):'';
}
const accent=n=>'var(--'+({letter:'blue',image:'amber',affix:'pink',field:'amber',motif:'amber',ipa:'blue',theme:'amber'}[n.kind]||'lilac')+')';
const glyph=n=>n.glyph?'<b class="glyph '+n.kind+'" aria-hidden="true">'+esc(n.glyph)+'</b>':'';
const row=(n,rel)=>'<button class="row" data-id="'+esc(n.id)+'" style="--accent:'+accent(n)+'" title="'+esc(gloss(n))+'">'+glyph(n)+'<span><em>'+esc(rel?tr(rel):kind(n))+'</em><strong>'+esc(title(n))+'</strong>'+(n.label?'<small>'+esc(gloss(n))+'</small>':'')+'</span></button>';
const chip=id=>{const n=nodes.get(id);return '<button data-id="'+esc(id)+'" title="'+esc(gloss(n))+'">'+glyph(n)+esc(title(n))+'</button>'};
const grid=items=>'<div class="grid">'+items.join('')+'</div>';
const all=[...nodes.values()];
function linkedNode(fallback='мэли'){
  try{
    const id=decodeURIComponent(location.hash.slice(1));
    if(!id)return 'мэли';
    if(nodes.has(id))return id;
    // A ligature is a writing sample, not the identically spelled word.
    if(['=ки','=ли','=эм','=вэ','=лу'].includes(id))return '@'+id[1];
  }catch{}
  return fallback;
}
const trail=[linkedNode()];
const current=()=>nodes.get(trail[cursor]);
window.onhashchange=()=>{
  const id=linkedNode(current().id);
  // Back and Forward restore a position. A pasted link starts a new visit
  // even when a search for the second end of a path is pending.
  const position=history.state?.laiuCursor;
  if(Number.isInteger(position)&&trail[position]===id)cursor=position;
  start='';alternative=[];
  choose(id);
};
function choose(id,source='search'){
  if(start){
    path=route(start,id,false,tab==='net'?net?.allows:undefined);
    alternative=route(start,id,true,tab==='net'?net?.allows:undefined);
    if(!path.length&&tab==='net'){net.noRoute(id);return}
    start='';
  }else path=[];
  if(current().id!==id){trail.splice(++cursor);trail.push(id)}
  tab=tab==='map'?'map':'net';filter='';render(source);
}
function render(source){
  const n=current();
  $('results').hidden=true;$('find').value='';
  document.documentElement.lang=english?'en':'ru';
  for(const [option,ru] of typefaces){
    const text=t(ru,option.dataset.en);
    if(option.textContent!==text)option.textContent=text;
  }
  $('lang').textContent=t('EN','RU');
  document.title=t('Laiu · Карта смыслов','Laiu · Meaning map');
  $('font').setAttribute('aria-label',t('Шрифт','Typeface'));
  $('handwriting').title=t('Рукописный сжатый · Flow Narrow','Narrow handwriting · Flow Narrow');
  $('handwriting').setAttribute('aria-label',$('handwriting').title);
  $('lang').title=t('Переключить на английский','Switch to Russian');
  if($('kitTitle'))$('kitTitle').textContent=t('Все разделы','All sections');
  if($('kitHome')?.href){
    const home=new URL($('kitHome').href);
    home.searchParams.set('lang',document.documentElement.lang);
    $('kitHome').href=home.href;
  }
  $('find').placeholder=start?t('С чем связать?','Connect to…'):t('Слово, образ, звук…','Word, image, sound…');
  $('find').setAttribute('aria-label',$('find').placeholder);
  $('nav').innerHTML=['net','map','signs','dictionary','senses','names'].map(k=>'<button data-tab="'+k+'" class="'+(k===tab?'on':'')+'">'+tr(k)+'</button>').join('');
  $('atlas').hidden=tab!=='net';
  document.documentElement.classList.toggle('network',tab==='net');
  $('view').innerHTML=tab==='net'?'':tab==='map'?map(n):browse();
  if(tab==='net'){
    net??=window.createNetwork({$,t,esc,tr,kind,title,reading,gloss,glyph,choose,accent,chip,
      connect(){start=start?'':current().id;path=[];render();if(start)$('find').focus()},
      card(){tab='map';render()},
      clear(){path=[];start='';render()},
      move(step){cursor+=step;path=[];start='';render('search')}});
    net.show(n,{start,path,alternative,cursor,total:trail.length,source});
  }
  try{
    const url=new URL(location.href);
    url.searchParams.delete('history');
    url.searchParams.delete('face');
    if(url.searchParams.has('lang'))url.searchParams.set('lang',document.documentElement.lang);
    url.hash=encodeURIComponent(n.id);
    history.replaceState({laiuCursor:cursor},'',url.href);
  }catch{}
  window.scrollTo(0,0);
  observer.disconnect();
  const g=document.querySelector('.graph');
  if(g)observer.observe(g);
  requestAnimationFrame(draw);
}
const left=['base','operator','component','standard','repeat','letter','part','shape','symbol','image','motif','evokes'];
const right=['homograph','clear','opposite','related','field','derived','combination','example','member','contains','extension','theme','affix','joined','length','change'];
function branch(edges){
  return '<div class="branch">'+edges.map(e=>row(nodes.get(e.id),e.rel)).join('')+'</div>';
}
function map(n){
  const r=words[n.id],ls=[],rs=[];
  for(const order of [left,right]){
    const stack=order===left?ls:rs;
    const groups=order.map(rel=>n.edges.filter(e=>e.rel===rel));
    // Keep at least one of each relationship in the preview of a large family.
    for(const group of groups)if(group.length)stack.push(group.shift());
    stack.push(...groups.flat());
  }
  for(const [a,b] of [[ls,rs],[rs,ls]])while(a.length<Math.min(4,b.length-1))a.push(b.splice(Math.min(4,b.length-1),1)[0]);
  const transcription=reading(n);
  const suffix=!transcription?'':n.kind==='letter'?' '+transcription:' <small>· '+esc(transcription)+'</small>';
  let html='<div class="tools"><button id="prev" '+(!cursor?'disabled':'')+' aria-label="'+t('Назад','Back')+'">‹</button><button id="next" '+(cursor+1===trail.length?'disabled':'')+' aria-label="'+t('Вперёд','Forward')+'">›</button>'+
    '<button id="connect" class="'+(start?'on':'')+'">'+(start?t('Отменить поиск пути','Cancel path'):t('Найти связь','Find path'))+'</button><span class="space"></span><button id="more">'+t('Все связи','All links')+' · '+n.edges.length+'</button></div>';
  if(start)html+='<p class="legend">'+t('Введите второе слово в поиск или выберите карточку.','Search for a second word or pick a card.')+'</p>';
  if(path.length){
    const show=list=>list.map(p=>(p.rel?'<span>'+tr(p.rel)+'</span>':'')+chip(p.id)).join('');
    const same=JSON.stringify(alternative)===JSON.stringify(path);
    html+='<div class="path"><b>'+ (same?t('Смысл и состав','Meaning and structure'):t('Кратчайший путь','Shortest path'))+'</b>'+show(path)+'<button id="close" aria-label="'+t('Скрыть путь','Hide path')+'">×</button></div>';
    if(!same)html+='<div class="path"><b>'+t('Смысл и состав','Meaning and structure')+'</b>'+(alternative.length?show(alternative):'<span>'+t('В карте такой путь не найден.','No such path in this map.')+'</span>')+'</div>';
  }
  html+='<div class="graph"><svg aria-hidden="true"></svg>'+branch(ls.slice(0,4))+'<div class="core" style="--accent:'+accent(n)+'"><small>'+esc(kind(n))+'</small>'+glyph(n)+'<h2>'+esc(title(n))+suffix+'</h2>'+(n.label?'<p>'+esc(gloss(n))+'</p>':'')+
    (r?'<span data-utterance="'+esc(n.label)+'"></span>':'')+'</div>'+branch(rs.slice(0,4))+'</div>';
  const notes=[...n.usage,...n.notes].map(pair=>t(...pair));
  if(r?.detailEn)notes.unshift(t(r.detail,r.detailEn));
  if(r?.derived)notes.unshift(t('Значение выведено по составу.','This reading is inferred from the parts.'));
  if(n.kind==='letter'||n.kind==='image')notes.push(t('Образ помогает запомнить слово. Сам по себе он не задаёт перевод.','Sound imagery is a memory aid. It does not determine the translation.'));
  const parts=r?.question?['эм-',...r.question]:r?.parts;
  if(parts)html+='<div class="path"><b>'+t('Состав','Built from')+'</b>'+parts.map(chip).join('<span>+</span>')+'</div>';
  if(notes.length)html+='<div class="details">'+notes.map(x=>'<p>'+esc(x)+'</p>').join('')+'</div>';
  html+='<div class="jump"><span class="muted">'+t('Попробуйте','Explore')+'</span>'+['нулун','мэли','+липервичная сила','@н','=ии','~ʃ'].filter(id=>nodes.has(id)).map(chip).join('')+'</div>';
  html+='<section id="links"><h2>'+t('Все связи','All links')+'</h2>';
  for(const rel of new Set(n.edges.map(e=>e.rel))){
    const items=n.edges.filter(e=>e.rel===rel);
    html+='<h2 class="muted">'+tr(rel)+' · '+items.length+'</h2>'+grid(items.map(e=>row(nodes.get(e.id))));
  }
  return html+'</section>';
}
function browse(){
  let html='<h1>'+tr(tab)+'</h1>';
  if(tab==='dictionary'){
    const groups=[...new Set(Object.values(words).map(r=>r.group))];
    html+='<div class="tools">'+['',...groups].map(k=>'<button data-group="'+esc(k)+'" class="'+(k===filter?'on':'')+'">'+(k?esc(english?en[k]:k):t('Все','All'))+'</button>').join('')+'</div>';
    const list=all.filter(n=>words[n.id]&&(!filter||words[n.id].group===filter));
    return html+'<h2>'+t('Формы','Forms')+' · '+list.length+'</h2>'+grid(list.map(n=>row(n)));
  }
  html+='<p class="muted">'+({
    signs:t('Выберите букву, чтобы увидеть её образ и слова с ней.','Select a letter to see its imagery and the words that contain it.'),
    names:t('Дополнительные знаки для произношения имён. В рукописи есть не все символы МФА, поэтому для Flow используем печатные знаки Bloom. У Mono свой набор.',
      'Additional signs for sounds in foreign names. Some IPA symbols are missing from the handwriting, so we use Bloom for Flow transcriptions. Mono has its own set.'),
    senses:t('Темы объединяют близкие слова. Образы и сочетания объясняют устройство слов.','Topics group related words. Images and motifs help explain how words are built.')
  })[tab]+'</p>';
  for(const k of {signs:['letter','repeat'],senses:['field','image','motif','affix','theme'],names:['ipa']}[tab]){
    const list=all.filter(n=>n.kind===k);
    if(!list.length)continue;
    html+='<h2>'+tr(k)+' · '+list.length+'</h2>'+grid(list.map(n=>row(n)));
  }
  return html;
}
function draw(){
  const g=document.querySelector('.graph');if(!g)return;
  for(const el of g.querySelectorAll('.glyph')){
    el.style.fontSize='';
    if(el.scrollWidth>el.clientWidth&&el.clientWidth)el.style.fontSize=(parseFloat(getComputedStyle(el).fontSize)*el.clientWidth/el.scrollWidth*.97)+'px';
  }
  const rect=g.getBoundingClientRect(),c=g.querySelector('.core').getBoundingClientRect();
  const mobile=matchMedia('(max-width:500px)').matches;
  g.querySelector('svg').innerHTML=[...g.querySelectorAll('.row')].map(el=>{
    const a=el.getBoundingClientRect(),before=a.left<c.left;
    let x=(before?a.right:a.left)-rect.left,y=a.top+a.height/2-rect.top;
    let u=(before?c.left:c.right)-rect.left,v=c.top+c.height/2-rect.top;
    if(mobile){x=(before?a.right+2:a.left-2)-rect.left;u=c.left+c.width/2-rect.left;v=c.bottom-rect.top}
    const m=(x+u)/2;
    return '<path d="M'+x+' '+y+' C'+m+' '+y+' '+m+' '+v+' '+u+' '+v+'" stroke="'+el.style.getPropertyValue('--accent')+'" opacity=".65" stroke-width="1.6" fill="none"/>';
  }).join('');
}
const observer=new ResizeObserver(()=>requestAnimationFrame(draw));
document.fonts.addEventListener('loadingdone',draw);
const norm=s=>s.toLowerCase().replaceAll('ё','е').trim();
const index=all.map(n=>{
  const terms=[n.label,roman(n.label),n.ru,n.english,roman(n.english)];
  if(n.kind==='letter')terms.push(ipa[letters.indexOf(n.label)]);
  for(const [phrase,ru,en] of words[n.id]?.phrases||[])terms.push(phrase,roman(phrase),ru,en);
  return [n,[...new Set(terms.map(norm))]];
});
function searchKey(value){
  // Accept a pasted transcription, including dots between syllables. Keep
  // isolated IPA symbols available as entries in the Names panel.
  const raw=norm(value).replace(/^\[([^\]]+)\]$|^\/([^/]+)\/$/,'$1$2');
  if(raw==='ɾ')return raw;
  return raw.replaceAll('ɛ','e').replaceAll('ɾ','r')
    .replace(/([aeiou])(ː{1,2})/g,(_,v,length)=>v.repeat(length.length+1))
    .replace(/([aeioupbtkvsmnrl])[.·](?=[aeioupbtkvsmnrl])/g,'$1');
}
function search(){
  const q=searchKey($('find').value),box=$('results');
  box.hidden=!q;if(!q)return;
  const hits=index.map(([n,terms])=>[n,words[n.id] && (norm(n.id)===q || roman(n.id)===q) ? -1 : Math.min(...terms.map(s=>s===q?0:s.startsWith(q)?1:s.includes(q)?2:3))]).filter(([,score])=>score<3).sort((a,b)=>a[1]-b[1]);
  box.innerHTML=hits.slice(0,60).map(([n])=>row(n)).join('')||t('Совпадений нет','No matches');
  if(hits.length>60)box.innerHTML+='<p class="legend">'+t('Уточните запрос','Refine your search')+' · '+hits.length+'</p>';
  box.scrollTop=0;
}
$('find').oninput=search;$('find').onfocus=search;
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'){$('results').hidden=true;if(start){start='';render()}}
  if($('results').hidden)return;
  if(e.target===$('find')&&e.key==='Enter')$('results').querySelector('button')?.click();
  if(['ArrowDown','ArrowUp'].includes(e.key)){
    e.preventDefault();
    if(e.target===$('find'))$('results').querySelector('button')?.focus();
    else (e.key==='ArrowDown'?e.target.nextElementSibling:e.target.previousElementSibling||$('find'))?.focus();
  }
});
document.addEventListener('click',e=>{
  const b=e.target.closest('button');
  if(!e.target.closest('.search'))$('results').hidden=true;
  if(!b)return;
  if(b.dataset.id)return choose(b.dataset.id);
  if(b.dataset.tab){tab=b.dataset.tab;filter='';start=''}
  if(b.dataset.group!==undefined)filter=b.dataset.group;
  if(b.id==='lang'){
    const query=$('find').value;
    const anchor=[...document.querySelectorAll('.grid .row')].find(el=>el.getBoundingClientRect().top>=65);
    const offset=anchor?.getBoundingClientRect().top;
    english=!english;save('language',t('ru','en'));render();
    if(query){$('find').value=query;search()}
    if(anchor&&offset<innerHeight){
      const item=[...document.querySelectorAll('.grid .row')].find(el=>el.dataset.id===anchor.dataset.id);
      if(item)window.scrollBy(0,item.getBoundingClientRect().top-offset);
    }
    return;
  }
  if(b.id==='connect'){start=start?'':current().id;path=[]}
  if(b.id==='close')path=[];
  if(b.id==='more')return $('links').scrollIntoView();
  if(['prev','next'].includes(b.id)){cursor+=b.id==='next'?1:-1;path=[];start=''}
  render();if(start&&tab==='map')$('find').focus();
});
function typeface(){
  const font=$('font').value;
  $('handwriting').setAttribute('aria-pressed',String(font==='FlowNarrow'));
  // Flow lacks 13 of the base IPA symbols. Keep the whole transcription in Bloom.
  const ipaFont=font==='MonoNarrow'?'MonoIPA':'BloomIPA';
  document.documentElement.style.setProperty('--font',font);
  document.documentElement.style.setProperty('--ipa-font',ipaFont);
  draw();net?.redraw();
}
$('font').onchange=()=>{
  save('font',$('font').value);
  typeface();
};
$('handwriting').onclick=event=>{
  event.stopPropagation();
  $('font').value=$('font').value==='FlowNarrow'?'BloomNarrow':'FlowNarrow';
  $('font').onchange();
};
function restoreFont(){
  const saved=new URLSearchParams(window.location?.search).get('face')==='FlowNarrow'?'FlowNarrow':read('font');
  $('font').value=typefaces.some(([o])=>o.value===saved)?saved:'BloomNarrow';
}
window.onpageshow=event=>{
  if(event.persisted){restoreFont();typeface()}
};
restoreFont();
typeface();render();
})();
