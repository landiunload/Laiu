window.createNetwork=function({$,t,esc,tr,kind,title,reading,gloss,glyph,choose,accent,chip,connect,card,clear,move}){
  const layers={
    form:['Состав и формы','Word structure','#a34149','Основа, состав, показатель или вариант формы.','Base, component, marker or variant.'],
    sense:['Смысл и контраст','Meaning and contrast','#90601f','Тематическая связь или сопоставление по словарю.','Topic or contrast based on dictionary meanings.'],
    image:['Образы звуков','Sound imagery','#a14c20','По разборам в лексике и фоносемантике. Образ не определяет перевод.','From lexical and sound imagery notes. An image does not determine a translation.'],
    letter:['Вхождение букв','Letters in words','#14755c','Буква встречается в записи. Порядок и повторы смотри в слове.','The spelling contains this letter. See the word for order and repetition.'],
    script:['Письмо и МФА','Script and IPA','#166784',
      'Дуги повтора и начертания дополнительных звуков.',
      'Repetition arcs and extended signs.'],
    catalog:['Разделы словаря','Dictionary groups','#414985','Раздел исходного слова в словаре, включая его производные.','Dictionary section of the original entry, including derived forms.'],
    role:['Разные роли одной записи','Shared spelling','#704097','Написание совпадает, грамматические роли различаются.','Identical spelling in different grammatical roles.'],
    length:['Потеря долготы','Lost vowel length','#b12528','Если убрать повторы гласных, записи совпадут. Это модель, без проверки на слушателях.','The words coincide if repeated vowels collapse. This is a model, without listener data.'],
    change:['Замена одного знака','One substitution','#2f67ab','Две записи одинаковой длины различаются в одной позиции.','Two equal-length spellings differ at one position.']
  };
  const presets={all:Object.keys(layers),meaning:['form','sense','image'],writing:['letter','script','role'],risk:['length']};
  const colors=Object.fromEntries(Object.entries(layers).map(([k,a])=>[k,a[2]]));
  const counts={};
  for(const e of edges)counts[e.layer]=(counts[e.layer]||0)+1;
  Object.assign(colors,{boundary:'#af432d',join:'#397341'});
  const candidates=[...splits.keys()].sort((a,b)=>splits.get(b).length-splits.get(a).length||a.localeCompare(b,'ru'));
  let enabled=new Set(presets.all),depth=0,scene,lastKey='',current,state,useSemantic=true,hidden=false,split=false;
  const allows=e=>enabled.has(e.layer);
  const name=k=>t(layers[k][0],layers[k][1]);
  const proof=k=>t(layers[k][3],layers[k][4]);
  const dot=k=>'<i style="--tone:'+colors[k]+'"></i>';
  const action=(code,text,on=false,tip='')=>'<button data-act="'+code+'" class="'+(on?'active':'')+'"'+(tip?' title="'+tip+'" aria-label="'+tip+'"':'')+'>'+text+'</button>';
  const fmt=n=>n.toLocaleString(t('ru','en'));
  const panel=$('inspector'),box=$('atlas');
  const short=s=>({
    'Состояние, восприятие и речь':'Восприятие и речь','Движение и повседневные занятия':'Действия',
    'Служебные слова счёта':'Счёт','Слова места и указания':'Указание','Места, вещи и понятия':'Вещи и места',
    'States, perception and speech':'States and speech','Motion and everyday actions':'Actions',
    'Places, things and ideas':'Places and things','Place and reference':'Reference'
  })[s]||s;
  function tooltip(n){
    const rel=current.edges.filter(x=>x.id===n.id&&scene.keys.has(x.key)).map(e=>tr(e.rel));
    return glyph(n)+'<strong>'+esc(title(n))+'</strong><small>'+esc(n.label?gloss(n):kind(n))+'</small><small>'+esc(rel.join(' · ')||kind(n))+'</small>';
  }
  $('tools').innerHTML=action('minus','−')+'<button id="scale" data-act="fit"></button>'+action('plus','+')+action('fit','⛶')+action('center','◎')+'<button data-act="wide"></button>';
  const renderer=window.atlasRenderer($('sky'),{t,title,tr,colors,short,tooltip,pick:id=>{
    if(split)split=false;
    choose(id,'plot');
  }});
  function toolbar(){
    const labels=[t('Уменьшить','Zoom out'),t('Вписать граф','Fit graph'),t('Увеличить','Zoom in'),t('Вписать граф','Fit graph'),t('К выбранному узлу','Centre selection'),t('Скрыть или вернуть карточку','Toggle details')];
    [...$('tools').children].forEach((el,i)=>{el.title=labels[i];el.setAttribute('aria-label',labels[i])});
    $('tools').lastElementChild.textContent=hidden?t('Детали','Details'):t('Шире','Widen');
    $('sky').setAttribute('aria-label',t('Граф. Масштаб плюс и минус, перемещение стрелками, обзор нулём.','Graph. Plus and minus to zoom, arrows to pan, zero to fit.'));
    $('toolbar').innerHTML='<div class="modes">'+[t('Весь граф','All nodes'),t('1 шаг','1 hop'),t('2 шага','2 hops')].map((s,i)=>action('depth'+i,s,!split&&depth===i&&!state.path.length&&(i||enabled.size===presets.all.length))).join('')+'</div>'+
      action('layers',t('Слои','Layers')+' · '+enabled.size,!$('layers').hidden)+
      action('risk',t('Долгота','Length'),!split&&enabled.size===1&&enabled.has('length'))+
      action('split',t('Стыки','Splits'),split)+
      (split?'<select id="whole" aria-label="'+t('Целое слово','Whole word')+'">'+candidates.map(w=>'<option '+(w===current.id?'selected ':'')+'value="'+w+'">'+esc(title(nodes.get(w)))+' · '+splits.get(w).length+'</option>').join('')+'</select>':'')+
      '<span class="spacer"></span><span class="status"><b>'+fmt(scene.points.length)+'</b> '+t('узлов','nodes')+' · <b>'+fmt(scene.paths.length)+'</b> '+t('связей','links')+'</span>';
    $('layers').innerHTML='<div class="line"><strong>'+t('Показывать связи','Show relationships')+'</strong><span class="push"></span>'+action('layers','×',false,t('Закрыть','Close'))+'</div>'+
      '<div class="line">'+action('all',t('Все','All'))+action('meaning',t('Смысл и состав','Meaning & form'))+action('writing',t('Письмо','Script'))+'</div>'+
      Object.keys(layers).map(k=>'<label title="'+proof(k)+'"><input type="checkbox" value="'+k+'" '+(enabled.has(k)?'checked':'')+'>'+dot(k)+name(k)+'<small class="push">'+fmt(counts[k])+'</small></label>').join('')+
      '<small>'+t('Оставь один слой или совмести несколько.','Select a single layer or combine several.')+'</small>';
  }
  function status(msg=''){
    const mobile=matchMedia('(max-width:760px)').matches;
    const empty=!scene.positions.has(current.id);
    const info=msg||(split?t('Без пробела · ','No space · ')+candidates.length+t(' форм',' forms'):state.start?t('Выбери второй узел или найди его в поиске','Select a second node or use search'):empty?t('Выбор вне слоя. Нажми на узел графа.','Selection outside layer. Pick a visible node.'):
      state.path.length?t('Путь по выбранным слоям','Path through active layers'):enabled.size===1?name([...enabled][0]):'');
    $('hud').innerHTML=(mobile?'<span>'+fmt(scene.points.length)+' '+t('узлов','nodes')+' · '+fmt(scene.paths.length)+' '+t('связей','links')+'</span>':'')+(info?'<span class="important">'+esc(info)+'</span>':'');
  }
  function pathView(){
    const path=useSemantic&&state.alternative.length?state.alternative:state.path;
    return '<div class="evidence"><div class="line"><b>'+t('Маршрут','Path')+'</b><span class="push"></span>'+action('close','×',false,t('Убрать путь','Clear path'))+'</div><div class="actions">'+
      action('short',t('Кратчайший','Shortest'),path===state.path)+(state.alternative.length?action('sem',t('Смысл и состав','Meaning & form'),path===state.alternative):'')+'</div>'+
      (!state.alternative.length?'<small>'+t('Связь по смыслу и составу в этих слоях не найдена.','No meaning or structure path in these layers.')+'</small>':'')+
      '<div class="trace">'+path.map(p=>(p.rel?'<span>'+tr(p.rel)+' · '+name(edges[p.key].layer)+'</span>':'')+chip(p.id)).join('')+'</div></div>';
  }
  function linkRow(e){
    const n=nodes.get(e.id),layer=edges[e.key].layer;
    const detail=layer==='change'?difference(title(current),title(n)):layer==='length'?title(n).replace(/([иуэоаiaeou])\1+/g,'$1'):tr(e.rel);
    return '<button class="edge" data-id="'+esc(n.id)+'" title="'+esc(detail+' · '+gloss(n))+'">'+dot(layer)+'<strong>'+esc(title(n))+'<small>'+esc(detail)+(n.label?' · '+esc(gloss(n)):'')+'</small></strong>'+glyph(n)+'</button>';
  }
  function difference(a,b){
    for(let i=0;i<a.length;i++)if(a[i]!==b[i])return (i+1)+t('-я буква',' · position')+'  '+a[i]+' / '+b[i];
  }
  function inspector(){
    if(hidden){panel.innerHTML='';return}
    const n=current,r=words[n.id],style=atlasLayout.styles.get(n.id);
    const parts=r?.question?['эм-',...r.question]:r?.parts;
    const related=n.edges.filter(e=>scene.keys.has(e.key));
    const details=r?.detailEn?t(r.detail,r.detailEn):'';
    const pronunciation=reading(n);
    const level=state.path.length?pathView():'';
    const back=action('prev','‹',false,t('Назад','Back')),ahead=action('next','›',false,t('Вперёд','Forward'));
    panel.innerHTML='<div class="cap">'+(state.cursor?back:'')+(state.cursor+1<state.total?ahead:'')+esc(kind(n))+'<span class="push"></span>'+
      (matchMedia('(max-width:760px)').matches?action('expand',panel.classList.contains('expanded')?'⌄':'⌃',false,t('Размер карточки','Resize details')):'')+
      action('wide','×',false,t('Скрыть','Hide'))+'</div>'+
      '<div class="head" style="--tone:'+style.color+'">'+glyph(n)+'<div><h2>'+esc(title(n))+' <small>'+esc(pronunciation)+'</small></h2>'+(n.label?'<p>'+esc(gloss(n))+'</p>':'')+
      (r?'<span data-utterance="'+esc(n.label)+'"></span>':'')+'</div></div>'+
      '<div class="actions">'+action('connect',state.start?t('Отменить','Cancel'):t('Найти связь','Find path'))+action('card',t('Карточка','Open card'))+action('depth1',t('Рядом','Nearby'))+'</div>'+level+
      (parts?'<div class="path">'+parts.map(chip).join('<span>+</span>')+'</div>':'')+
      (details?'<div class="analysis">'+esc(details)+'</div>':'')+
      (r?.derived?'<p class="note">'+t('Чтение выведено из состава.','Reading inferred from its parts.')+'</p>':'')+
      n.usage.map(a=>'<p class="note">'+esc(t(...a))+'</p>').join('')+
      (n.notes.length?'<details><summary>'+t('Почему так','Why this form')+'</summary>'+n.notes.map(a=>'<p>'+esc(t(...a))+'</p>').join('')+'</details>':'')+
      (splits.has(n.id)?'<details '+(split?'open':'')+'><summary>'+t('Где может исчезнуть пробел','Possible missing spaces')+' · '+splits.get(n.id).length+'</summary><small>'+t('Совпадает только запись. Грамматическую допустимость нужно проверять отдельно.','Only the spelling matches. Grammatical validity requires a separate check.')+'</small>'+
        splits.get(n.id).map(([a,b])=>'<div class="path">'+chip(a)+' + '+chip(b)+'</div><small>'+esc(gloss(nodes.get(a))+' · '+gloss(nodes.get(b)))+'</small>').join('')+action('split',split?t('Вернуться к связям','Back to links'):t('Показать стыки','Show splits'))+'</details>':'')+
      (split?'':'<h3>'+t('Связи на графе','Links in view')+' · '+related.length+' / '+n.edges.length+'</h3>'+
      (related.length?'':action('all',t('Вернуть все слои','Show all layers')))+
      Object.keys(layers).map(k=>{
        const list=related.filter(e=>edges[e.key].layer===k);
        if(!list.length)return '';
        return '<details '+(list.length<=18||enabled.size===1?'open':'')+'><summary style="color:'+colors[k]+'">'+name(k)+' · '+list.length+'</summary><small>'+proof(k)+'</small>'+list.map(linkRow).join('')+'</details>';
      }).join(''));
    panel.scrollTop=0;
  }
  function show(n,s){
    current=n;state=s;
    if(s.start||s.path.length||!splits.has(n.id))split=false;
    if(s.source)hidden=false;
    const path=s.path.length&&useSemantic&&s.alternative.length?s.alternative:s.path;
    const key=JSON.stringify([[...enabled],depth,split,depth||split?n.id:'',path.map(p=>p.key),path[0]?.id]);
    const rebuild=key!==lastKey;
    if(rebuild){
      lastKey=key;
      if(split)scene=atlasLayout.boundaries(n.id);
      else{
        scene=atlasLayout.select(n.id,enabled,depth,path);
        scene.radial=depth&&!path.length;
        scene.trace=path.length?path:null;
        scene.keys=new Set(scene.paths.map(p=>p.e.key));
        scene.pairs=!depth&&!path.length&&enabled.size===1&&['length','role'].includes([...enabled][0]);
        scene.local=Boolean(depth||path.length||scene.pairs);
        if(!scene.local)scene.overviewKey=key;
      }
    }
    toolbar();status();inspector();
    renderer.load(scene,current.id,rebuild);
    if(!scene.local&&s.source==='search')renderer.center(n.id);
  }
  function noRoute(id){
    $('results').hidden=true;$('find').value='';
    status(t('Нет пути в этих слоях до ','No path in these layers to ')+title(nodes.get(id)));
  }
  function filter(){
    if(!enabled.size)enabled=new Set(presets.all);
    split=false;depth=0;$('layers').hidden=true;clear();
  }
  $('toolbar').onchange=e=>{if(e.target.id==='whole')choose(e.target.value,'plot')};
  $('layers').onchange=e=>{
    const v=e.target.value;
    if(e.target.checked)enabled.add(v);else enabled.delete(v);
    if(!enabled.size){e.target.checked=true;enabled.add(v);return}
    split=false;depth=0;clear();
  };
  panel.onpointerover=e=>{const el=e.target.closest('.edge');if(el)renderer.preview(el.dataset.id)};
  panel.onpointerout=e=>{if(e.target.closest('.edge'))renderer.preview('')};
  box.addEventListener('click',e=>{
    e.stopPropagation();
    $('results').hidden=true;
    const b=e.target.closest('button');
    if(!b){if(!$('layers').hidden&&!e.target.closest('#layers')){$('layers').hidden=true;toolbar()}return}
    if(b.dataset.id){split=false;choose(b.dataset.id);return}
    const cmd=b.dataset.act;
    if(cmd==='layers'){$('layers').hidden=!$('layers').hidden;toolbar();return}
    if(cmd==='split'){
      split=!split;depth=0;hidden=false;$('layers').hidden=true;
      enabled=new Set(presets.all);
      if(split&&!splits.has(current.id)){clear();split=true;choose('ила','plot')}
      else clear();
      return;
    }
    if(presets[cmd]){
      enabled=new Set(cmd==='risk'&&enabled.size===1&&enabled.has('length')?presets.all:presets[cmd]);filter();return;
    }
    if(cmd.startsWith('depth')){
      split=false;
      depth=Number(cmd.at(-1));
      if(depth===0||!scene.positions.has(current.id))enabled=new Set(presets.all);
      $('layers').hidden=true;clear();renderer.reset();return;
    }
    switch(cmd){
      case 'prev':move(-1);break;
      case 'next':move(1);break;
      case 'expand':panel.classList.toggle('expanded');inspector();break;
      case 'wide':hidden=!hidden;toolbar();inspector();break;
      case 'connect':connect();break;
      case 'card':card();break;
      case 'plus':renderer.zoom(1.38);break;
      case 'minus':renderer.zoom(1/1.38);break;
      case 'fit':renderer.reset();break;
      case 'center':
        if(!scene.positions.has(current.id)){enabled=new Set(presets.all);filter()}
        renderer.center(current.id);break;
      case 'close':clear();break;
      case 'short':case 'sem':useSemantic=cmd==='sem';show(current,{...state,source:''});break;
    }
  });
  document.addEventListener('keydown',e=>{
    if(box.hidden)return;
    if(e.key==='Escape'){
      if(!$('layers').hidden){$('layers').hidden=true;toolbar()}
      else if(state.path.length)clear();
    }
    if(e.key==='/'&&e.target!==$('find')){e.preventDefault();$('find').focus()}
  });
  matchMedia('(max-width:760px)').addEventListener('change',()=>{if(current){inspector();status()}});
  return {show,noRoute,allows,redraw:renderer.refresh};
};
