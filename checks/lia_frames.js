// Semantic frames from the optional model. Only the dictionary supplies the
// words, and both readings describe the same frame the grammar reader saw.
window.LiaFrames=(()=>{
  'use strict';
  const allowed=w=>Object.hasOwn(window.LAIU.words,w) && !window.LiaCoach.restricted(w);
  const roles={'Существительные':'noun','Прилагательные':'quality','Глаголы':'verb'};
  const tidy=s=>s.trim().toLowerCase().replace(/ +/g,' ');
  const names={и:['я','I'],а:['ты','you']};
  const nounForms={
    вубан:['кошка','a cat','кошку'], вумипо:['котёнок','a kitten','котёнка'],
    вабум:['собака','a dog','собаку'], пипу:['кролик','a rabbit','кролика'],
    випику:['светлячок','a firefly','светлячка'],ир:['человек','a person','человека'],
    купива:['машина','a machine','машину'],мэпабу:['стихотворение','a poem'],
    тасон:['книга','a book','книгу'],пулипу:['варежка','a mitten','варежку'],
    ари:['звезда','a star','звезду'],ну:['луна','the moon','луну'],ар:['солнце','the sun'],боа:['небо','the sky'],
    нувэ:['море','the sea'],тив:['сад','the garden'],ти:['дерево','a tree'],
    биван:['гитара','the guitar','гитару'],мэра:['сказка','a fairy tale','сказку'],
    вэви:['животное','an animal'],или:['река','the river','реку']
  };
  // First/second person and third person singular. Other verbs and ambiguous
  // inflections get a labelled, word-by-word reading instead of a guessed ending.
  const verbs={
    мил:['люблю','любишь','любит','love','loves'],
    ми:['хочу','хочешь','хочет','want','wants'],
    пи:['вижу','видишь','видит','see','sees'],
    би:['слышу','слышишь','слышит','hear','hears'],
    бис:['слушаю','слушаешь','слушает','listen to','listens to'],
    та:['знаю','знаешь','знает','know','knows'],
    тим:['понимаю','понимаешь','понимает','understand','understands'],
    ро:['помню','помнишь','помнит','remember','remembers'],
    мэти:['представляю','представляешь','представляет','imagine','imagines'],
    нум:['пью','пьёшь','пьёт','drink','drinks'],
    ву:['ем','ешь','ест','eat','eats'],
    тули:['пишу','пишешь','пишет','write','writes'],
    но:['сплю','спишь','спит','sleep','sleeps'],
    ко:['делаю','делаешь','делает','make','makes'],
    пэтис:['замечаю','замечаешь','замечает','notice','notices'],
    вукон:['расту','растёшь','растёт','grow','grows'],
    буван:['дышу','дышишь','дышит','breathe','breathes']
  };
  const special={
    'be':'ри','is':'ри','are':'ри','am':'ри','like':'мил','love':'мил','listen to':'бис',
    'listen':'бис','think about':'тэбун','talk about':'мит','speak about':'мит',
    'walk to':'ки','go to':'ки','walk':'ки','live in':'вэри','be in':'ри',
    'want to see':'ми пи','want to hear':'ми би','want to listen to':'ми бис',
    'want to eat':'ми ву','want to drink':'ми нум','want to know':'ми та'
  };
  let dictionary;
  function index(){
    if(dictionary)return dictionary;
    const table=new Map();
    for(const [w,row] of Object.entries(window.LAIU.words)){
      if(!allowed(w))continue;
      const role=roles[row.group] || (row.op==='-ам'?'noun':'');
      if(!role)continue;
      const gloss=window.LAIU.en[w].split(' · ')[0].replace(/^to /,'');
      for(const token of gloss.split(/,\s*/)){
        const key=role+':'+tidy(token).replace(/ (?:in colour|in appearance|in temperature|in volume|[()]verb[)])$/,'');
        table.set(key,table.has(key)&&table.get(key)!==w?null:w);
      }
    }
    dictionary=table;
    return table;
  }
  function lookup(s,role){
    const value=tidy(s).replace(/^(?:the|an|a) /,'');
    if(role==='noun' && ['i','you'].includes(value))return value==='i'?'и':'а';
    const table=index(),key=role+':'+value;
    if(table.has(key))return table.get(key);
    if(role==='noun' && value.endsWith('s'))return table.get(key.slice(0,-1));
    return null;
  }
  function label(word){
    if(names[word])return names[word];
    if(nounForms[word])return nounForms[word];
    return [window.LAIU.words[word].d,window.laiuRoman(window.LAIU.en[word])]
      .map(s=>s.split(' · ')[0].split(', ')[0].split(' (')[0]);
  }
  const cap=s=>s[0].toUpperCase()+s.slice(1);
  function descriptions(s,v,o,mode,marker){
    const ask=mode==='ask'||mode==='why',neg=mode==='deny',why=mode==='why';
    const [ru,en]=label(s),[obj,target,acc]=o?label(o):['',''];
    const person=s==='и'?0:s==='а'?1:2;
    const plural=window.LAIU.words[s].op==='-ам';
    const simple=!plural && !marker && !ru.includes(' ') && !(o && names[o]);
    const q=ask?'?':'.';
    function line(a,b){
      return [cap((why?'почему ':'')+a.trim())+q,cap((why?'why ':'')+b.trim())+q];
    }
    if(simple && v==='ри' && o && !names[o] &&
       !(s==='а' && window.LAIU.words[o].group==='Прилагательные')){
      const adjective=window.LAIU.words[o].group==='Прилагательные';
      let right=obj;
      if(adjective){
        const gender=s==='и'||/[ая]$/u.test(ru)?'f':/[ео]$/u.test(ru)?'n':'m';
        const stems=/^([а-яё]+)(?:ый|ой|ий)(?= |$)/u;
        const soft=/ний(?= |$)/u.test(obj);
        if(gender==='f')right=obj.replace(stems,soft?'$1яя':'$1ая');
        if(gender==='n')right=obj.replace(stems,soft?'$1ее':'$1ое');
      }
      const copula=['am','are','is'][person];
      return line(ru+(adjective?' ':' — ')+(neg?'не ':'')+right,
        (ask?copula+' '+en:en+' '+copula)+(neg?' not ':' ')+target);
    }
    const conjugate=verbs[v];
    if(simple && conjugate && (!o || !obj.includes(' '))){
      const objRu=acc||obj.replace(/а$/u,'у').replace(/я$/u,'ю');
      const aux=person===2?'does':'do';
      return line(ru+(neg?' не ':' ')+conjugate[person]+' '+objRu,
        (ask?aux+' ':'')+en+(neg?' '+aux+' not ':' ')+conjugate[person===2 && !ask && !neg?4:3]+' '+target);
    }
    const pieces=[s,...(neg?['ли']:[]),...v.split(' '),marker,o].filter(Boolean).map(label);
    return ['Подстрочник · ','Literal · '].map((prefix,i)=>prefix+
      (why?(i?'why · ':'почему · '):'')+pieces.map(pair=>pair[i]).join(' · ')+q);
  }
  function make(frame,inspect){
    if(!frame || !['subject','verb','object','mood'].every(k=>typeof frame[k]==='string' &&
        frame[k].length<=60 && /^[a-z '-]*$/i.test(frame[k])))return null;
    const mode=frame.mood, relation=tidy(frame.verb);
    if(!['say','deny','ask','why'].includes(mode))return null;
    const subject=lookup(frame.subject,'noun');
    const verb=Object.hasOwn(special,relation)?special[relation]:lookup(relation,'verb');
    if(!subject || !verb || !verb.split(' ').every(allowed))return null;
    if(verb==='ри' && !['be','is','am','are','be in'].includes(relation))return null;
    const ask=mode==='ask'||mode==='why';
    // Avoid asserting personal information on the learner's behalf.
    if(subject==='а' && !ask)return null;
    // The tutor receives text. It cannot see the learner or listen to their surroundings.
    if(subject==='и' && mode==='say' && ['пи','би','пэтис','рис'].includes(verb))return null;
    let marker='';
    if(['talk about','speak about','think about'].includes(relation))marker='лэм';
    if(['walk to','go to'].includes(relation))marker='куа';
    if(['be in','live in'].includes(relation))marker='ин';
    const object=(verb==='ри'&&!marker && lookup(frame.object,'quality')) || lookup(frame.object,'noun');
    if(!object && (tidy(frame.object)||marker||verb==='ри'))return null;
    if(subject===object && verb==='ри' && !marker)return null;
    const text=[mode==='why'?'эмри':'',subject,mode==='deny'?'ли':'',verb,marker,object,
      mode==='ask'?'эм':''].filter(Boolean).join(' ')+(ask?'?':'.');
    if(text.length>150 || !text.slice(0,-1).split(' ').every(allowed) || inspect(text).state!=='ok')return null;
    const [ru,en]=descriptions(subject,verb,object,mode,marker);
    return {text,ru,en};
  }
  function focusOf(text){
    // No implicit choice among two topics, and no facts extracted from quotes.
    if(!/^[аэиоупбтквсмнрл ]+[.!?]?$/u.test(text))return '';
    const words=text.replace(/[.?!]$/u,'').split(' ');
    if(words.some(w=>['тэ','эт','ли'].includes(w)))return '';
    const nouns=words.filter(w=>allowed(w) && (roles[window.LAIU.words[w].group]==='noun' ||
      window.LAIU.words[w].op==='-ам'));
    return nouns.length===1?nouns[0]:'';
  }
  function reaction(plan,line,inspect){
    const focus=focusOf(line);
    if(!focus || !plan.reaction || plan.reaction==='other')return null;
    const unknown={text:'и ли та.',ru:'Я не знаю.',en:'I don’t know.'};
    const [ru,en]=label(focus);
    const why=/^эмри (\S+) ри ([аэиоупбтквсмнрл]+)\??$/u.exec(line);
    let s='и',v,object=focus,mood='say',marker='';
    if(why && plan.reaction!=='describe')return unknown;
    switch(plan.reaction){
      case 'describe':
        if(typeof plan.quality!=='string')return null;
        object=lookup(plan.quality,'quality');
        if(!object)return null;
        s=focus;v='ри';
        break;
      case 'love':v='мил';break;
      case 'imagine':v='мэти';break;
      case 'think about':v='тэбун';marker='лэм';break;
      case 'ask preference':v='мил';s='а';mood='ask';break;
      case 'ask perception':v='пи';s='а';mood='ask';break;
      case 'ask knowledge':v='та';s='а';mood='ask';break;
      case 'ask opinion':{
        const text='эмас а мит лэм '+focus+'?';
        if(inspect(text).state!=='ok')return null;
        return {text,ru:'Что скажешь на эту тему? «'+ru+'».',en:'What would you say about this topic? “'+en+'”.'};
      }
      case 'unknown':return unknown;
      default:return null;
    }
    const question=mood==='ask';
    const text=[s,v,marker,object].filter(Boolean).join(' ')+(question?' эм?':'.');
    if(inspect(text).state!=='ok')return null;
    const [a,b]=descriptions(s,v,object,mood,marker);
    if(why){
      const predicate=why[2];
      if(why[1]!==focus || !allowed(predicate) || roles[window.LAIU.words[predicate].group]!=='quality' ||
        object===predicate || a.startsWith('Подстрочник'))return unknown;
      const belief='и тэпо тэ '+focus+' ри '+predicate+' эт риа '+text;
      if(inspect(belief).state!=='ok')return unknown;
      const [x,y]=descriptions(focus,'ри',predicate,'say','');
      const lower=s=>s[0].toLowerCase()+s.slice(1);
      return {text:belief,ru:'Мне кажется, что '+lower(x.slice(0,-1))+', потому что '+lower(a),
        en:'I think '+lower(y.slice(0,-1))+' because '+lower(b)};
    }
    return {text,ru:a,en:b};
  }
  function realise(plan,inspect,line='',direct=null){
    if(!Array.isArray(plan?.frames)||!plan.frames.length||plan.frames.length>2)throw Error('frames');
    const anchor=reaction(plan,line,inspect);
    const repeats=row=>row.text===line || window.LiaLocal.restates(line,row.text);
    const accepted=anchor && !repeats(anchor)?[anchor]:[];
    const preference=direct?.kind==='preference'?direct:null;
    let partial=false;
    for(const frame of plan.frames){
      const row=make(frame,inspect);
      if(!row){partial=true;continue}
      if(repeats(row) || (preference && row.text!==preference.text &&
         row.text.replace(' ли ',' ')===preference.text)){partial=true;continue}
      if(accepted.some(a=>a.text===row.text))continue;
      if(accepted.some(a=>a.text.replace(' ли ',' ')===row.text.replace(' ли ',' '))){partial=true;continue}
      accepted.push(row);
    }
    // When the user shares a fact or asks a direct question, prefer the
    // answer over an unsolicited description of the same noun.
    if(accepted.length>1 && accepted[0]===anchor && plan.reaction==='describe' &&
       /^(?:и |а (?!мо )|эмас а |эмти а )/u.test(line) &&
       accepted.slice(1).some(row=>row.text.startsWith('и ') && !row.text.endsWith('?'))){
      accepted.shift();
    }
    if(!accepted.length || (accepted.length===1 && accepted[0].text==='и ли та.'))throw Error('no supported meaning');
    // A description alone cannot answer a personal yes/no question. The
    // character's established preference comes first, even on a new topic.
    if(preference){
      const same=accepted.findIndex(row=>row.text===preference.text);
      if(same>=0)accepted.splice(same,1);
      if(accepted.length>2){accepted.pop();partial=true}
      accepted.unshift(preference);
    }
    const combine=k=>accepted.map(r=>r[k]).join(' ');
    return {text:combine('text'),ru:combine('ru'),en:combine('en'),kind:'model',
      partial};
  }
  return Object.freeze({realise,focusOf});
})();
