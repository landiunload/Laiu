(() => {
  'use strict';
  const $=id=>document.getElementById(id);
  const en=()=>document.documentElement.lang==='en';
  const tr=(ru,english)=>en()?english:ru;
  const form=s=>en()?window.laiuRoman(s):s;
  function node(tag,text='',cls=''){
    const el=document.createElement(tag);el.className=cls;el.textContent=text;return el;
  }
  function button(text,action,cls=''){
    const b=node('button',text,cls);b.type='button';b.onclick=action;return b;
  }
  const coach=window.LiaCoach.prepare();
  const turns=[];
  let rough=false, generative=false, active=null, mic, speaking=null, promptBefore=null;
  function note(text){$('notice').textContent=text}
  function stop(){
    window.LiaVoice.stop();
    if(speaking)speaking.removeAttribute('aria-pressed');
    speaking=null;
    $('silence').hidden=true;
  }
  function say(line,b){
    const same=speaking===b;
    stop();
    if(same)return;
    $('silence').hidden=false;
    speaking=b;
    b.setAttribute('aria-pressed','true');
    window.LiaVoice.play(line,ok=>{
      stop();
      if(!ok)note(tr('Целиком озвучить не вышло. Попробуй слова по отдельности.',
        'Could not play the full line. Try the individual words.'));
    });
  }
  function utterance(line){
    const el=node('div');
    el.append(node('p',form(line),'form'));
    if(/^[аэиоупбтквсмнрл ,.!?]+$/u.test(line)){
      const native=node('p',line,'native');native.ariaHidden='true';el.append(native);
    }
    return el;
  }
  function listen(line){
    const b=button(tr('Слушать','Listen'),()=>say(line,b),'listenNow');
    b.disabled=!window.LiaVoice.parts(line).length;
    return b;
  }
  function write(text,previous=null){
    if(active)return;
    $('draft').value=form(text);
    promptBefore=previous;
    $('before').replaceChildren();note('');$('draft').focus();
  }
  function inspect(){
    return coach.inspect($('draft').value,promptBefore??turns.at(-1)?.text??'');
  }
  function hint(report,previous){
    const el=node('div','','coach');
    for(const pair of report.notes)el.append(node('p',tr(...pair)));
    for(const fix of report.fixes){
      const option=button(form(fix.text),()=>write(fix.text,previous),'fix');
      el.append(node('p',tr(fix.ru,fix.en)),option);
    }
    if(report.fixes.length)el.append(node('p',tr('Выбери вариант, чтобы перенести его в поле ввода.',
      'Choose a suggestion to edit it before sending.'),'muted'));
    if(report.expanded && report.expanded!==report.text)el.append(node('p',tr('Полная мысль','In full')+' · '+form(report.expanded)));
    if(report.shorter)el.append(node('p',tr('Можно короче','Shorter form')+' · '+form(report.shorter)),listen(report.shorter));
    if(!el.childElementCount && report.state==='ok')el.append(node('p',
      tr('Разбор получился. Смысл зависит и от ситуации.','The grammar fits. Meaning can still depend on context.')));
    const words=report.words.filter(w=>Object.hasOwn(window.LAIU.words,w));
    if(words.length){
      const details=node('details');
      details.append(node('summary',tr('Слова фразы','Words in the line')));
      for(const w of words){
        const row=node('div','','row');
        row.append(node('span',form(w)+' · '+form(tr(window.LAIU.words[w].d,window.LAIU.en[w]))),listen(w));
        details.append(row);
      }
      el.append(details);
    }
    return el;
  }

  // Register belongs to Lia's performance, not to the premise used by the
  // next answer. Never put a swearword into the learner's corrected text.
  function aside(reply,report,index){
    if(!rough || ['support','night','repeat'].includes(reply.kind))return null;
    if(report.fixes.length)return [
      ['кэс! а ри тусар эм?','Блять, ты долбоёб?','Fuck, are you a dumbass?',
       'Посмотри, что вышло. Ниже есть варианты правки.','Look at the result. Try one of the fixes below.'],
      ['виспу!','На хуя?!','What the fuck for?!','Зачем так усложнять? Проверь подсказку.','Why complicate things? Check the hint.']
    ][index%2];
    if(report.state==='unknown' || reply.kind==='repair')return ['сэпка!','Чёрт!','Damn!','Не могу разобрать. Дай контекст.','I can’t parse that. Give me some context.'];
    if(report.shorter)return ['оску!','Ни хуя себе!','Holy shit!','Столько слов. Сравни с коротким вариантом.','That’s a lot of words. Compare the shorter version.'];
    if(reply.kind==='hello')return ['савак!','Сука!','Bastard!'];
    if(reply.kind==='unknown')return ['кэс!','Блять!','Fuck!'];
    return [
      ['оску!','Ни хуя себе!','Holy shit!'],
      ['мупси!','Блин!','Darn it!'],
      ['бэрпо!','Охуеть!','Fucking amazing!']
    ][index%3];
  }
  function display(turn){
    const container=node('article','','turn');
    const me=node('div','','panel');
    me.append(node('p',tr('Ты','You'),'minor'),utterance(turn.user));
    if(turn.report.state==='ok' && window.LiaVoice.parts(turn.user).length)me.append(listen(turn.user));
    const other=node('div','','soft');
    other.append(node('p',rough?tr('Грубая Лия','Blunt Lia'):tr('Лия','Lia'),'minor'));
    let line=turn.text;
    if(turn.aside){
      other.append(node('p',form(turn.aside[0]),'form hot'));
      line=turn.aside[0]+' '+line;
    }
    const play=listen(line);
    other.append(utterance(turn.text),play);
    if(turn.aside?.[3])other.append(node('p',tr(...turn.aside.slice(3)),'hot'));
    const translation=node('details');
    translation.append(node('summary',tr('Перевод','Translation')));
    if(turn.aside)translation.append(node('p',tr(...turn.aside.slice(1)),'hot'));
    translation.append(node('p',form(tr(turn.ru,turn.en)),'translation'));
    other.append(translation);
    if(turn.kind==='model')other.append(node('p',tr('Ответ модели. Сверяй смысл и факты.',
      'Model reply. Check facts and meaning.'),'muted'));
    if(turn.partial)other.append(node('p',tr('Я смогла выразить только часть ответа.','I could express only part of my reply.'),'muted'));
    if(turn.fallback)other.append(node('p',tr('Модель не дала проверяемой фразы. Отвечаю в учебном режиме.',
      'No usable model reply. Responding in practice mode.'),'muted'));
    const feedback=node('details');
    feedback.className='feedback';
    feedback.open=!!(turn.report.fixes.length || turn.report.notes.length);
    feedback.append(node('summary',tr('Разбор и подсказки','Review and tips')),hint(turn.report,turn.previous));
    container.append(me,other,feedback);
    $('log').append(container);
    return play;
  }
  function busy(value){
    $('cancel').hidden=!value;
    for(const id of ['submit','draft','preview','enable','topic'])$(id).disabled=value;
    $('send').setAttribute('aria-busy',String(value));
  }
  function cancel(){
    active?.abort();
    active=null;
    busy(false);note('');stop();
  }
  async function send(event){
    event.preventDefault();
    if(active)return;
    const previous=promptBefore??turns.at(-1)?.text??'';
    const report=inspect();
    if(report.state==='invalid'){
      $('before').replaceChildren(hint(report,previous));return;
    }
    mic?.destroy();mic=null;
    stop();
    const user=report.text;
    const request=new AbortController();
    active=request;
    busy(true);
    let fallback=false;
    const history=turns.slice();
    let reply;
    try{
      reply=window.LiaLocal.reply(user,history,report);
      if(generative && !report.fixes.length && !['unknown','invalid'].includes(report.state) &&
         !['repeat','hello','thanks','memory','night'].includes(reply.kind) &&
         (reply.kind!=='support'||reply.text==='и бис а.') &&
         (reply.kind!=='repair'||report.state==='outside')){
        note(tr('Лия подбирает слова…','Lia is choosing her words…'));
        const timer=setTimeout(()=>request.abort(),120000);
        try{
          reply=await window.LiaModel.respond({
            report,history,topic:$('topic').value,inspect:coach.inspect,signal:request.signal,direct:reply
          });
        }catch{
          fallback=true;
        }finally{clearTimeout(timer)}
      }
      if(active!==request)return;
      if(request.signal.aborted){
        note(tr('Время ожидания истекло. Текст сохранён в поле.','Timed out. Your draft is still here.'));
        return;
      }
      const turn={...reply,user,report,previous,expanded:report.expanded,state:report.state,
        aside:aside(reply,report,turns.length),fallback};
      const responseButton=display(turn);
      turns.push(turn);
      if(turns.length>30){turns.shift();$('log').firstElementChild.remove()}
      note('');
      $('draft').value='';promptBefore=null;
      $('before').replaceChildren();
      $('log').scrollTop=$('log').scrollHeight;
      if($('auto').checked)say((turn.aside?turn.aside[0]+' ':'')+turn.text,responseButton);
    }catch{
      note(tr('Я запуталась. Попробуй разделить фразу.','I lost the thread. Try splitting the sentence.'));
    }finally{
      if(active===request){
        active=null;busy(false);mountMic();$('draft').focus({preventScroll:true});
      }
    }
  }

  function insert(text){
    if(active)return;
    const draft=$('draft');
    const left=draft.value.slice(0,draft.selectionStart),right=draft.value.slice(draft.selectionEnd);
    let value=form(text);
    if(!left && !right && /^(?:эм(?:ас|бо|куа|эн|лу|ир|ри|ти|ки|си) |.* эм$)/u.test(text))value+='?';
    const prefix=left && !/\s$/u.test(left)?' ':'',suffix=right && !/^[\s.!?,]/u.test(right)?' ':'';
    if((left+prefix+value+suffix+right).length>draft.maxLength){
      note(tr('Нет места в поле. Отправь часть фразы отдельно.','The draft is full. Send it in parts.'));return;
    }
    draft.setRangeText(prefix+value+suffix,draft.selectionStart,draft.selectionEnd,'end');
    $('before').replaceChildren();draft.focus();
  }
  // Look words up in the working language or either Laiu transcription.
  // Search results and unfinished drafts never enter the conversation history.
  function lookup(){
    const target=$('hits');
    target.replaceChildren();
    const key=$('find').value.trim().toLowerCase();
    if(!key)return;
    const matches=[];
    for(const [word,row] of Object.entries(window.LAIU.words)){
      if(!rough && window.LiaCoach.restricted(word))continue;
      const meaning=form(tr(row.d,window.LAIU.en[word]));
      const tokens=[word,window.laiuRoman(word),meaning.toLowerCase().split(' · ')[0]];
      const rank=tokens.includes(key)?0:tokens.some(w=>w.startsWith(key))?1:
        key.length>=2 && tokens.some(w=>w.includes(key))?2:3;
      if(rank<3)matches.push({word,meaning,rank});
    }
    for(const {word,meaning} of matches.sort((a,b)=>a.rank-b.rank).slice(0,6)){
      const row=node('div','','row');
      const choose=button(form(word),()=>insert(word),'pick');
      row.append(choose,listen(word),node('span',meaning));
      target.append(row);
    }
    if(!matches.length)target.append(node('p',tr('Попробуй часть слова или близкое значение.',
      'Try part of the word or a related meaning.'),'muted'));
  }
  function mountMic(){
    mic?.destroy();
    const root=$('mic');
    root.replaceChildren();
    mic=window.LiaMic.mount(root,{en:en(),form,insert,stop,rough});
  }
  function label(id,ru,english){$(id).textContent=tr(ru,english)}
  function mode(){
    document.body.classList.toggle('rough',rough);
    label('identity',generative?'Laiu · модель на устройстве':'Laiu · без модели диалога',
      generative?'Laiu · on-device model':'Laiu · offline practice');
    label('title',rough?'Грубая Лия':'Разговор с Лией',rough?'Blunt Lia':'Talk to Lia');
    label('lead',rough?'Мат, прямые оскорбления и разбор ошибок. Вернуться можно в любой момент.':
      'Пиши или говори на Laiu. Если я не пойму фразу, попробуем разобраться вместе.',
      rough?'Swearing, personal insults and blunt feedback. Switch back at any time.':
      'Speak or type in Laiu. If I miss something, we’ll work it out together.');
    label('persona',rough?'Вернуть мягкую Лию':'Грубая Лия',rough?'Switch to gentle Lia':'Blunt Lia');
    $('persona').setAttribute('aria-pressed',String(rough));
    label('enable',generative?'Отключить модель':'Включить для этой беседы',
      generative?'Disable model':'Enable for this conversation');
    $('enable').setAttribute('aria-pressed',String(generative));
    label('choose',generative?'Свободные темы · модель включена':'Свободные темы · подключить модель',
      generative?'Open topics · model enabled':'Open topics · use a model');
  }
  function render(){
    cancel();mode();
    label('speakLabel','Озвучивать ответы','Speak replies');
    label('clearChat','Начать заново','New chat');
    label('warnTitle','Переключиться на грубую Лию?','Switch to Blunt Lia?');
    label('warnText','Лия будет материться, обзываться и резко критиковать ошибки. Это относится и к звуку. Смена характера очищает разговор.',
      'Lia will swear, call you names and criticise mistakes harshly. This includes spoken replies. Changing personas clears the chat.');
    label('acceptRough','Да, включить','Yes, switch');
    label('stay','Оставить мягкую','Stay gentle');
    label('submit','Сказать','Send');
    label('preview','Проверить до отправки','Check my draft');
    label('cancel','Отменить','Cancel');
    label('writeLabel','Твоя реплика','Your turn');
    label('lookupTitle','Подобрать слово','Find a word');
    label('lookupLabel','Найди слово на русском или Laiu и нажми, чтобы вставить.',
      'Search in English or Laiu. Select a word to insert it.');
    $('find').placeholder=tr('Например, чай','Try tea');
    lookup();
    $('draft').placeholder=tr('Например, и мил ну.','Try i mil nu.');
    label('silence','Остановить звук','Stop audio');
    label('explain','В учебном режиме я разбираю слова, поддерживаю знакомые темы и помню до 30 обменов. Для новых тем модель получает твою фразу, тему и до шести предыдущих обменов. Я проверяю слова и грамматику ответа. Возможны ошибки в переводе и фактах.',
      'In practice mode I use the dictionary, discuss familiar topics and remember up to 30 exchanges. For open topics the model receives your message, topic and up to six earlier turns. I check the words and grammar. Facts and translations may be wrong.');
    label('topicLabel','Тема для модели по желанию, на русском или английском','Optional model topic in English or Russian');
    $('topic').placeholder=tr('Как устроены звёзды','How stars work');
    if(window.LiaModel.desktop)
      label('how','Для свободных тем нужна установленная в Ollama модель qwen3.5:4b. Первый запрос может занять минуту и требует памяти и процессора. Учебная беседа работает без модели.',
        'Open topics require qwen3.5:4b in Ollama. The first request can take a minute and needs memory and CPU time. Practice works without the model.');
    else label('how','Для сайта нужна уже доступная языковая модель браузера. Без неё можно запустить checks/lia_server.py из репозитория с Ollama и qwen3.5:4b. Модель может нагружать устройство.',
      'The site needs a language model already available in your browser. Alternatively run checks/lia_server.py from the repository with Ollama and qwen3.5:4b. Inference uses device resources.');
    label('walk','Прогулка с подсказками','Guided walk');
    label('dict','Словарь','Dictionary');
    label('check','Разобрать диалог','Conversation checker');
    label('privacy','Беседа хранится только до закрытия страницы. Звук остаётся в браузере. Диктовка обучена на синтетической речи Laiu. Проверь слова и долготу перед отправкой. Собранные из отдельных слов ответы могут звучать с паузами.',
      'Conversation stays on this page. Audio stays in the browser. Dictation learned from synthetic Laiu speech. Check words and vowel length before sending. Replies assembled from words may contain pauses.');
    $('suggest').replaceChildren();
    for(const [text,ru,english] of [
      ['мали.','Привет','Hi'],['и мил ну.','Люблю луну','I love the moon'],
      ['эмас и мил?','Что я люблю?','What do I love?'],['мо мит мэра куа и.','Расскажи сказку','Tell me a story']]){
      $('suggest').append(button(tr(ru,english)+' · '+form(text),()=>write(text)));
    }
    $('log').ariaLabel=tr('Наша беседа','Our conversation');
    $('log').replaceChildren();
    for(const turn of turns)display(turn);
    $('log').scrollTop=$('log').scrollHeight;
    $('before').replaceChildren();
    mountMic();
  }

  function reset(){
    cancel();
    turns.length=0;promptBefore=null;generative=false;
    $('modelState').textContent='';
    $('find').value=$('topic').value=$('draft').value='';
    $('lookup').open=false;
    $('warning').hidden=true;
    render();
  }
  $('find').oninput=lookup;
  $('send').onsubmit=send;
  $('cancel').onclick=()=>{cancel();mountMic()};
  $('preview').onclick=()=>{
    stop();
    $('before').replaceChildren(hint(inspect(),promptBefore??turns.at(-1)?.text??''));
  };
  $('draft').oninput=()=>{$('before').replaceChildren();note('')};
  $('draft').onkeydown=event=>{
    if(event.key==='Enter' && !event.shiftKey && !event.isComposing){
      event.preventDefault();$('send').requestSubmit();
    }
  };
  $('clearChat').onclick=reset;
  $('persona').onclick=()=>{
    if(rough){rough=false;reset();return}
    stop();$('warning').hidden=false;$('stay').focus();
  };
  $('acceptRough').onclick=()=>{rough=true;reset()};
  $('stay').onclick=()=>{$('warning').hidden=true;$('persona').focus()};
  $('auto').onchange=()=>{if(!$('auto').checked)stop()};
  $('silence').onclick=stop;
  $('enable').onclick=async()=>{
    $('modelState').textContent='';
    if(!generative && !window.LiaModel.desktop){
      try{
        if(!window.LanguageModel || await window.LanguageModel.availability()!=='available')throw Error('missing');
      }catch{
        label('modelState','В этом браузере нет готовой модели. Учебная беседа доступна.',
          'No ready model in this browser. You can still chat in practice mode.');
        return;
      }
    }
    generative=!generative;
    mode();
  };
  window.addEventListener('keydown',e=>{if(e.key==='Escape'){cancel();if(!mic)mountMic();$('warning').hidden=true}});
  window.addEventListener('laiu-language',render);
  document.addEventListener('visibilitychange',()=>{if(document.hidden)stop()});
  window.addEventListener('pagehide',()=>{cancel();mic?.destroy()});
  window.addEventListener('pageshow',event=>{if(event.persisted)render()});
})();
