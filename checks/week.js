const $=id=>document.getElementById(id);
const tr=(ru,en)=>document.documentElement.lang==='en'?en:ru;
const local=pair=>tr(...pair);
const form=text=>tr(text,window.laiuRoman(text));
const random=n=>Math.floor(Math.random()*n);
const node=(tag,text='',cls='')=>{
  const e=document.createElement(tag);
  if(cls) e.className=cls;
  e.textContent=text;
  return e;
};
const button=(text,action,cls='')=>{
  const b=node('button',text,cls);
  b.type='button';
  b.onclick=action;
  return b;
};
const box=(cls,...children)=>{
  const div=node('div','',cls);
  div.append(...children);
  return div;
};
const link=(text,path)=>{
  const a=node('a',text);
  const [base,hash]=path.split('#');
  a.href=base+'?lang='+document.documentElement.lang+(hash?'#'+hash:'');
  return a;
};
const mixed=items=>{
  const copy=items.slice();
  for(let i=copy.length-1;i>0;i--){
    const j=random(i+1);
    [copy[i],copy[j]]=[copy[j],copy[i]];
  }
  return copy;
};
const note=text=>node('p',text,'muted');
function line(value){
  const words=node('span',form(value),'form');
  words.dataset.utterance=value;
  const native=node('span',value,'native');
  native.setAttribute('aria-hidden','true');
  return box('line',words,native);
}
function details(label,...children){
  const el=node('details');
  el.append(node('summary',label),...children);
  return el;
}
const failAudio=()=>{$('alert').textContent=tr('Запись недоступна. Можно повторить или продолжить по тексту.',
  'Audio unavailable. Retry or continue with the text.');};
const say=text=>window.laiuVoice?.playBlind(text,state=>{if(state==='failed')failAudio()});
function stop(){
  window.laiuVoice?.stop();
  $('alert').textContent='';
}
const key='laiu.week.1';
let memory=true;
const valid=new Set(['story','pal',...Array.from({length:7},(_,i)=>'ear'+(i+1)),
  ...data.scenes.map((_,i)=>'pair'+i)]);
function load(){
  let saved;
  try {saved=JSON.parse(localStorage.getItem(key))} catch(e) {if(e.name!=='SyntaxError')memory=false}
  return new Set(Array.isArray(saved)?saved.filter(k=>valid.has(k)):[]);
}
let marks=load();
function save(mark){
  if(mark && valid.has(mark))marks.add(mark);
  try{
    if(mark){
      for(const saved of load())marks.add(saved);
      localStorage.setItem(key,JSON.stringify([...marks]));
    }else localStorage.removeItem(key);
  }catch{memory=false}
  progress();
}
const days=[
  ['В гостях','A visit','«И» значит «я», «а» — «ты», «эмас» — «что». Сравни «нум» и «ми нум». Что ты пьёшь и что хочешь выпить — два разных вопроса.',
   '“I” means “I”, “a” means “you” and “emas” means “what”. Compare “num” and “mi num”. What you’re drinking may differ from what you want to drink.'],
  ['Куда ведёт тропинка','A path through the garden','«Ин» говорит, где ты сейчас. «Куа» — куда идёшь, «эн» — откуда. Короткий ответ подходит, когда ясно, о чём спросили.',
   '“In” tells us where you are, “kua” where you’re heading and “en” where you came from. A short answer works with a clear question.'],
  ['Светлячок в снегу','A firefly in the snow','«Пи» — видеть, «би» — слышать. Признак звучит перед предметом. Не теряй цвет или размер, даже когда отвечаешь коротко.',
   '“Pi” means to see, “bi” to hear. The description comes first. Keep the colour or size even in a short reply.'],
  ['На связи','Can you hear me?','«Ла» подтверждает, «ли» отрицает. В «пи ас и» частица «ас» помогает услышать, кого видят. Оставляй её при сомнении.',
   '“La” confirms, “li” denies. In “pi as i”, the little word “as” helps you hear who is seen. Keep it when in doubt.'],
  ['Когда вернёшься?','When will you be back?','«Лу» сохраняет будущее. Ответь «тумлэ», если вернёшься сегодня, или «тумлу», если завтра. Если вы в разных часовых поясах, сначала договоритесь, какой сейчас день.',
   '“Lu” keeps the future tense. Say “tumle” for later today or “tumlu” for tomorrow. If you’re in different time zones, agree on the reference day first.'],
  ['Сказка у воды','A bedtime story','Сначала послушай рассказ. «Куа» поможет понять, кому досталась подушка. Потом попробуй пересказать всё своими словами.',
   'Listen to the story first. “Kua” tells you who got the pillow. Then try telling the story in your own words.'],
  ['Теперь сами','Your turn','Вспомните знакомые слова в двух новых ситуациях. Сначала сыграйте без подсказок. Поменяйтесь ролями и попробуйте ещё раз.',
   'Use familiar words in two new situations. Play without hints first. Swap roles and try again.']
];
const mastered=d=>marks.has('ear'+d) && (d!==4||marks.has('pal')) && (d!==6||marks.has('story'));
function progress(){
  const done=days.filter((_,i)=>mastered(i+1)).length;
  const matches=data.scenes.filter((_,i)=>marks.has('pair'+i)).length;
  $('counter').textContent=tr('Дни','Days')+' '+done+'/7  ·  '+tr('Вдвоём','Together')+' '+matches+'/12';
  $('storage').textContent=memory?
    tr('На этом устройстве остаются только отметки о выполнении. Голос и ответы не записываются.',
       'Only completion marks stay on this device. No voices or answers are recorded.'):
    tr('Сохранение недоступно. Отметки останутся до закрытия страницы.',
       'Storage unavailable. Marks last until you leave the page.');
  $('tabs').replaceChildren(...days.map(([ru,en],i)=>{
    const b=button(String(i+1),()=>navigate(i+1),mastered(i+1)?'passed':'');
    if(day===i+1)b.setAttribute('aria-current','step');
    b.title=b.ariaLabel=tr('День ','Day ')+(i+1)+' · '+tr(ru,en)+(mastered(i+1)?' ✓':'');
    return b;
  }));
}
const slotNames=d=>[...new Set(data.scenes.filter(s=>s[0]===d).flatMap(s=>s.slice(3)))];
function deck(name){
  const s=data.slots[name];
  const el=box('panel',node('h3',local(s.prompt)),line(s.ask));
  for(const row of s.rows)el.append(details(local(row.meaning),
    note(tr('Полный ответ','Full reply')),line(row.full),
    note(tr('Короткий ответ','Short reply')),line(row.short),
    note(tr('Доли с вопросом','Beats including the question')+' · '+row.beats.join(' → '))));
  return el;
}
function quiz(root,options,correct,mark,onResult){
  const list=box('row');
  const status=node('p');
  status.setAttribute('role','status');
  for(const i of mixed(options.map((_,i)=>i))){
    const b=button(options[i],()=>{
      if(i!==correct){
        status.textContent=tr('Попробуй ещё раз.','Try again.');
        b.disabled=true;
        return;
      }
      for(const child of list.children)child.disabled=true;
      b.setAttribute('aria-pressed','true');
      status.textContent=tr('Верно!','That’s right!');
      status.className='petal';
      save(mark);
      onResult();
    });
    list.append(b);
  }
  root.append(list,status);
}
// The written prompt is shared by all choices. Only the audio contains the reply.
function ear(){
  const names=slotNames(day), s=data.slots[names[random(names.length)]];
  const which=random(s.rows.length), row=s.rows[which], short=!!random(2);
  const host=box('panel',node('h3',tr('Как ответили?','What was the reply?')),
    note(tr('Запись Kokoro. Повтори ровно, без ударения.','Kokoro voice. Repeat evenly without stress.')),
    node('p',local(s.prompt)),line(s.ask));
  host.id='ear';
  const actions=box('row');
  const choices=box('');
  const mark='ear'+day;
  const play=button(tr('Слушать ответ','Play reply'),()=>{
    play.disabled=true;
    const finish=state=>{
      play.disabled=false;
      if(state==='failed')failAudio();
      if(state==='ended')choices.hidden=false;
    };
    if(window.laiuVoice)window.laiuVoice.playBlind(short?row.short:row.full,finish);
    else finish('failed');
  },'primary');
  const retry=button(tr('Другой пример','Another example'),()=>{stop();host.replaceWith(ear())});
  actions.append(play,retry);
  host.append(actions,choices);
  choices.hidden=true;
  const read=button(tr('Увидеть ответ без звука','Read the reply instead'),()=>{
    stop();
    actions.after(line(short?row.short:row.full));
    read.remove();
    choices.hidden=false;
  });
  actions.append(read);
  quiz(choices,s.rows.map(r=>local(r.meaning)),which,mark,()=>{
    read.remove();
    choices.append(note(tr('Ответ тот же. Сравни обе записи.','Same answer. Compare the two recordings.')),
      line(row.full),line(row.short),note(tr('Доли с вопросом','Beats including the question')+' · '+row.beats.join(' → ')));
  });
  return host;
}
function story(){
  const {title,lines,quiz:questions}=data.story;
  const host=box('panel',node('div',tr('Сказка на ночь','Bedtime story'),'cap'),node('h2',local(title)));
  host.id='story';
  let active=false, rows=[];
  const play=button('',()=>{
    if(active){stop();return}
    stop();
    active=true;
    paint();
    function next(i){
      if(!window.laiuVoice){failAudio();active=false;paint();return}
      rows[i].classList.add('soft');
      window.laiuVoice.playBlind(lines[i][0],state=>{
        rows[i].classList.remove('soft');
        if(state==='ended' && i+1<lines.length && host.isConnected){next(i+1);return}
        if(state==='failed')failAudio();
        active=false;
        paint();
      });
    }
    next(0);
  },'primary');
  function paint(){
    play.textContent=active?tr('Остановить','Stop'):tr('Послушать сказку','Play story');
    play.setAttribute('aria-pressed',String(active));
  }
  paint();
  const translations=button(tr('Открыть перевод','Show translation'),()=>{
    const shown=translations.getAttribute('aria-pressed')==='true';
    for(const a of rows)a.lastChild.hidden=shown;
    translations.setAttribute('aria-pressed',String(!shown));
    translations.textContent=shown?tr('Открыть перевод','Show translation'):tr('Скрыть перевод','Hide translation');
  });
  host.append(box('row',play,translations));
  for(const [text,ru,en] of lines){
    const a=node('article');
    const gloss=node('p',tr(ru,en));
    gloss.hidden=true;
    a.append(line(text),gloss);
    host.append(a);
    rows.push(a);
  }
  host.append(note(tr('В «ри ин нувупу» сохрани обе доли «и» и обе «н» на стыке слов. Без них «луна в пруду» может превратиться в «луна — пруд».',
    'Keep both beats of “i” and both “n” sounds in “ri in nuvupu”. Losing both distinctions can turn “the moon is in the pond” into “the moon is a pond”.')),
    node('h3',local(questions[0])));
  quiz(host,questions.slice(1).map(local),0,'story',()=>{});
  return host;
}

function contrast(){
  const lines=data.contrast;
  const host=box('panel',node('h3',tr('Меня или кого-то ещё?','Me or someone else?')),
    note(tr('Прислушайся к соседним гласным. Если потерять долготу и паузы, первые два вопроса можно перепутать. Сравни их с последней парой.',
      'Listen for neighbouring vowels. If length and pauses are lost, the first two questions can sound alike. Compare the last pair.')));
  for(const [i,s] of lines.entries())host.append(
    note(i%2?tr('Видишь того человека?','Can you see that person?'):tr('Видишь меня?','Can you see me?')),line(s));
  return host;
}

let round=null;
const fromHash=()=>/^#day[1-7]$/.test(location.hash)?Number(location.hash.at(-1)):
  location.hash==='#story'?6:location.hash==='#pal'?4:0;
let day=fromHash()||Math.min(7,days.findIndex((_,i)=>!mastered(i+1))+1||7);
function navigate(d){
  day=d;
  try{history.replaceState(null,'','#day'+d)}catch{}
  render();
  $('lesson').focus({preventScroll:true});
  $('tabs').scrollIntoView();
}
function render(){
  stop();
  if(round){drawPair();return}
  $('pair').hidden=true;
  $('pair').replaceChildren();
  $('course').hidden=false;
  $('heading').textContent=tr('Семь дней на Laiu','Seven days of Laiu');
  $('lead').textContent=tr('Сначала послушай. Затем поговорите вдвоём, передавая друг другу экран.',
    'Listen on your own first. Then practise together, passing the screen between you.');
  $('tabs').ariaLabel=tr('День курса','Course day');
  $('dict').textContent=tr('Словарь','Dictionary');
  $('parse').textContent=tr('Проверить разговор','Check a conversation');
  $('solo').textContent=tr('97 пересказов без подсказок','97 unaided retellings');
  $('reset').textContent=tr('Снять отметки','Clear marks');
  $('reset').onclick=()=>{
    if(confirm(tr('Снять все отметки за неделю на этом устройстве?','Clear this week’s marks on this device?'))){
      marks.clear();save();render();
    }
  };
  progress();
  const root=$('lesson'), info=days[day-1];
  root.replaceChildren(node('p',tr('День ','Day ')+day+' / 7','cap'),node('h2',local(info)),node('p',local(info.slice(2))));
  const lessons=box('grid',...slotNames(day).map(deck));
  const help=details(tr('Попросить повторить','Ask for a repeat'),line(data.repeat),
    note(tr('Повтори это, пожалуйста. После обрыва связи повтори всю фразу вместе с отрицанием.',
      'Please say that again. After a dropout repeat the entire sentence, including any negation.')));
  if(day===1)root.append(details(tr('Первый раз? Как читать и отвечать','New here? How to read and reply'),
    node('p',tr('Начни с кнопки звука. В Laiu нет ударения. Каждая гласная длится одну долю. Слева подсказка к чтению, справа письмо Laiu. Открой любимое угощение и повтори оба ответа.',
      'Start with the speaker button. Use one beat per vowel and no stress. Read the guide on the left and the Laiu script on the right. Pick your favourite treat and repeat both replies.')),
    node('p',tr('«И ми» значит «я хочу», «и нум» — «я пью». После вопроса достаточно назвать предмет. Если вопроса не было, начни с «и».',
      '“I mi” means “I want” and “i num” means “I drink”. After a clear question, name just the item. If no one has asked yet, start with “i”.')),
    link(tr('Начать с азбуки','Start with the alphabet'),'Тетрадь.html')));
  if(day===6)root.append(story());
  if(day<7)root.append(lessons,help);
  if(day===4){
    root.append(contrast());
    const pal=box('panel');
    pal.id='pal';
    root.append(pal,link(tr('Свободная беседа с Лией →','Start a free conversation with Lia →'),'Лия.html'));
    window.LaiuPal.mount(pal,{en:tr(false,true),form,say,done:()=>save('pal')});
  }
  const task=box('soft',node('h3',tr('Один экран на двоих','One screen for two')),
    node('p',tr('Спрячьте экран друг от друга. Каждый увидит только своё условие. Узнайте второе на Laiu и отдельно отметьте оба ответа.',
      'Keep the screen private. Each person gets one fact. Find out the other in Laiu, then enter both facts separately.')));
  for(const [i,[d,ru,en]] of data.scenes.entries()){
    if(d!==day)continue;
    const b=button((marks.has('pair'+i)?'✓ ':'')+tr(ru,en),()=>begin(i),'primary');
    b.dataset.scene=i;
    task.append(box('row',b));
  }
  if(day!==7)root.append(ear());
  root.append(task);
  if(day===7){
    root.append(details(tr('Проверить слова после игры','Review words after playing'),lessons,help),
      ear(),box('panel',node('h3',tr('Самостоятельное чтение','Read on your own')),
        note(tr('Следующая ступень — тексты из полного словаря курса. Сначала передай мысль своими словами, затем сравни с пояснением.',
          'Next try texts using the full course vocabulary. Retell the message in your own words before checking the phrase note.')),
        link(tr('Выбрать одно из 97 сообщений','Choose one of 97 messages'),'Пересказ.html#solo')));
  }
  root.append(note(tr('Отметка за день даётся за верный ответ по записи или тексту. В день 4 закончи также разговор с Лией, в день 6 ответь на вопрос к сказке. Успехи вдвоём считаются отдельно.',
    'Earn a day mark by answering the audio or text question correctly. Also finish the chat with Lia on day 4 and answer the story question on day 6. Paired tasks count separately.')));
  if(day<7)root.append(button(tr('Дальше →','Next day →'),()=>navigate(day+1)));
  else root.append(box('row',link(tr('Ещё 100 разговоров','100 more conversations'),'Тетрадь.html#dialogues'),
    link(tr('Сравнить короткие ответы','Compare short replies'),'Краткость.html#stroll')));
}
// The screen is handed over only on a neutral gate. No secret, draft,
// time or rating goes into a URL, a stored mark or a hidden form control.
function begin(i,reverse=false){
  stop();
  const scene=data.scenes[i], slots=scene.slice(3).map(k=>data.slots[k]);
  if(reverse)slots.reverse();
  round={i,scene,slots,reverse,keys:slots.map(s=>random(s.rows.length)),step:0,repeats:0,
    answers:[{},{}],ratings:['','']};
  $('course').hidden=true;
  $('lesson').replaceChildren();
  drawPair();
}
function finish(){
  round=null;
  render();
  $('lesson').focus();
}
function choose(label,entries,value,put){
  const field=node('label',label);
  const el=node('select');
  el.add(new Option('—',''));
  for(const [key,text] of entries)el.add(new Option(text,key));
  el.value=value??'';
  el.onchange=()=>put(el.value);
  field.append(el);
  return field;
}
function drawPair(){
  const r=round, root=$('pair'), phase=r.step;
  root.hidden=false;
  root.replaceChildren(node('p',tr('Вдвоём','Together')+' · '+(r.i+1)+'/12','cap'),
    node('h2',local(r.scene.slice(1,3))));
  const next=()=>{
    stop();r.step++;
    if(r.step===4)r.started=performance.now();
    drawPair();
  };
  const submit=text=>button(text,next,'primary');
  if([0,2,5,7].includes(phase)){
    const who=[0,5].includes(phase)?'A':'B';
    root.append(box('panel',node('div',who,'bead'),
      node('p',tr('Передайте экран игроку ','Pass the screen to player ')+who+'.'),
      note(phase<4?tr('Запомни своё условие. Партнёру его показывать нельзя.',
        'Remember your fact. Keep it hidden from your partner.'):
        tr('Заполни оба поля самостоятельно. Не подсказывай партнёру.',
          'Enter both facts independently. Don’t give your partner any clues.')),
      submit((phase<4?tr('Открыть карточку','View card'):tr('Заполнить','Answer'))+' · '+who)));
  }else if(phase===1 || phase===3){
    const i=phase===1?0:1, yours=r.slots[i];
    root.append(box('soft',node('p',(i?'B':'A')+' · '+local(yours.label),'cap'),
      node('strong',local(yours.rows[r.keys[i]].meaning)),
      node('p',tr('Вопрос для партнёра','Ask your partner')+' · '+local(r.slots[1-i].prompt)),
      submit(tr('Спрятать карточку','Hide card'))));
  }else if(phase===4){
    const counter=node('p','', 'petal');
    const count=()=>{counter.textContent=tr('Переспросы','Clarifications')+' · '+r.repeats};
    count();
    root.append(box('soft',node('h3',tr('Время разговора пошло','Conversation timer started')),
      node('p',tr('Теперь можно смотреть вместе. Говорите на Laiu. Отметьте каждый переспрос. Когда обоим всё ясно, остановите время.',
        'You can look together now. Speak Laiu. Count each clarification. Stop the timer once you both understand.')),
      counter,box('row',button(tr('+ Переспрос','+ Clarification'),()=>{r.repeats++;count()}),
        button(tr('Убрать один','Undo one'),()=>{r.repeats=Math.max(0,r.repeats-1);count()})),
      button(tr('Завершить разговор','End conversation'),()=>{
        r.seconds=Math.round((performance.now()-r.started)/100)/10;
        next();
      },'primary')));
  }else if(phase===6 || phase===8){
    const i=phase===6?0:1, who=i?'B':'A', answers=r.answers[i];
    const send=submit(tr('Скрыть и подтвердить','Hide and submit'));
    const update=()=>{send.disabled=[0,1].some(j=>!Number.isInteger(answers[j]))};
    const panel=box('panel',node('h3',who+' · '+tr('Что вы узнали?','What did you learn?')));
    for(const [j,s] of r.slots.entries()){
      panel.append(choose((j?'B':'A')+' · '+local(s.label),
        s.rows.map((v,k)=>[k,local(v.meaning)]),answers[j],value=>{
          answers[j]=value===''?null:Number(value);update();
        }));
    }
    panel.append(choose(tr('Насколько приятно звучало? По желанию','How pleasant did it sound? Optional'),
      [[1,tr('1 · неприятно','1 · unpleasant')],[2,'2'],[3,tr('3 · нейтрально','3 · neutral')],
       [4,'4'],[5,tr('5 · очень приятно','5 · very pleasant')]],r.ratings[i],v=>{r.ratings[i]=v}),
      send);
    update();
    root.append(panel);
  }else{
    const success=r.answers.every(a=>r.keys.every((k,j)=>k===a[j]));
    if(success && !marks.has('pair'+r.i))save('pair'+r.i);
    root.append(node('h3',success?tr('Оба поняли всё верно!','Both of you got it right!'):
      tr('Остались расхождения','A detail got lost')),
      node('p',r.seconds+' '+tr('с','s')+' · '+tr('Переспросы','Clarifications')+' '+r.repeats),
      note(tr('Приятность звучания','Pleasantness')+' · A '+(r.ratings[0]||'—')+' · B '+(r.ratings[1]||'—')));
    for(const [j,s] of r.slots.entries()){
      const answer=s.rows[r.keys[j]];
      const panel=box('panel',node('h3',(j?'B':'A')+' · '+local(s.label)),
        node('strong',local(answer.meaning)),line(s.ask),line(answer.full),line(answer.short),
        note(tr('Доли с вопросом','Beats including the question')+' · '+answer.beats.join(' → ')));
      for(const [person,a] of r.answers.entries())panel.append(node('p',
        (person?'B':'A')+' · '+local(s.rows[a[j]].meaning)+(a[j]===r.keys[j]?' ✓':' ×')));
      root.append(panel);
    }
    root.append(box('row',button(tr('Сменить роли и повторить','Swap roles and play again'),()=>begin(r.i,!r.reverse)),
      button(tr('К занятиям','Back to lessons'),finish,'primary')));
  }
  if(phase<9)root.append(button(tr('Выйти из задания','Leave activity'),finish));
  root.focus({preventScroll:true});
  window.scrollTo(0,0);
}
window.addEventListener('laiu-language',()=>{
  render();
  if(!round && ['#story','#pal'].includes(location.hash))$(location.hash.slice(1))?.scrollIntoView();
});
window.addEventListener('hashchange',()=>{if(!round && fromHash()){day=fromHash();render()}});
window.addEventListener('pagehide',()=>{
  if(round){round=null;render()}
});
window.addEventListener('storage',e=>{if(e.key===key){marks=load();progress()}});
