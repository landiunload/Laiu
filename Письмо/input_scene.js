// Transcription marks belong to the editor. They are never spoken as Laiu.
window.inputScene = (() => {
  'use strict';
  const labels = {
    "К вопросу":"Go to question",
    "Что известно собеседникам":"What the speakers know",
    "Каждый остаётся в названном им месте":"Each person stays where they said they were",
    "Виден жест на тот же предмет":"The listener sees the same object being pointed at",
    "Место или предмет надо сначала назвать этому собеседнику. При смене сцены оставь пустую строку.":"First name the place or object for this listener. Leave a blank line when the scene changes.",
    "Неясно, на что указывает собеседник. Назови место или предмет.":"The reference is unclear. Name the place or object.",
    "Место названо раньше в этой беседе.":"The place was named earlier in this conversation.",
    "Собеседник показывает на тот же предмет.":"The speaker is pointing at the same object.",
    "Место из реплики":"Place in turn",
    "Предмет из реплики":"Object in turn",
    "На этот вопрос уже ответили. Уточни, какой ответ ты хочешь изменить.":"That question has already been answered. Say which answer you want to change.",
    "Подходят разные вопросы. Назови тему или повтори фразу целиком.":"More than one question fits. Name the topic or repeat the full sentence.",
    "Форма ответа подходит к одному открытому вопросу этой пары.":"The reply fits one unanswered question between these speakers.",
    "Вопрос возвращает названное действие. Роли даны со стороны спрашивающего.":"The question revisits that action from the new speaker’s point of view.",
    "Ответ сохраняет порядок групп и область отрицания.":"The reply keeps the order of the groups and the scope of negation.",
    "Форм в Атласе · {0}":"Atlas forms · {0}",
    "Вернуться к теме":"Return to a topic",
    "Ответить":"Reply",
    "Тема ответа":"Reply topic",
    "Напиши ответ после номера.":"Write your reply after the number.",
    "Начат ответ":"Reply in progress",
    "Сказать вслух":"Say it aloud",
    "Нужны номер предыдущей реплики этой сцены и пробел перед ответом.":"Use an earlier turn number in this scene and a space before the reply.",
    "Укажи адресата и номер его реплики к тебе в этой сцене.":"Give the addressee and the number of their turn addressed to you in this scene.",
    "Тема должна быть названа в одной реплике собеседника. Уточни номер или повтори вопрос.":"The other speaker must have named that topic in exactly one turn. Give its number or repeat the question.",
    "Номер виден в переписке. Вслух назови тему или повтори вопрос.":"The number is visible in chat. When speaking, name the topic or repeat the question.",
    "Тема и пауза остаются в ответе.":"Keep the topic and the pause in the reply.",
    "Сначала укажи одну тему. Для нового ответа начни новую строку.":"Give one topic first. Start another line for a new reply.",
    "Чтобы вернуться к вопросу, скажи «лэм», повтори название предмета и сделай паузу. В переписке выбери «Ответить».":"To return to a question, say “lem”, repeat the noun and pause. In chat, select Reply.",
    "Группа":"Group",
    "Разговор в группе":"Group conversation",
    "Пример для группы":"Try a group",
    "Пример с цитатой":"Try a quotation",
    "Кто кому говорит":"Who is speaking to whom",
    "Подпиши каждую реплику. Имена и стрелку произносить не нужно. Нажми на роль, чтобы выделить исходные слова.":"Label each turn. The names and arrow are silent. Select a role to highlight the original words.",
    "До стрелки укажи говорящего, после неё — собеседника. Без стрелки реплику услышат все. Можно набрать ->. Пустая строка начинает новую сцену.":"Write the speaker before the arrow and the listener after it. Omit the arrow to address everyone. You can type ->. A blank line starts a new scene.",
    "Всем":"Everyone",
    "Сверь обращение и подпись. Для разных адресатов начни новую строку.":"Check the name against the label. Use a new line for each addressee.",
    "К реплике":"Go to turn",
    "В ответ на":"In reply to",
    "Неясный адресат":"Unclear addressee",
    "Перед словами поставь имя и двоеточие. Для личного ответа укажи оба имени через стрелку.":"Put a name and a colon before the words. For a direct reply, use two names with an arrow.",
    "Укажи разных собеседников.":"Use two different speaker names.",
    "После имени нет реплики.":"The speaker has no words yet.",
    "Назови адресата. «Ты» здесь может относиться к разным людям.":"Specify the addressee. Singular “you” could refer to different people.",
    "Нет вопроса от этого собеседника. Уточни действие.":"There is no matching question from this person. State the action.",
    "Слова в кавычках не меняют участников разговора.":"Quoted words do not change who is speaking outside the quotation.",
    "Дословная цитата":"Direct quotation",
    "Цитата":"Quotation",
    "Цитата внутри цитаты":"Nested quotation",
    "Границы цитаты":"Quotation boundaries",
    "Проверь парные кавычки «…», „…“, “…” и ‹…›.":"Check the matching «…», „…“, “…” and ‹…› marks.",
    "Внутри кавычек нужна реплика.":"Provide words inside the quotation marks.",
    "Не больше восьми уровней цитирования.":"Use at most eight levels of quotation.",
    "Цитата сохранена дословно. Включи проверку речи в кавычках для её разбора.":"Quotation kept verbatim. Enable Laiu inside quotation marks to parse it.",
    "Проверь слова автора и границы «тэ … эт».":"Check the reporting clause and its “te … et” frame.",
    "Уточни, кто говорит внутри цитаты.":"Clarify who is speaking within the quotation.",
    "Проверять речь в «…»":"Read Laiu inside «…»",
    "Голоса в цитате учитываются. Подписи и переспросы не входят в подсчёт.":"Quoted speech counts. Speaker labels and requests for clarification are excluded."
  };
  const maxDepth=8;
  const closing=new Map([['«','»'],['„','“'],['“','”'],['"','"']]);
  const name=/^[\p{L}\p{N}][\p{L}\p{M}\p{N}.'’_-]{0,31}$/u;
  const id=s=>s.normalize('NFC').toLowerCase();
  const invalid='Перед словами поставь имя и двоеточие. Для личного ответа укажи оба имени через стрелку.';
  const mismatched='Проверь парные кавычки «…», „…“, “…” и ‹…›.';
  const tooDeep='Не больше восьми уровней цитирования.';
  function header(line) {
    const colon=line.indexOf(':');
    if(colon<1 || colon>144) return {error:invalid};
    const names=line.slice(0,colon).trim().split(/→|->/u).map(s=>s.trim());
    if(names.length>2 || names.some(n=>!name.test(n))) return {error:invalid};
    const [speaker,listener='']=names;
    if(id(speaker)===id(listener)) return {error:'Укажи разных собеседников.'};
    const skip=colon+1;
    if(!line.slice(skip).trim()) return {speaker,listener,error:'После имени нет реплики.'};
    return {speaker,listener,skip};
  }
  function pointer(line,skip) {
    const body=line.slice(skip).trimStart();
    if(!/^[#↩]/u.test(body)) return {skip};
    const match=body.match(/^[#↩]([1-9]\d?)(?=\s+\S)\s+/u);
    if(!match && /^[#↩][1-9]\d?\s*$/u.test(body)) return {draft:true,error:'Напиши ответ после номера.'};
    if(!match) return {error:'Нужны номер предыдущей реплики этой сцены и пробел перед ответом.'};
    const start=line.length-body.length;
    return {start,number:Number(match[1]),skip:start+match[0].length};
  }
  function vocative(tokens,i=0) {
    let j=i;
    if(tokens[j]?.word==='мали' && tokens[j+1]?.raw===',') j+=2;
    if(tokens[j]?.word==='мэли') j++;
    if(tokens[j]?.raw!=='‹') return;
    const value=tokens[j+1]?.raw;
    j+=2;
    if(tokens[j]?.raw?.startsWith('[')) j++;
    if(tokens[j]?.raw!=='›' || ![',','.','!'].includes(tokens[j+1]?.raw) || !name.test(value)) return;
    return {value,end:j+2};
  }
  function directed(head,tokens) {
    // At the start of a clause only a single name (with optional IPA)
    // can identify the listener. A quotation never supplies that name.
    let {speaker,listener}=head;
    for(let i=0;i<tokens.length;i++) {
      // An interjection can close on an ellipsis ("мупси… ‹Mia›, ...").
      if(i && !['.','?','!','…'].includes(tokens[i-1].raw)) continue;
      const n=vocative(tokens,i)?.value;
      if(!n) continue;
      if(id(speaker)===id(n) || listener && id(listener)!==id(n)) return {...head,conflict:true};
      listener ||= n;
    }
    return {...head,listener};
  }
  // A reply can name an earlier turn by its number in the current scene
  // or by one unambiguous topic. A failed candidate still competes.
  function recall(history,speaker,listener,cue) {
    if(!speaker || !listener || !cue) return 0;
    const me=id(speaker),other=id(listener);
    if(me===other) return 0;
    const reverse=t=>id(t.speaker)===other && id(t.listener)===me;
    if(typeof cue==='number') {
      if(!Number.isInteger(cue) || cue<1 || cue>history.length) return 0;
      const t=history[cue-1];
      return t.ok && reverse(t)?cue:0;
    }
    let index=0;
    for(const [i,t] of history.entries()) {
      if(!reverse(t) || !t.topics.includes(cue)) continue;
      if(index || !t.ok) return 0;
      index=i+1;
    }
    return index;
  }
  // Legacy turn numbers close every clause of the referenced turn.
  function implicit(history,speaker,listener,slot) {
    if(!['place','goal','source','when','times'].includes(slot)) return 0;
    const turns=history.map(t=>({...t,answers:
      (history[t.answerTo-1]?.slots||[]).map((_,j)=>[t.answerTo,j+1])}));
    return implicitClause(turns,speaker,listener,slot)[0];
  }
  // Match a role in a single clause of an earlier turn. Only an answer
  // from that pair can close that particular question. Scan backwards so
  // that invalid forward references never consume a later question.
  function implicitClause(history,speaker,listener,slot) {
    const none=[0,0];
    if(!speaker || !listener || !slot) return none;
    const me=id(speaker),other=id(listener);
    if(me===other) return none;
    const closed=new Set();
    let match;
    for(let i=history.length-1;i>=0;i--) {
      const t=history[i],from=id(t.speaker),to=id(t.listener);
      if(from===me && to===other && t.ok)
        for(const [turn,part] of t.answers) closed.add(turn+':'+part);
      if(from!==other || to!==me) continue;
      for(let j=0;j<t.slots.length;j++) {
        if(t.slots[j]!==slot || closed.has((i+1)+':'+(j+1))) continue;
        if(match || !t.ok) return none;
        match=[i+1,j+1];
      }
    }
    return match || none;
  }
  // “Here” belongs to its speaker. A new report to anyone supersedes the
  // old one, but only its direct listener can use it in a later reply.
  function reportedPlace(history,speaker,listener) {
    if(!speaker || !listener) return 0;
    const me=id(speaker),other=id(listener);
    if(me===other) return 0;
    for(let i=history.length-1;i>=0;i--) {
      const t=history[i];
      if(id(t.speaker)!==me) continue;
      if(t.reset || !t.ok) return 0;
      if(t.site) return id(t.listener)===other ? i+1 : 0;
    }
    return 0;
  }
  // Both partners may recall the same episode. The sign tells the reader
  // whether to exchange first and second person. Count records, not cues.
  function sharedEpisode(episodes,speaker,listener,topic) {
    if(!speaker || !listener) return 0;
    const me=id(speaker),other=id(listener);
    if(me===other) return 0;
    let index=0;
    for(const [i,t] of episodes.entries()) {
      const from=id(t.speaker),to=id(t.listener);
      const same=from===me && to===other;
      if(!same && !(from===other && to===me)) continue;
      if(topic && !t.topics.includes(topic)) continue;
      if(index || !t.ok) return 0;
      index=same ? i+1 : -(i+1);
    }
    return index;
  }
  // One live partner per participant. Recording both endpoints is also
  // what invalidates a stale link when either speaker changes partners.
  function routing() {
    const live=new Map();
    function forget(p) {
      const pair=live.get(p);
      if(pair) {live.delete(pair.from);live.delete(pair.to);}
    }
    function previous({speaker,listener}) {
      const from=id(speaker), to=id(listener);
      const pair=live.get(from);
      return pair && pair.from===to && pair.to===from ? pair.turn:null;
    }
    function record(turn,ok) {
      const from=id(turn.speaker), to=id(turn.listener);
      forget(from);
      if(to) forget(to);
      if(!ok || !to) return;
      const pair={from,to,turn};
      live.set(from,pair);
      live.set(to,pair);
    }
    return {previous,record,clear:()=>live.clear()};
  }
  // A quoted dialogue may itself contain newlines, scene breaks, or
  // nested exchanges. ‹…› is always opaque, even when it contains «».
  function lines(text) {
    const blocks=[],stack=[];
    let insert=false, start=0, left=0, quotes=[], error='';
    function emit(i) {
      blocks.push({start,line:text.slice(start,i),quotes,error});
      start=i+1;
      quotes=[];error='';
    }
    for(let i=0;i<text.length;i++) {
      const c=text[i];
      if(insert) {
        if(c==='›') insert=false;
        if(c==='‹'||c==='\n') error=mismatched;
      } else if(c==='‹') insert=true;
      else if(c==='›') error=mismatched;
      else if(c===stack.at(-1)) {
        stack.pop();
        if(!stack.length) quotes.push({start:left,end:i+1,literal:text.slice(left,i+1)});
      } else if(closing.has(c)) {
        if(!stack.length) left=i;
        stack.push(closing.get(c));
        if(stack.length>maxDepth) return [{line:text,start:0,quotes:[],error:tooDeep}];
      } else if(c==='»' || c==='”') error=mismatched;
      if(c==='\n' && !stack.length) {insert=false;emit(i);}
    }
    if(stack.length || insert) error=mismatched;
    emit(text.length);
    return blocks;
  }
  const dashLength=line=>line.match(/^\s*[—–-]\s+/u)?.[0].length||0;
  function innerMode(text) {
    const list=lines(text).filter(b=>b.line.trim());
    if(list.some(b=>!header(b.line.slice(dashLength(b.line))).error)) return 'group';
    return list.length>=2 && list.every(b=>dashLength(b.line));
  }
  // Tokenise only the outer grammar. The quotation is a typed node
  // with its own tokens and offsets, never a vocabulary placeholder.
  function lex(block,skip,check,decode) {
    const offset=block.start+skip;
    let input=block.line.slice(skip);
    for(const q of block.quotes) {
      const left=q.start-offset, right=q.end-offset;
      input=input.slice(0,left)+'«'+'·'.repeat(right-left-2)+'»'+input.slice(right);
    }
    const tokens=check(decode(input),false);
    for(const t of tokens) {t.start+=offset;t.end+=offset;}
    if(!block.quotes.length) return tokens;
    const out=[];
    let j=0;
    for(let i=0;i<tokens.length;i++) {
      const t=tokens[i],q=block.quotes[j];
      if(!q || t.start!==q.start) {out.push(t);continue;}
      let error=t.error;
      while(i+1<tokens.length && tokens[i].end<q.end) i++;
      const last=tokens[i];
      error ||= last.error;
      out.push({raw:'«…»',quote:q,start:q.start,end:q.end,error,notes:[]});
      j++;
    }
    return out;
  }
  return {labels,header,pointer,vocative,directed,recall,implicit,implicitClause,reportedPlace,sharedEpisode,routing,innerMode,lines,lex,dashLength};
})();
