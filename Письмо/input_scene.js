// Transcription marks belong to the editor. They are never spoken as Laiu.
window.inputScene = (() => {
  'use strict';
  const labels = {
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
  function directed(head,tokens) {
    // At the start of a clause only a single name (with optional IPA)
    // can identify the listener. A quotation never supplies that name.
    let {speaker,listener}=head;
    for(let i=0;i<tokens.length;i++) {
      if(i && !['.','?','!'].includes(tokens[i-1].raw)) continue;
      let j=i;
      if(tokens[j]?.word==='мали' && tokens[j+1]?.raw===',') j+=2;
      if(tokens[j]?.word==='мэли') j++;
      if(tokens[j]?.raw!=='‹') continue;
      const n=tokens[j+1]?.raw;
      j+=2;
      if(tokens[j]?.raw?.startsWith('[')) j++;
      if(tokens[j]?.raw!=='›' || ![',','.','!'].includes(tokens[j+1]?.raw) || !name.test(n)) continue;
      if(id(speaker)===id(n) || listener && id(listener)!==id(n)) return {...head,conflict:true};
      listener ||= n;
    }
    return {...head,listener};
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
  return {labels,header,directed,routing,innerMode,lines,lex,dashLength};
})();
