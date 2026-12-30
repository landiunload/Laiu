// A line is one turn. A blank line ends a scene. Grammar is applied to
// each utterance before a slot can be filled from the adjacent turn.
window.inputTalk = (() => {
  'use strict';
  const labels = {
    "У нас общее «здесь»":"We share the same “here”",
    "Уточните, у вас общее «здесь» или разные места.":"Clarify whether “here” refers to the same place for both speakers.",
    "Проверка речи":"Speech and dialogue",
    "Ваш текст":"Your text",
    "Пишите кириллицей или латиницей. Начинайте каждую реплику с новой строки. Нажмите на роль под текстом, чтобы выделить слово.":"Write in Cyrillic or Latin letters. Put each turn on a new line. Tap a role below the text to select the word.",
    "Ведите рассказ от одного лица. Пишите кириллицей или латиницей, по одному отрывку в строке.":"Use a single narrator. Write one passage per line in Cyrillic or Latin letters.",
    "Разбор":"Analysis",
    "Повторное местоимение называет того же героя":"Repeated pronouns refer to the same character",
    "Вставка":"Insertion",
    "Фраза":"Phrase",
    "Рассказ":"Story",
    "Вдвоём":"Two speakers",
    "Как читать":"Reading mode",
    "Разговор":"Conversation",
    "Пример разговора":"Try a conversation",
    "Пример рассказа":"Try a story",
    "Каждая строка — ответ другого собеседника на «ты». Пустая строка начинает новую сцену.":"Take turns, one line per speaker, addressing each other as singular “you”. A blank line starts a new scene.",
    "Один рассказчик. Новая строка начинает отдельный отрывок.":"One narrator. Start a new line for a separate passage.",
    "В режиме «Вдвоём» можно разобрать диалог по строкам.":"Choose Two speakers to read a conversation line by line.",
    "Фразы разобраны":"Sentences parsed",
    "Есть места для уточнения":"Some passages need clarification",
    "Первая реплика":"First turn",
    "Вторая реплика":"Second turn",
    "Новая сцена":"New scene",
    "Реплика":"Turn",
    "Рассказчик":"Narrator",
    "Обращение":"Address",
    "Вопросительное слово":"Question word",
    "Участник":"Participant",
    "Действие":"Action",
    "Уточнение":"Detail",
    "Роль в ответе":"Role in reply",
    "Ответ на вопрос":"Reply to a question",
    "Согласие с просьбой":"Acceptance of a request",
    "Отказ от просьбы":"Refusal of a request",
    "Приветствие":"Greeting",
    "Вежливая реплика":"Courtesy",
    "Общий признак или действие":"Shared description or action",
    "Общее отрицание":"Shared negation",
    "Оба говорящих отрицают одно и то же о себе.":"Both speakers deny the same thing about themselves.",
    "Встречный вопрос":"Question in return",
    "Ответ относится к говорящему. Встречный вопрос остаётся положительным.":"The answer is about the speaker. The question in return stays positive.",
    "Действие то же. Собеседник сам называет предмет.":"The action stays the same. The listener chooses the object.",
    "Говорящий спрашивает о собеседнике то, что только что сказал о себе.":"The speaker asks whether the same is true of the listener.",
    "Скажи полностью, что у вас общего.":"Say in full what you have in common.",
    "Говорящий повторяет о себе то, что собеседник сказал о себе.":"The speaker says the same thing about themselves.",
    "Ответ собеседника":"Speaker’s reply",
    "Утверждение":"Statement",
    "Пожелание":"Wish",
    "Побуждение":"Directive",
    "Два действия":"Two actions",
    "Связанные события":"Linked events",
    "Только часть мысли":"Part of a thought",
    "Пропущено обращение на «ты».":"Singular “you” is understood.",
    "В ответе меняются роли «я» и «ты».":"The roles of “I” and “you” switch in the reply.",
    "Предмет, действие и время взяты из вопроса.":"The question supplies the object, action and time.",
    "Ответ отрицает высказывание целиком.":"The reply denies the entire statement.",
    "Уточните, к какой реплике относится ответ.":"Specify which utterance the answer refers to.",
    "Без предыдущего вопроса или высказывания смысл неполон.":"This needs an earlier question or statement.",
    "Подходят разные вопросы. Повторите действие или предлог.":"More than one question fits. Repeat the action or the preposition.",
    "Этот ответ не заполняет пропуск в вопросе.":"This reply does not supply the missing part of the question.",
    "Назовите участников явно. Состав группы мог измениться.":"Name the participants explicitly. Group membership may have changed.",
    "Этот отрывок пока не разбирается целиком.":"This passage could not be fully parsed.",
    "Разберите цитату отдельно. Смена говорящего внутри неё не предполагается.":"Read the quotation separately. No speaker change is inferred inside it.",
    "Не больше 64 предложений за раз. Разделите текст на части.":"Use at most 64 sentences at a time. Split the text into sections.",
    "Развёртка":"Expanded form",
    "Как сказать короче":"Shorter wording",
    "Смысл ответа":"Meaning of the reply",
    "Понятно только в этой беседе.":"This depends on the current conversation.",
    "Гласные доли во всём тексте":"Vowel beats in the whole text",
    "Включая оба голоса. Переспросы в расчёт не входят.":"Both speakers are counted. Requests for clarification are not included.",
    "Сохранить в поле короткую запись":"Use the shorter version",
    "Назвать действие полностью":"Show full wording",
    "Кто или что":"Who or what",
    "Пропущенное подлежащее":"Implied subject",
    "Название предмета":"Object name",
    "Ещё одно предложение":"Next sentence"
  };
  const yesNo = new Set(['эм','лам','лим']);
  const motion = new Set(['ки','ру','роки','пунат']);
  const greetings = new Set(['мали','малэ','малу']);
  const tense = new Set(['ло','лэ','лу']);
  const points = {лоло:'ло',лэлэ:'лэ',лулу:'лу'};
  const days = new Set(['тумло','тумлу','тумлэ']);
  const times = new Set(['мэс','нуу','аруу',...days,...Object.keys(points)]);
  const endMark = new Set(['.','?','!']);
  const word = t=>t.word || t.raw;
  const spell = ws=>ws.join(' ').replace(/ ([,.?!])/gu,'$1');
  const beats = text=>(text.match(/[аиоуэ]/gu)||[]).length;
  function prepare(stock,{check,syntax,readers,complete,compact,sharedPlace=()=>false,sameReferent=()=>false,
                         fixedSites=()=>false,fixedFocus=()=>false,experiences=()=>'',decode=s=>s}) {
    const optional = fn=>{try { return fn(); } catch {return undefined;}};
    const echo=optional(()=>window.inputEcho.prepare(stock));
    const spoken=optional(()=>window.inputSpoken.prepare(stock));
    const canonical=w=>stock[w]?.alias || w;
    const person=w=>['Местоимения','Ясные формы'].includes(stock[w]?.group);
    const noun=w=>!!window.inputNumbers.noun(stock,w);
    const owner=w=>stock[w]?.op==='сул-';
    const verb=w=>stock[w]?.group==='Глаголы';
    const boundary=window.shortSeams.prepare(stock);
    const unsupported=new Set(['ии','аа','инэ','ааа']);
    const val=(obj,key)=>Object.hasOwn(obj,key) && obj[key];
    // One exchange changes the deictic centre exactly once. Preserve
    // third-person words, including clear forms, and inclusive "ила".
    function flip(ws) {
      const result=[];
      for (const w of ws) {
        const stem=owner(w)?stock[w].base:w;
        const p=canonical(stem);
        if (person(stem) && unsupported.has(p)) return;
        result.push((owner(w)?'сул':'')+(p==='и'?'а':p==='а'?'и':stem));
      }
      return result;
    }
    function strip(ws) {
      const end=endMark.has(ws.at(-1))?ws.at(-1):'';
      const body=ws.slice(0,ws.length-Number(!!end));
      const prefix=[];
      // In "тив, нулун." the overt ending belongs to the nickname.
      // The unmarked noun before it can still answer the question "where?".
      const lastCall=body.at(-2)===',' && window.inputCheck.nickname(stock,body.at(-1));
      // Mark the whole tail once. Stripping the address and the courtesy
      // in separate readers used to lose the inner one on reconstruction.
      const courtesy=w=>w==='малэ' || w==='малу';
      const hasTail=(at)=>at>=2 && body[at-1]===',' &&
        (courtesy(body[at]) || window.inputCheck.nickname(stock,body[at]));
      let count=lastCall || hasTail(body.length-1) ? 2 : 0;
      if(count && hasTail(body.length-3)) {
        if(courtesy(body.at(-1))===courtesy(body.at(-3)) || hasTail(body.length-5))
          return {end,body,prefix,suffix:[]};
        count=4;
      }
      // A nominal before “please” can fill an open choice. A call alone
      // never supplies the object. Leave “мэли ир, малу” as personal thanks.
      const core=body.slice(0,body.length-count);
      const singlePause=count && !core.includes(',') && (lastCall || count===4 ||
        body.at(-1)==='малэ' && !window.inputCheck.nickname(stock,body[0]) && nominal.group(core));
      const size=body[1]===',' && greetings.has(body[0]) ? 2 : !singlePause && complete.address?.(body);
      if (size) prefix.push(...body.splice(0,size));
      const suffix=count && body.length>count ? body.splice(-count) : [];
      return {end,body,prefix,suffix};
    }
    function legacyParts(r,tokens) {
      const roles=new Map();
      const links={source:'Источник',giver:'Источник',goal:'Направление',recipient:'Получатель',
        place:'Место',location:'Место',reference:'Ориентир сравнения',companion:'С кем',
        topic:'О чём',until:'До какого момента',beside:'Рядом с чем',behind:'За чем'};
      const focus={actor:'Только · участник',action:'Только · действие',item:'Только · предмет',
        giver:'Только · источник',recipient:'Только · получатель'};
      function mark(t,name){if(t?.word && !roles.has(t)) roles.set(t,name);}
      function clause(c,embedded=false) {
        if(!c) return;
        const object=!c.verb?'Что желают':c.verb.word==='ри'?'Кто или что это':
          r.gap==='pair'?'Кого':'Прямое дополнение';
        for(const [key,name] of Object.entries({who:c.relative?'Кто из названных':'Участник',
          negative:'Отрицание действия',objectNegative:'Отрицание количества',
          verb:'Сказуемое',time:'Время сказуемого',day:'День',moment:'Время события',object,
          property:'Признак',quality:'Признак',directive:'Побуждение',ask:'Где',
          question:embedded?'Внутренний вопрос':'Внешний вопрос',owner:'Владелец',
          holder:'Владелец',phase:c.phase?.word==='тиа'?'Начало':'Прекращение',result:'Указание на результат',
          again:'Снова',continuing:'Продолжение',mark:'Метка дополнения',pace:'Обстоятельство',
          counted:'Название предмета',quantity:'Количество'})) mark(c[key],name);
        if(c.link) mark(c.link,c.link.word==='сии'?'Себя':'Друг друга');
        if(c.focus) mark(c.focus.token,focus[c.focus.target]);
        for(const t of c.restrictor?.words || []) mark(t,'Из чего выбрать');
        for(const link of [c.role,c.extra]) {
          if(!link) continue;
          mark(link.marker,links[link.kind]);
          mark(link.value,link.marker?'Ориентир':links[link.kind]);
          mark(link.owner,'Чей ориентир');
        }
      }
      mark(r.ask,'Вопросительное слово');
      mark(r.address,'Обращение');
      mark(r.answer,'Ответ собеседника');
      mark(r.preface,'Ответ собеседника');
      mark(r.joint,'Противопоставление');
      mark(r.polite,'Вежливость');
      mark(r.courtesy,r.courtesy?.word==='мали'?'Приветствие':'Вежливая реплика');
      clause(r.main);
      // The old reader also uses child for a second, independent clause.
      // Only a parsed frame makes the second question an embedded one.
      if(r.child) {
        const open=tokens.find(t=>t.word==='тэ');
        mark(open,r.child.relative?'Описание имени':'Содержание');
        if(open) mark(tokens.find(t=>t.word==='эт'),'Рамка закончена');
        clause(r.child,!!open);
      }
      return tokens.flatMap((t,i)=>t.word ? [[roles.get(t) ||
        (r.fragment?'Именная группа':verb(t.word)?'Действие':'Уточнение'),i,i]]:[]);
    }
    // Ordinary readers get the same tokens as in single-phrase mode. A
    // lexical match alone must never validate a multiword construction.
    // A final address belongs to the reply, including in an ellipsis.
    // Analyse only the proposition; restore the address at the same end.
    // “Me too” repeats a first-person predicate, never the first speaker's
    // role. Restrict its complement to a descriptive noun or a known state.
    const sharedVerbs=new Set(['ми','мил','пи','би','бис','мэло','ро','нэм','ву','нум']);
    function sharedTail(tail) {
      const [v,item,object]=tail;
      if(tail.length===2 && ((v==='ми' && ['но','ки'].includes(item)) ||
         (v==='ри' && ['вэн','мабан','мэнат'].includes(item)))) return true;
      if(!sharedVerbs.has(v) || tail.length<2 || tail.length>3) return false;
      if(object && (stock[item]?.group!=='Прилагательные' || item==='мэли')) return false;
      const n=object||item;
      return n!=='ир' && stock[n]?.group==='Существительные';
    }
    function sharedFrame(ws,mark='.') {
      const frame=strip(ws);
      const {prefix,suffix,end}=frame;
      if(end!==mark || prefix.length+suffix.length>2 ||
         prefix.length && !window.inputCheck.nickname(stock,prefix[0]) ||
         suffix.length && !window.inputCheck.nickname(stock,suffix[1])) return;
      return frame;
    }
    function alsoClause(tokens,ws,one) {
      const frame=sharedFrame(ws);
      if(!frame || tokens.some(t=>t.error)) return;
      const {prefix,body,suffix}=frame;
      const at=prefix.length;
      const brief=body[0]==='мэсо';
      const negative=body[brief?1:2]==='ли';
      const common={tokens,ws,body,text:spell(ws),end:'.',question:false,kind:'statement',
        also:true,brief,negative};
      if(brief && body.length===1+Number(negative)) {
        const parts=[['Общий признак или действие',at,at]];
        if(negative) parts.push(['Общее отрицание',at+1,at+1]);
        if(prefix.length) parts.unshift(['Обращение',0,0]);
        if(suffix.length) parts.push(['Обращение',at+body.length+1,at+body.length+1]);
        return {...common,reading:'context',parts,
          notes:['Скажи полностью, что у вас общего.']};
      }
      if(body[0]!=='и' || body[1]!=='мэсо' || !sharedTail(body.slice(2+Number(negative)))) return;
      // Use the ordinary grammar for the underlying clause, including
      // agreement and argument structure. Map its roles to the input words.
      const k=at+1;
      const base=analyse(tokens.filter((_,i)=>i!==k),one);
      if(base.reading!=='ok' || base.kind!=='statement' || base.expanded) return;
      const parts=base.parts.map(([label,i,j])=>[label,i+Number(i>=k),j+Number(j>=k)]);
      parts.splice(at ? 2 : 1,0,['Общий признак или действие',k,k]);
      return {...common,reading:'ok',parts,notes:[]};
    }
    function selfReport(source,negative=false) {
      if(source.reading!=='ok' || source.kind!=='statement' || source.also || !source.ws) return;
      const frame=sharedFrame(source.ws);
      if(!frame || frame.body[0]!=='и') return;
      if(negative!==(frame.body[1]==='ли')) return;
      let tail=frame.body.slice(negative?2:1);
      // The first speaker may have omitted the present copula. No
      // other recovered or quoted material licenses another omission.
      if(source.expanded) {
        if(negative || tail.length!==1 || !['вэн','мабан','мэнат'].includes(tail[0])) return;
        tail.unshift('ри');
        if(spell([...frame.prefix,'и',...tail,...frame.suffix,'.'])!==source.expanded) return;
      }
      return sharedTail(tail) ? tail : undefined;
    }
    // Only the addressee changes. In “a em?” the object is fixed, while
    // “emas a?” keeps an object slot open for the listener's own choice.
    function askListener(tail,row,offer,mode='listener') {
      const open=mode==='open', back=mode==='return';
      if(!tail || !row.ws || row.tokens.some(t=>t.error)) return;
      const frame=sharedFrame(row.ws,'?');
      if(!frame) return;
      const {prefix,suffix,body}=frame;
      const brief=open ? ['эмас','а'] : [back?'на':'а','эм'];
      const words=open ? [...brief,tail[0]] : ['а',...tail,'эм'];
      const full=spell([...prefix,...words,...suffix,'?']);
      const gap=open ? 'object' : 'polar';
      if(body.length===2 && body[0]===brief[0] && body[1]===brief[1]) {
        const restored=analyse(check(full),true);
        if(restored.reading!=='ok' || restored.gap!==gap || !restored.question || restored.expanded) return;
        const at=prefix.length;
        const labels=open ? ['Вопросительное слово','Участник'] :
          [back?'Встречный вопрос':'Участник','Вопросительное слово'];
        const parts=labels.map((label,i)=>[label,at+i,at+i]);
        if(at) parts.unshift(['Обращение',0,0]);
        if(suffix.length) parts.push(['Обращение',at+3,at+3]);
        Object.assign(row,{parts,expanded:full,reading:'ok',body:restored.body,
          kind:restored.kind,question:true,gap,end:'?',
          notes:[back ? 'Ответ относится к говорящему. Встречный вопрос остаётся положительным.' :
            open ? 'Действие то же. Собеседник сам называет предмет.' :
            'Говорящий спрашивает о собеседнике то, что только что сказал о себе.']});
      } else if(offer && row.reading==='ok' && row.question && row.gap===gap &&
                (row.expanded || row.text)===full) {
        row.short=spell([...prefix,...brief,...suffix,'?']);
      }
    }
    // Both the return question and the next speaker's agreement need
    // the same predicate. Only agreement also repeats the polarity.
    function answeredPrompt(q,first) {
      if(first.reading!=='ok' || first.kind!=='reply' || !first.ws || !q.ws) return;
      const prompt=sharedFrame(q.ws,'?'), answer=sharedFrame(first.ws);
      if(!prompt || !answer || answer.body.length!==1 || !['ла','ли'].includes(answer.body[0])) return;
      const tail=prompt.body.slice(prompt.body[0]==='а'?1:0,-1);
      const full=spell([...prompt.prefix,'а',...tail,'эм',...prompt.suffix,'?']);
      if(!sharedTail(tail) || (q.expanded || q.text)!==full) return;
      const neg=answer.body[0]==='ли'?['ли']:[];
      if(first.expanded!==spell([...answer.prefix,'и',...neg,...tail,...answer.suffix,'.'])) return;
      return {tail,negative:neg.length===1};
    }
    function returnQuestion(q,first,row,offer) {
      const prompt=answeredPrompt(q,first);
      if(prompt) askListener(prompt.tail,row,offer,'return');
    }
    function askBack(previous,first,row,offer) {
      // Only a unique, adjacent, explicit “emas a VERB?” can supply the
      // verb. The ordinary reader must already have assigned this answer.
      if(first.reading!=='ok' || !sameTarget(first.target,[previous.number,1])) return;
      const q=previous.rows[0];
      if(q.gap!=='object' || q.expanded || !q.ws) return;
      const prompt=sharedFrame(q.ws,'?');
      if(!prompt || prompt.body.length!==3) return;
      const [what,who,verb]=prompt.body;
      if(what!=='эмас' || who!=='а' || !sharedVerbs.has(verb)) return;
      const report=first.expanded ? analyse(check(first.expanded),true) : first;
      const tail=selfReport(report);
      if(!tail || tail[0]!==verb) return;
      if(first.expanded) {
        const fragment=sharedFrame(first.ws);
        if(!fragment || first.kind!=='reply' || !noun(tail.at(-1)) ||
           spell([...fragment.prefix,'и',verb,...fragment.body,...fragment.suffix,'.'])!==report.text) return;
      }
      const open=row.ws && strip(row.ws).body[0]==='эмас';
      if(open || first.expanded) askListener(tail,row,offer,open?'open':'listener');
    }
    function sharePredicate(history,previous,row,offer) {
      const source=previous.rows[0];
      const target=sharedFrame(row.ws);
      if(!target) return;
      const {prefix,suffix}=target;
      const {negative}=row;
      let tail=selfReport(source,negative);
      if(!tail) {
        // A bare yes/no links to one immediately preceding question.
        // Never follow a numbered, inferred or nonadjacent reference.
        const q=history.at(-2)?.turn;
        if(!q || q.number!==previous.source || previous.reference || previous.implicit ||
           q.named || q.reference || q.rows.length!==1 || q.rows[0].gap!=='polar') return;
        const prompt=answeredPrompt(q.rows[0],source);
        if(!prompt || prompt.negative!==negative) return;
        tail=prompt.tail;
      }
      const core=negative?['мэсо','ли']:['мэсо'];
      const full=spell([...prefix,'и',...core,...tail,...suffix,'.']);
      if(row.brief) {
        const restored=analyse(check(full),true);
        if(!restored.also || restored.reading!=='ok') return;
        Object.assign(row,{expanded:full,reading:'ok',body:restored.body,
          notes:[negative?'Оба говорящих отрицают одно и то же о себе.':
            'Говорящий повторяет о себе то, что собеседник сказал о себе.']});
      } else if(offer && row.text===full) {
        row.short=spell([...prefix,...core,...suffix,'.']);
      }
    }
    function analyse(tokens,one) {
      const ws=tokens.map(word), {prefix,suffix,end}=strip(ws);
      if(ws.includes('мэсо')) {
        const parallel=alsoClause(tokens,ws,one);
        if(parallel) return parallel;
      }
      // A nominal address belongs to the speaker who actually said it.
      // Keep it outside the proposition when changing perspective.
      if (prefix.length && !greetings.has(prefix[0]) &&
          !tokens.slice(0,prefix.length).some(t=>t.error)) {
        const at=prefix.length;
        const tail=tokens.slice(at);
        if (tail.length && !strip(ws.slice(at)).prefix.length) {
          const row=suffix.length ? analyse(tail,one) : plain(tail,one);
          if (row.reading!=='outside') {
            const parts=[['Обращение',0,at-2],...row.parts.map(([label,i,j])=>[label,i+at,j+at])];
            const expanded=row.expanded && spell(prefix)+' '+row.expanded;
            return {...row,tokens,ws,parts,expanded,text:spell(ws)};
          }
        }
      }
      if(suffix.length && !tokens.slice(ws.length-suffix.length-Number(!!end)).some(t=>t.error)) {
        const at=ws.length-suffix.length-Number(!!end);
        const row=plain([...tokens.slice(0,at),...tokens.slice(at+suffix.length)],one);
        if(row.reading!=='outside') {
          if(row.expanded) row.expanded=row.expanded.replace(/[.?!]$/u,'')+spell(suffix)+end;
          for(let k=1;k<suffix.length;k+=2)
            row.parts.push([window.inputCheck.nickname(stock,suffix[k])?'Обращение':'Вежливая реплика',at+k,at+k]);
          return {...row,tokens,ws,text:spell(ws)};
        }
      }
      return plain(tokens,one);
    }
    function travelPosition(ws) {
      const i=Number(ws[0]==='ли');
      return i+Number(['тиа','нэо'].includes(ws[i]));
    }
    function plain(tokens,one) {
      const ws=tokens.map(word), text=spell(ws);
      const short=optional(()=>compact?.(tokens));
      let found, prior;
      if(short) {
        found={kind:short.kind,parts:[[short.kind==='group'?'Именная группа':'Краткая форма для речи',
          0,ws.length-1-Number(endMark.has(ws.at(-1)))]],notes:[],
          restored:spell(short.full)+(endMark.has(ws.at(-1))?ws.at(-1):'')};
      } else {
        found=optional(()=>complete.recognise(tokens,one));
        if(!found && !tokens.some(t=>t.error)) {
          prior=tokens.some(t=>stock[t.word]?.lexicalOnly) ? null : optional(()=>syntax(tokens,one));
          if(prior?.status==='ok') found={...prior,parts:legacyParts(prior,tokens),notes:[]};
          if(!found) {
            for(const read of readers) {
              const pick=optional(()=>read(tokens));
              if (pick && (!found || found.kind==='group')) found=pick;
              if (found && found.kind!=='group') break;
            }
          }
          if(!found) found=complete.parse(tokens)?.result;
          if(!found && ws.at(-1)==='.' && stock[ws[0]]?.group==='Предлоги') {
            const phrase=complete.parse(tokens.slice(0,-1))?.result;
            if(phrase?.kind==='group') found=phrase;
          }
          if(!found && ws.length===2 && days.has(ws[0]) && ws[1]==='.')
            found={kind:'group',parts:[['Время события',0,0]],notes:[]};
          if(!found && prior?.fragment)
            found={kind:'group',parts:legacyParts(prior,tokens),notes:[]};
        }
      }
      if(!found && ws.at(-1)==='.' && motion.has(ws[travelPosition(ws)]) &&
          !tokens.some(t=>t.error) && analyse(check('и '+text),false).reading==='ok')
        found={kind:'group',parts:[['Сказуемое',0,ws.length-2]],notes:[]};
      const row={tokens,ws,text,kind:found?.kind || 'outside',parts:found?.parts||[],
        notes:[...(found?.notes||[])],reading:'ok',expanded:found?.restored || found?.expanded};
      if (!found || !tokens.length || tokens.some(t=>t.error && !short)) {
        row.reading='outside';
        row.notes=['Этот отрывок пока не разбирается целиком.'];
        return row;
      }
      if(found.kind==='group') row.reading='context';
      if(found.kind==='interjection') {
        const end=ws.slice(1).join('');
        return {...row,act:found.act,register:found.register,body:[ws[0]],end,text:ws[0]+end,question:false};
      }
      row.gap=prior?.gap;
      const {prefix,body,end}=strip(ws);
      if(tokens.some(t=>/^\d+$/u.test(t.word))) {
        const parts=tokens.flatMap(t=>/^\d+$/u.test(t.word) && t.source==='Грамматика' ?
          t.gloss.split(' '):[word(t)]);
        const spoken=strip(parts).body;
        body.splice(0,body.length,...spoken);
      }
      row.body=body;
      row.end=end;
      const open=stock[body[0]]?.group==='Вопросительные слова' || body[0]==='эмкивэ';
      row.question=found.kind==='open' || found.kind==='question' ||
        found.kind!=='group' && end==='?' && (open || yesNo.has(body.at(-1)));
      if(one && (row.question || found.kind==='directive')) {
        const explicit=optional(()=>spoken?.read(tokens,true));
        const expanded=explicit?.restored || row.expanded;
        if(expanded) row.body=strip(expanded.match(/[аэиоупбтквсмнрл]+|[,.!?]/gu)).body;
        else if(prior?.main?.who?.supplied) {
          const offset=Number(open || times.has(body[0]));
          row.body=[...body.slice(0,offset),'а',...body.slice(offset)];
        }
        if(expanded) row.expanded=expanded;
        if(row.body.filter(w=>w==='а').length>body.filter(w=>w==='а').length) {
          row.notes.push('Пропущено обращение на «ты».');
          row.expanded=spell([...prefix,...row.body])+end;
        }
      }
      if(row.question && row.body[0]==='эмбо' && row.body.length===2 &&
         (person(row.body[1]) || noun(row.body[1]))) row.body=[...row.body,'ри'];
      if(yesNo.has(row.body.at(-1))) row.gap='polar';
      else if(open) row.gap ||= ({эмкуа:'goal',эмбо:'place',эмэн:'source',эмлу:'when',
        эмир:'actor',эмас:'object',эмси:'owner'})[body[0]];
      if(body[0]==='эмкивэ') row.gap='times';
      if(body[0]==='эмки' && !row.gap)
        row.gap=verb(body[2])?'countSubject':'countObject';
      if(found.kind==='courtesy' && body[0]==='мали') row.kind='greeting';
      return row;
    }
    // With only the legacy readers available, keep their original prepositions.
    const relations=new Set(window.inputComposition?.spatial || ['ин','ба','бо','ни','лав','нэн','бэпул','сапэр']);
    const locative=new Set(['боу','ниу','ину','эну','тоу','воу']);
    const firstVerb=ws=>ws.findIndex(verb);
    function polar(q,answer) {
      const v=travelPosition(answer);
      if(motion.has(answer[v])) {
        // A correction inherits the participant and tense only, never
        // negation, destination or result from the rejected predicate.
        const actor=flip(q.body.slice(0,1))?.[0] || q.body[0], i=firstVerb(q.body);
        if(!person(actor) || !motion.has(q.body[i]) || q.body.includes('тэ')) return;
        const full=[actor,...answer], time=q.body[i+1];
        if(tense.has(time) && !answer.some(w=>tense.has(w))) full.splice(v+2,0,time);
        return full;
      }
      if(!['ла','ли'].includes(answer[0]) || answer.length!==1) return;
      const positive=answer[0]==='ла';
      const proposition=q.body.slice(0,-1);
      const full=flip(proposition);
      if(!full || !full.length || full.some(w=>['мэн','эли','эна','на','эу','эла','мэти'].includes(w))) return;
      const actor=Number(times.has(full[0]));
      // Negate only a simple matrix predicate. In particular a rejection of
      // "only" does not specify which constituent the listener challenges.
      if(!positive) {
        if(!(person(full[actor]) || noun(full[actor]) || ['во','то'].includes(full[actor])) || full.some(w=>['бу','ам','иам','нэ','нэлу','наа','тэ'].includes(w))) return;
        const pos=actor+1;
        if(full[pos]==='ли') full.splice(pos,1);
        else if(verb(full[pos]) || ['ролу','тиа','нэо','сэ'].includes(full[pos])) full.splice(pos,0,'ли');
        else return;
      }
      return full;
    }
    // An object precedes any location, source or recipient. Both the
    // short answer and its inverse use exactly the same cut in the question.
    function objectSlot(words) {
      const i=words.findIndex(w=>relations.has(w) || w==='куа' || w==='эн');
      return i<0?words.length:i;
    }
    function objectWords(question,statement) {
      const frame=question.slice(1), at=objectSlot(frame);
      return statement.slice(at,at+statement.length-frame.length);
    }
    function openSlot(q,answer) {
      if(!answer.length || answer.some(w=>!stock[w] || ['ла','ли','бу','мо'].includes(w))) return;
      const question=q.body.slice(1), gap=q.gap;
      // Keep structurally compatible questions even if their group has
      // no automatic counterpart. Such a match prevents a silent choice.
      const full=flip(question) || question;
      if(full.includes('тэ') && !q.quotes || full.includes('на')) return;
      const one=answer.length===1, x=answer[0];
      const i=firstVerb(full), v=full[i];
      if(i<0) return;
      const group=one && (noun(x)||person(x)) || nominal.group(answer);
      if(gap==='place' || gap==='goal' || gap==='source') {
        const marker={place:'ин',goal:'куа',source:'эн'}[gap];
        if(['кэ','му','рибапо'].includes(v) && gap!=='place') {
          const focus=full[0]==='бу';
          const participant=one ? x : answer.length===2 && x===marker ? answer[1] : null;
          if(!participant || !person(participant) || full.includes(marker)) return;
          const body=focus?full.slice(1):full.slice();
          const before=marker==='эн' && body.includes('куа')?body.indexOf('куа'):body.length;
          body.splice(before,0,marker,participant,...(focus?['бу']:[]));
          return body;
        }
        if(!motion.has(v) && v!=='ри' && v!=='мэпу' &&
            !(gap==='place' && ['пи','би','бис','нум','ву','ко','мит','тули','ми'].includes(v))) return;
        if(one && locative.has(x) && gap==='place') return [...full,x];
        const marked=gap==='place'?relations.has(x):x===marker;
        const place=marked?answer.slice(1):answer;
        if(!place.length || !nominal.group(place) && !(marked && place.length===1 && person(place[0]))) return;
        if(!marked && !noun(x)) return;
        return [...full,...(marked?answer:[marker,...answer])];
      }
      if(gap==='selection' && one && ['то','во'].includes(x) && full[0]==='эн' &&
          stock[full[1]]?.op==='-ам' && person(full[2]) && i===3) {
        return [...full.slice(2),x,stock[full[1]].base];
      }
      if(gap==='actor' && group && i===0) return [...answer,...full];
      if(gap==='subject' && group && i===0) return [...answer,...full];
      if(gap==='object' && group) {
        const at=objectSlot(full);
        if(at<=i || at<full.length && full.some(w=>w==='бу' || w==='тэ')) return;
        return [...full.slice(0,at),...answer,...full.slice(at)];
      }
      if(gap==='when' && one && times.has(x)) {
        const explicit=full.find(w=>tense.has(w));
        if(days.has(x)) {
          // A day narrows the time of a direct motion question. Today can
          // contain a past or a future event. Never discard an explicit tense.
          if(explicit && !(i===1 && full.length===3 && full[0]==='и' && motion.has(v) &&
              full[2]===explicit && (x==='тумлэ' || x==='тум'+explicit))) return;
          return [x,...full];
        }
        const requested=val(points,x);
        if(requested && explicit && requested!==explicit) return;
        return [...full,x];
      }
      if(gap==='owner' && answer.length===2 && answer[0]===full.at(-1) && owner(answer[1]))
        return [...full,answer[1]];
      if(gap==='times') {
        const last=stock[answer.at(-1)];
        if(last?.op!=='-вэ' || !window.inputNumbers.integer([...answer.slice(0,-1),last.base]) ||
           !person(full[0])) return;
        return [full[0],...answer,...full.slice(1)];
      }
      if(gap==='countSubject' || gap==='countObject') {
        const counted=full.shift();
        const count=answer.at(-1)===counted ? answer.slice(0,-1):answer;
        if(!noun(counted) || !window.inputNumbers.integer(count)) return;
        return gap==='countSubject' ? [...count,counted,...full] : [...full,...count,counted];
      }
    }
    const nominal=window.inputNominal.prepare(stock);
    function quotedAnswer(q,row) {
      // Only the reporting clause can change. Run the new outer sentence
      // through the grammar with the original quotation as one opaque token.
      if(q.kind==='open' && q.reading==='ok' && q.quotes.length===1 && ['place','when'].includes(q.gap)) {
        if(!flip(q.body) || !sharedPlace() && q.body.some(w=>['тоу','воу'].includes(w))) return;
        const words=openSlot(q,row.body);
        if(!words?.includes('«…»')) return;
        const {prefix,suffix}=strip(row.ws);
        const outer=spell([...prefix,...words,...suffix])+(row.end||'.');
        const expanded=outer.replace('«…»',()=>q.quotes[0].literal);
        const blocks=layout.lines(expanded);
        if(blocks.length!==1 || blocks[0].quotes.length!==1) return;
        const parsed=optional(()=>composition(layout.lex(blocks[0],0,check,s=>s)));
        if(parsed?.kind!=='statement') return;
        return {expanded,notes:['Слова в кавычках не меняют участников разговора.']};
      }
      // Only a single, explicit reporting verb can be confirmed or
      // denied. Person changes apply to the outer clause alone.
      if(q.kind!=='question' || q.quotes.length!==1 || q.body.at(-1)!=='эм' ||
          row.body.length!==1 || !['ла','ли'].includes(row.body[0])) return;
      const words=flip(q.body.slice(0,-1));
      if(!words || !person(words[0])) return;
      const negative=words[1]==='ли';
      let i=negative?2:1;
      if(!['мит','тули','би','бис'].includes(words[i++])) return;
      if(tense.has(words[i])) i++;
      if(words[i]==='куа' && person(words[i+1])) i+=2;
      if(!['тэ «…» эт',': «…»','«…»'].includes(words.slice(i).join(' '))) return;
      if(row.body[0]==='ли') {
        if(negative) words.splice(1,1);
        else words.splice(1,0,'ли');
      }
      const {prefix,suffix}=strip(row.ws);
      const envelope=spell([...prefix,...words,...suffix]).replace(' :',':')+(row.end||'.');
      const literal=q.quotes[0].literal;
      return {expanded:envelope.replace('«…»',()=>literal),notes:['Слова в кавычках не меняют участников разговора.']};
    }
    // Reuse the grammar of short follow-up questions. Its two clauses
    // have a single viewpoint, so shift the old statement before parsing.
    const scope=optional(()=>window.inputScope.prepare(stock));
    function repeatQuestion(previous,tokens,explicit) {
      if(!scope || !previous.body || previous.question || previous.expanded || previous.end!=='.' ||
          tokens.at(-1)?.raw!=='?' || previous.quotes || previous.named) return;
      const body=tokens.slice(0,-1).map(word);
      if(!yesNo.has(body.at(-1)) || tokens.some(t=>t.error)) return;
      const again=body.includes('ролу');
      // With an unmarked repeated verb the everyday "you" reading may
      // compete. Require a deliberate reference to the original action.
      if(!again && (!explicit || !body.some((w,i)=>verb(w) && body.indexOf(w)<i))) return;
      if(previous.body.some(w=>['тоу','воу'].includes(w)) && !sharedPlace()) return;
      const words=flip(previous.body);
      if(!words) return;
      const context=check(spell(words)+'.');
      const result=scope([...context,...tokens]);
      if(!result?.expanded || result.kind!=='sequence') return;
      const expanded=result.expanded+'?';
      const restored=analyse(check(expanded),false);
      if(restored.reading!=='ok' || !restored.question) return;
      const parts=result.parts.filter(([,a])=>a>=context.length)
        .map(([role,a,b])=>[role,a-context.length,b-context.length]);
      return {expanded,kind:'question',reading:'ok',question:true,gap:restored.gap,
        body:restored.body,parts,notes:['Вопрос возвращает названное действие. Роли даны со стороны спрашивающего.']};
    }
    function briefRepeat(previous,row) {
      if(!row.question || !row.body || row.expanded || row.end!=='?' || !row.body.includes('ролу')) return;
      const marker=row.body.at(-1);
      const rest=[...(row.body.includes('ли')?['ли']:[]),'ролу',marker];
      for(const time of ['',...tense]) {
        const words=time?[time,...rest]:rest;
        if(!boundary.safe(words)) continue;
        const short=spell(words)+'?';
        if(repeatQuestion(previous,check(short),true)?.expanded===row.text) return short;
      }
    }
    // Construct candidate answers, then validate the resulting independent
    // utterance. Do not select by recency when two different readings fit.
    function resolve(previous,row) {
      if(!previous?.length || row.question || !row.body || !row.body.length) return;
      const pending=previous.filter(r=>r.question);
      if(!pending.length || !previous.at(-1).question || previous.some(r=>r.reading==='outside')) return;
      const polarity=['ла','ли'].includes(row.body[0]);
      const fragment=row.reading==='context' || polarity && row.body.length===1;
      if(!fragment) return;
      // Do not turn a bare polite request into evidence of what somebody
      // saw or did. Require one current, unquoted question about a desire.
      if(!polarity && strip(row.ws).suffix.includes('малэ') && nominal.group(row.body) &&
         (row.body.includes('мэли') || row.body.includes('ир') ||
          row.end!=='.' || pending.length!==1 || pending[0].quotes ||
          pending[0].body?.join(' ')!=='эмас а ми')) return;
      if(pending.some(q=>q.quotes)) {
        const match=pending.length===1 && quotedAnswer(pending[0],row);
        return match || {missing:true,notes:['Уточните, к какой реплике относится ответ.']};
      }
      if(scope && pending.length===1 && polarity && row.body.length===1 && pending[0].gap==='polar' &&
          pending[0].body.some(w=>['ам','иам','нэ','нэлу','мэви'].includes(w))) {
        const words=pending[0].body;
        if(!words.some(w=>person(w) || owner(w))) {
          const answer=optional(()=>scope(check(spell(words)+'? '+row.body[0]+'.'))?.reply?.full);
          const expanded=answer && answer+(row.end||'.');
          if(expanded && analyse(check(expanded),false).reading==='ok') {
            const {prefix,suffix}=strip(row.ws);
            return {expanded:(prefix.length?spell(prefix)+' ':'')+answer+spell(suffix)+(row.end||'.'),
              notes:['Ответ сохраняет порядок групп и область отрицания.']};
          }
        }
      }
      // Do not infer the intended time question by ruling out a conflicting day.
      if(row.body.length===1 && days.has(row.body[0]) &&
          pending.filter(q=>q.gap==='when').length>1 && pending.some(q=>
            q.gap==='when' && q.body?.some(w=>tense.has(w))))
        return {missing:true,notes:['Уточните, к какой реплике относится ответ.']};
      const readings=new Map();
      let unresolved=false;
      for(const q of pending) {
        const words=q.gap==='polar'?polar(q,row.body):openSlot(q,row.body);
        if(!words) continue;
        if(!flip(q.body) || !sharedPlace() && q.body.some(w=>['тоу','воу'].includes(w))) {unresolved=true;continue;}
        const text=spell(words);
        const checked=analyse(check(text+'.'),false);
        if(checked.reading==='ok' && !checked.question) readings.set(text,q);
      }
      if(!unresolved && readings.size===1 && !(polarity && pending.length!==1)) {
        const [[text,q]]=readings;
        const {prefix,suffix}=strip(row.ws);
        const expanded=(prefix.length ? spell(prefix)+' ' : '')+text+spell(suffix)+(row.end||'.');
        const switched=q.body.some(w=>['и','а','сули','сула'].includes(w));
        return {expanded,notes:[switched?'В ответе меняются роли «я» и «ты».':'Понятно только в этой беседе.']};
      }
      const blocked=pending.some(q=>!flip(q.body));
      return {missing:true,notes:[pending.length>1 ? 'Подходят разные вопросы. Повторите действие или предлог.' :
        unresolved && !blocked ? 'Уточните, у вас общее «здесь» или разные места.' :
        blocked ? 'Назовите участников явно. Состав группы мог измениться.' :
        polarity && pending[0].gap==='polar' && row.body[0]==='ли' ? 'Ответ отрицает высказывание целиком.' :
        'Этот ответ не заполняет пропуск в вопросе.']};
    }

    function explain(previous,row) {
      const match=resolve(previous,row);
      if(match) {
        row.reading=match.missing?'context':'ok';
        row.expanded=match.expanded && (row.lead||'')+match.expanded;
        row.notes=match.notes;
        if(match.expanded) row.kind='reply';
      } else if(row.body && ['ла','ли'].includes(row.body[0]) && row.body.length===1) {
        // In “ла. ила мо …!” the first sentence already answered a question.
        // Only the joint invitation remains open. A reaction or another
        // request in the same turn does not grant this inference.
        const last=previous?.at(-1);
        const afterAnswer=previous?.length===2 && previous[0].reading==='ok' && previous[0].kind==='reply' &&
          previous[0].body?.length===1 && ['ла','ли'].includes(previous[0].body[0]) &&
          last.body?.[0]==='ила' && last.body[1]==='мо';
        if((previous?.length===1 || afterAnswer) && last.reading==='ok' && ['request','directive'].includes(last.kind))
          row.kind=row.body[0]==='ла'?'accept':'decline';
        else {
          row.reading='context';
          row.notes=['Уточните, к какой реплике относится ответ.'];
        }
      }
      if(row.reading==='context' && !row.notes.length)
        row.notes.push('Без предыдущего вопроса или высказывания смысл неполон.');
    }
    function recoverShort(previous,row,markedOnly=false) {
      if(!previous || row.kind!=='statement' || !row.body || row.expanded ||
          row.end!=='.' || row.body.some(w=>['бу',',','тэ','на'].includes(w))) return;
      const {prefix,suffix}=strip(row.ws);
      const v=firstVerb(row.body);
      if(v<0) return;
      // Preserve voluntariness and affection. Never replace a declaration
      // of feeling with a mere yes or no, or silently remove an address.
      const options=[],tail=row.body.slice(v+1);
      for(const q of previous) {
        if(!q.question || !q.body) continue;
        // In a direct offer preserve the speaker's own marker of courtesy.
        // resolve() below checks the complete proposition, including the item.
        if(previous.length===1 && q.gap==='polar' && q.body[0]==='а' && q.body[1]==='ми' &&
           nominal.group(q.body.slice(2,-1)) && q.body.at(-1)==='эм' && row.body[v]==='ми') {
          if(suffix.includes('малэ') && v===1) options.push(['ла']);
          if(suffix.includes('малу') && v===2 && row.body[1]==='ли') options.push(['ли']);
        }
        if(q.gap==='polar' && row.body[1]==='ли' && row.body[v]==='ми' &&
           prefix.length && q.body.includes('ми') && !q.body.includes('ли')) options.push(['ли']);
        if(q.gap==='polar' && motion.has(row.body[v]) && person(row.body[0])) {
          const bare=row.body.slice(1);
          if(tense.has(row.body[v+1])) options.push([...bare.slice(0,v),...bare.slice(v+1)]);
          options.push(bare);
        } else if(['goal','source','place'].includes(q.gap)) {
          const link=tail.findIndex(w=>q.gap==='place'?relations.has(w):w===(q.gap==='goal'?'куа':'эн'));
          if(link===-1) continue;
          let end=tail.indexOf('куа',link+1);
          if(end<0) end=tail.length;
          if(!markedOnly) options.push(tail.slice(link+1,end));
          options.push(tail.slice(link,end));
        } else if(q.gap==='object' || q.gap==='owner') {
          // The entire noun group fills one slot, including count, quality
          // and owner. Dropping an adjective can change the referent.
          if(q.gap==='object') options.push(objectWords(q.body,row.body));
          else options.push(tail.slice(-2));
        } else if(q.gap==='actor' || q.gap==='subject') options.push(row.body.slice(0,v));
        else if(q.gap==='when') options.push(days.has(row.body[0]) ? row.body.slice(0,1) : tail.slice(-1));
        else if(q.gap==='times') options.push(row.body.slice(1,v));
        else if(q.gap==='countObject' && tail.at(-1)===q.body[1]) options.push(markedOnly?tail:tail.slice(0,-1));
        else if(q.gap==='countSubject' && row.body[v-1]===q.body[1]) options.push(row.body.slice(0,markedOnly?v:v-1));
      }
      for(const words of options) {
        if(!words.length || !boundary.safe(words)) continue;
        const text=spell([...prefix,...words,...suffix])+'.';
        const candidate=analyse(check(text),false);
        if(candidate.reading==='outside') continue;
        if(resolve(previous,candidate)?.expanded===row.text) return text;
      }
    }
    // Prefer a complete answer if the shortened turn no longer conveys
    // the same thought to a subsequent turn. Never stack two suggestions.
    function suggest(row,previous,one) {
      if(row.reading!=='ok' || !row.body || row.expanded || !row.end) return;
      const options=[];
      if(one) {
        const short=optional(()=>recoverShort(previous,row));
        if(short) options.push(short);
      }
      for(const module of [compact,complete.brief,spoken]) {
        const offers=optional(()=>module?.suggestions?.(row.tokens,module===spoken && one));
        for(const candidate of offers||[]) {
          const short=spell(candidate.short)+row.end;
          const shortened=check(short);
          const readBack=module===spoken ? spoken.read(shortened,one)?.restored :
            module===compact ? spell(compact(shortened)?.full||[])+row.end : module(shortened)?.restored;
          if(readBack===row.text) options.push(short);
        }
      }
      const series=optional(()=>complete.parse(row.tokens,'ok')?.suggestion);
      if(series?.short && series.expanded===row.text) options.push(series.short);
      return options.filter(t=>beats(t)<beats(row.text)).sort((a,b)=>beats(a)-beats(b))[0];
    }
    // NarrativeSubject.anchor / restore. A period carries the referent
    // alone. Do not copy tense, polarity or the identity of another actor.
    const third=new Set(['у','о','э']);
    function predicateStart(ws) {
      let i=Number(ws[0]==='ли');
      if(ws[i]==='сэ') i++;
      if(ws[i]==='тиа' || ws[i]==='нэо') i++;
      return verb(ws[i]) && !person(ws[0]) && !ws.includes('мо');
    }
    function continueStory(rows,offer) {
      for(let i=1;i<rows.length;i++) {
        const left=rows[i-1], right=rows[i];
        if(left.reading!=='ok' || left.end!=='.' || left.kind!=='statement' ||
            right.ws?.at(-1)!=='.' || right.tokens.some(t=>t.error) || right.ws.includes(',')) continue;
        const [actor,...first]=left.expanded ? check(left.expanded).map(word):left.ws;
        if(!third.has(actor) || !predicateStart(first) ||
            first.some(w=>w==='рэн' || w===',' || person(w) && w!==actor)) continue;
        if(right.reading==='ok') {
          if(!offer || !sameReferent() || right.kind!=='statement' || right.expanded || right.ws[0]!==actor) continue;
          const tail=right.ws.slice(1,-1);
          if(!predicateStart(tail) || !boundary.safe(tail)) continue;
          const text=spell(tail)+'.';
          if(analyse(check(text),false).reading!=='ok') right.short=text;
          continue;
        }
        if(!predicateStart(right.ws)) continue;
        const full=actor+' '+right.text;
        const restored=analyse(check(full),false);
        if(restored.reading!=='ok' || restored.kind!=='statement' || restored.expanded) continue;
        Object.assign(right,{reading:'ok',end:'.',expanded:full,kind:'statement',notes:['Пропущенное подлежащее'],
          parts:restored.parts.filter(([,a])=>a>0).map(([role,a,b])=>[role,a-1,b-1])});
      }
    }
    // Foreign material is opaque. Recognise an address by punctuation
    // and position; its spelling never joins the Laiu vocabulary.
    function address(tokens,text,one,speech) {
      if(tokens.some(t=>t.error || ['«','»'].includes(t.raw))) return;
      const ws=tokens.map(word), parts=[];
      let i=0;
      const close=at=>ws[at]==='‹'?ws.indexOf('›',at+1):-1;
      const first=close(0);
      if(first>0 && ws[first+1]===',' && ws[first+2]==='мали') {
        parts.push(['Вставка',0,first]);
        i=first+2;
      }
      if(ws[i]==='мали' && ws[i+1]===',') {
        parts.push(['Приветствие',i,i]);
        i+=2;
      }
      const start=i;
      if(ws[i]==='мэли') i++;
      const last=close(i);
      if(last<=i+1) return;
      parts.push(['Обращение',start,last]);
      const raw=text.slice(tokens[0].start,tokens.at(-1).end);
      if(last===ws.length-2 && ['.','!'].includes(ws.at(-1)) && (i || ws.at(-1)==='!'))
        return {kind:'greeting',reading:'ok',tokens,ws,parts,text:raw,notes:[]};
      if(ws[last+1]!==',' || last+2>=ws.length || close(last+2)!==-1) return;
      const tail=tokens.slice(last+2);
      if(tail.some(t=>['‹','›'].includes(t.raw))) return;
      const clause=tail.some(t=>t.quote)?quotation(tail,text,speech):analyse(tail,one);
      const addressedReply=(clause.kind==='answer' && clause.body?.length===1 &&
        ['ла','ли'].includes(clause.body[0])) || clause.reading==='context' && clause.kind==='group' &&
        (slotFor(clause.body?.[0]) || slotFor(clause.body?.at(-1))==='times' ||
         clause.body?.length && nominal.group(clause.body));
      if(!addressedReply && (clause.reading!=='ok' ||
          !['question','open','statement','directive','request'].includes(clause.kind))) return;
      for(const [role,a,b] of clause.parts) parts.push([role,last+2+a,last+2+b]);
      const lead=text.slice(tokens[0].start,tail[0].start);
      const expanded=clause.expanded && lead+clause.expanded;
      return {...clause,expanded,parts,tokens,ws:addressedReply?clause.ws:ws,text:raw,named:true,lead};
    }
    function split(tokens) {
      const blocks=[];
      let start=0, depth=0;
      for(let i=0;i<tokens.length;i++) {
        const c=tokens[i].raw;
        if(c==='«'||c==='‹') depth++;
        if((c==='»'||c==='›') && depth) depth--;
        if(!depth && (endMark.has(c) || c==='…' && i===start+1 && complete.interjection?.(tokens.slice(start,i+1)))) {
          // A single call may end in ?! or !!!. Keep the written emphasis with its word.
          if(i-start<=2 && tokens[i+1]?.raw==='!' && complete.interjection?.(tokens.slice(start,i+2))) continue;
          blocks.push(tokens.slice(start,i+1));
          start=i+1;
        }
      }
      if(start<tokens.length) blocks.push(tokens.slice(start));
      return blocks;
    }
    function quotation(tokens,text,speech) {
      const quotes=tokens.filter(t=>t.quote).map(t=>t.quote);
      const row={tokens,quotes,reading:'outside',kind:'quotation',parts:[],
        text:text.slice(tokens[0].start,tokens.at(-1).end),notes:[]};
      if(!speech) {
        row.notes=['Цитата сохранена дословно. Включи проверку речи в кавычках для её разбора.'];
        return row;
      }
      const invalid=tokens.find(t=>t.error);
      if(invalid) {row.notes=[invalid.error];return row;}
      const sole=tokens[0].quote && (tokens.length===1 ||
        tokens.length===2 && ['.','!'].includes(tokens[1].raw));
      const outer=sole ? {kind:'quotation',parts:[['Дословная цитата',0,0]],notes:[]} :
        optional(()=>composition(tokens));
      if(!outer || !['quotation','statement','question','open','sequence'].includes(outer.kind)) {
        row.notes=['Проверь слова автора и границы «тэ … эт».'];
        return row;
      }
      const children=quotes.flatMap(q=>q.scene.turns.flatMap(t=>t.rows));
      row.parts=outer.parts;
      row.notes=[...outer.notes,'Слова в кавычках не меняют участников разговора.'];
      row.kind=outer.kind;
      row.question=['open','question'].includes(outer.kind);
      if(row.question || outer.kind==='statement') row.body=tokens.slice(0,-1).map(word);
      if(outer.kind==='open') row.gap=questionSlot(row.body[0]);
      if(children.length && !children.some(r=>r.reading==='outside')) {
        row.reading=children.every(r=>r.reading==='ok')?'ok':'context';
        if(row.reading==='context') row.notes.push('Уточни, кто говорит внутри цитаты.');
      }
      return row;
    }
    const layout=window.inputScene;
    const composition=optional(()=>window.inputComposition.prepare(stock));
    const reply=optional(()=>window.inputReply.prepare(stock,{sharedPlace}));
    const budgetMessage='Не больше 64 предложений за раз. Разделите текст на части.';
    // Only words actually uttered in this clause can introduce a topic.
    // Do not infer anchors from an expansion, speaker label or inner thought.
    function topics({tokens,parts}) {
      // Use grammatical roles: the same opening word can denote a list
      // of objects, shared actions, an attributed thought or a quotation.
      const transparent=new Set(parts.filter(([role])=>
        role==='Группа предметов' || role==='Действия одного участника').map(([,i])=>i));
      let depth=0;
      const result=new Set();
      for(const [i,t] of tokens.entries()) {
        if(t.word==='тэ' && (depth || !transparent.has(i))) ++depth;
        else if(t.word==='эт' && depth) --depth;
        else if(!depth && t.word && noun(t.word)) {
          result.add(t.word);
          const adjective=tokens[i-1]?.word;
          if(stock[adjective]?.group==='Прилагательные' && nominal.group([adjective,t.word]))
            result.add(adjective+' '+t.word);
        }
      }
      return [...result];
    }
    // The topic has its own pause. Keep an affectionate greeting or a
    // named vocative before it outside every proposed edit.
    function topicStart(raw) {
      let i=raw[1]?.raw===',' && (greetings.has(raw[0].word) ||
        window.inputCheck.nickname(stock,raw[0].word)) ? 2:0;
      const name=i+Number(raw[i]?.word==='мэли');
      if(raw[name]?.raw==='‹') {
        const close=raw.findIndex((t,k)=>k>name && t.raw==='›');
        if(close>name+1 && raw[close+1]?.raw===',') i=close+2;
      }
      if(raw[i]?.word!=='лэм') return;
      const end=i+(stock[raw[i+1]?.word]?.group==='Прилагательные'?3:2);
      if(raw[end]?.raw!==',' || !raw[end-1].word || !noun(raw[end-1].word)) return;
      const words=raw.slice(i+1,end).map(word);
      if(words.length>1 && !nominal.group(words)) return;
      return {topic:spell(words),at:i,marker:raw.slice(0,end+1)};
    }
    const slotFor=w=>w==='куа'?'goal':w==='эн'?'source':relations.has(w)?'place':
      stock[w]?.op==='-вэ'?'times':times.has(w) && w!=='мэс'?'when':null;
    const questions={эмбо:'place',эмкуа:'goal',эмэн:'source',эмлу:'when',эмкивэ:'times'};
    const rolesByType=new Set(Object.values(questions));
    const questionSlot=w=>val(questions,w);
    const countRole=gap=>gap==='countObject' || gap==='countSubject';
    function openRole(row) {
      // Question slots are indexed by sentence, including greetings. An
      // invalid question competes, but can never supply the missing words.
      if(row.reading!=='ok') return row.tokens.map(t=>questionSlot(t.word)).find(Boolean) ||
        (row.tokens.some(t=>['эмки','эмси','эмир','эмас'].includes(t.word))?'nominal':'');
      if(!row.question) return '';
      if(rolesByType.has(row.gap) || row.gap==='selection') return row.gap;
      if(countRole(row.gap)) return 'count:'+row.body[1];
      if(row.gap==='owner') return 'owner:'+row.body.at(-1);
      if(['actor','subject','object'].includes(row.gap)) return 'nominal';
      return '';
    }
    const openingRow=rows=>rows[0].kind==='greeting'?rows[1]:rows[0];
    function soleQuestion(turn) {
      if(!turn) return;
      const row=openingRow(turn.rows);
      if(row===turn.rows.at(-1) && row?.question && !row.quotes) return row;
    }
    function answerRoles(words,fragment) {
      const markers=slotFor(words.at(-1))==='times'?words.slice(-1):words.slice(0,1);
      const roles=new Set((fragment?markers:words).map(slotFor).filter(Boolean));
      for(let i=1;i<words.length;i++) {
        if(owner(words[i]) && noun(words[i-1])) roles.add('owner:'+words[i-1]);
        if(noun(words[i]) && window.inputNumbers.integer([words[i-1]])) roles.add('count:'+words[i]);
      }
      return roles;
    }
    // A counted or possessed noun may equally answer “who?” or “what?”.
    // Preserve such alternatives in the search rather than guessing a role.
    const compatibleRole=(slot,role)=>slot===role || slot==='nominal' && role.includes(':');
    function findPart(history,pair,role) {
      const nominal=role.includes(':');
      const pool=nominal ? history.map(t=>t.slots.includes('nominal') ?
        {...t,slots:t.slots.map(s=>compatibleRole(s,role)?role:s)}:t) : history;
      return layout.implicitClause(pool,pair.speaker,pair.listener,role);
    }
    // Closure checks semantic identity regardless of optional speech edits.
    function fullAnswer(q,row) {
      if(row.question || !q.body || !flip(q.body)) return false;
      if(row.quotes || q.quotes) {
        if(row.quotes?.length!==1 || q.quotes?.length!==1 ||
            row.quotes[0].literal!==q.quotes[0].literal) return false;
      }
      const full=row.expanded ? analyse(check(row.expanded.slice(row.lead?.length||0)),false) : row;
      if(full.reading!=='ok' || !full.body || full.question) return false;
      if(!sharedPlace() && q.body.some(w=>['тоу','воу'].includes(w))) return false;
      const body=full.body;
      let answer;
      if(q.gap==='selection') answer=body.slice(-2,-1);
      else if(q.gap==='owner') answer=body.slice(-2);
      else if(q.gap==='object') answer=objectWords(q.body,body);
      else if(q.gap==='actor' || q.gap==='subject') answer=body.slice(0,body.length-q.body.length+1);
      else if(q.gap==='countObject') answer=body.slice(q.body.length-2);
      else if(q.gap==='countSubject') answer=body.slice(0,body.length-q.body.length+2);
      else {
        const i=body.findIndex(w=>slotFor(w)===q.gap);
        if(i<0) return false;
        const end=body.findIndex((w,j)=>j>i && (w==='куа' || w==='бу'));
        answer=q.gap==='when' ? [body[i]] : q.gap==='times' ? body.slice(1,i+1) :
          body.slice(i,end<0?body.length:end);
      }
      const restored=openSlot(q,answer);
      return restored?.length===body.length && restored.every((w,j)=>w===body[j]);
    }
    function answeredPart(history,previous,row) {
      if(!previous || !row || row.question || row.reading!=='ok') return;
      const questions=previous.rows.filter(q=>q.question && openRole(q));
      // A demonstrative can pick one member of a set. The restored
      // noun was not spoken and must not also answer a second object gap.
      const reply=row.kind==='reply' && row.expanded;
      const answered=reply && questions.length===1 && openRole(questions[0])!=='nominal' ? questions :
        questions.filter(q=>reply && questions.length>1 ?
          resolve([q],{...row,reading:'context',expanded:undefined})?.expanded===row.expanded :
          fullAnswer(q,row));
      if(answered.length!==1) return;
      const j=history[previous.number-1].turn.rows.indexOf(answered[0]);
      if(j>=0) return [previous.number,j+1];
    }
    function delayed(history,pair,previous,row) {
      if(!row.body || row.question || row.quotes && row.kind!=='statement') return;
      const fragment=row.reading==='context' && row.kind==='group';
      if(!fragment && (row.reading!=='ok' || row.kind!=='statement')) return;
      const words=row.expanded ? analyse(check(row.expanded.slice(row.lead?.length||0)),false).body : row.body;
      if(!words || fragment && !row.end) return;
      const roles=answerRoles(words,fragment);
      const current=soleQuestion(previous);
      if(current) {
        const key=openRole(current);
        if(key && key!=='nominal' && (roles.has(key) || fragment && !roles.size)) {
          if(!findPart(history,pair,key)[0]) return {competing:true};
          return;  // regular adjacent reply
        }
      }
      let found;
      for(const role of roles) {
        const [n,j]=findPart(history,pair,role);
        if(!n) {
          if(history.length>1 && previous?.rows.some(q=>compatibleRole(openRole(q),role))) return {competing:true};
          continue;
        }
        const turn=history[n-1].turn;
        const q=turn.rows[j-1];
        if(!q || openRole(q)!==role) continue;
        const short=fragment || row.named ? undefined : recoverShort([q],row,true);
        if(fragment ? !resolve([q],row)?.expanded : !short && !fullAnswer(q,row)) continue;
        if(found) return {competing:true};
        found={prior:{...turn,rows:[q],tokens:q.tokens},short,role,target:[n,j]};
      }
      return found;
    }
    // Each cue has its own lifetime. Only a speaker's explicit, current
    // declaration can be a source. Labels, inferred words and quoted speech
    // do not supply a place or identify an object.
    function observation(rows) {
      const current={};
      for(const row of rows) {
        if(row.question || row.quotes || !row.body) continue;
        // A denial or a change of place may itself have been abbreviated.
        // Consult the reconstruction for cancellation, never for a new cue.
        const w=row.expanded ? analyse(check(row.expanded),false).body : row.body;
        if(!w) {current.place=current.object=null;continue;}
        const [actor,v,...rest]=w;
        if(w.some(x=>motion.has(x) || tense.has(x) || times.has(x) || x==='вэпук')) {
          current.place=current.object=null;
          continue;
        }
        const place=actor==='и', kind=place?'place':'object';
        if(!place && actor!=='то') continue;
        // “I am drinking tea in the garden” can invalidate “at the
        // market”, but it is not itself a declaration of my location.
        if(place && !row.anchor && rest.some(x=>relations.has(x))) current.place=null;
        if(v==='ли' && rest[0]==='ри') current[kind]=null;
        if(v!=='ри') continue;
        const group=place?rest.slice(1):rest;
        const exact=rows.length===1 && !row.expanded && !row.named && row.kind==='statement' &&
          row.end==='.' && row.text===spell(w)+'.' && (!place || relations.has(rest[0])) &&
          (group.length===1 || group.length===2 && stock[group[0]]?.group==='Прилагательные') &&
          noun(group.at(-1)) && stock[group.at(-1)]?.op!=='-ам' && nominal.group(group);
        current[kind]=exact?rest:null;
      }
      return current;
    }
    function reported(history,from,to,kind) {
      const turns=history.map(t=>{
        const words=t.observed?.[kind];
        return {speaker:t.speaker,listener:t.listener,ok:t.ok,reset:words===null,site:words?.join(' ')||''};
      });
      const n=layout.reportedPlace(turns,from,to);
      if(n) return {n,words:history[n-1].observed[kind]};
    }
    // A reply containing “here” belongs to the respondent. In a yes/no
    // question it belongs to the person who asked. Never swap that centre
    // just because the next turn reverses the pronouns.
    function situated(history,pair,previous,row,explicit=false) {
      if(!row.body || row.question || row.quotes || row.named || row.expanded || row.end!=='.') return;
      const available=kind=>kind==='place'?fixedSites():fixedFocus();
      const {speaker,listener}=pair;
      const current=soleQuestion(previous);
      if(current?.gap==='polar' && (row.text==='ла.' || row.text==='ли.')) {
        const word=current.body.at(-2);
        const kind=word==='тоу'?'place':word==='то'?'object':null;
        if(!kind || !available(kind)) return;
        const ref=reported(history,listener,speaker,kind);
        if(!ref || current.body.length!==4 || current.body[0]!=='а' ||
           current.body[1] !== (kind==='place'?'ри':'пи')) return {missingCue:true};
        const question={...current,body:[...current.body.slice(0,2),...ref.words,'эм']};
        const whole=resolve([question],row)?.expanded;
        if(!whole) return {missingCue:true};
        return {prior:previous,role:kind,anchor:ref.n,whole,
          target:[previous.number,previous.rows.indexOf(current)+1]};
      }
      const marked=row.text==='тоу.'?'place':row.text==='то.'?'object':null;
      if(!marked && (row.kind!=='statement' || row.reading!=='ok')) return;
      for(const [kind,form,slot] of [['place','тоу.','place'],['object','то.','nominal']]) {
        if(!available(kind) || marked && marked!==kind) continue;
        const ref=reported(history,speaker,listener,kind);
        if(!ref || !marked && !row.text.endsWith(' '+spell(ref.words)+'.')) continue;
        // A written number or a spoken topic narrows the possible
        // questions. It cannot change who witnessed the place or gesture,
        // nor bring an answered question back to life.
        const pool=explicit ? history.map(t=>({...t,slots:t.slots.map((role,i)=>
          previous.rows.includes(t.turn.rows[i])?role:'')})) : history;
        const [n,j]=layout.implicitClause(pool,speaker,listener,slot);
        if(!n) continue;
        const turn=history[n-1].turn, q=turn.rows[j-1];
        if(q.gap!==kind || q.quotes || q.body.some(w=>['тоу','воу','то','во'].includes(w))) continue;
        const fragment=analyse(check(spell(ref.words)+'.'),false);
        if(fragment.kind!=='group' || fragment.reading!=='context') continue;
        const whole=resolve([q],fragment)?.expanded;
        if(!whole || !marked && whole!==row.text) continue;
        if(!marked) {
          if(explicit) continue;
          const ordinary=recoverShort([q],row,current!==q);
          if(ordinary && beats(ordinary)<=beats(form)) continue;
        }
        return {prior:{...turn,rows:[q],tokens:q.tokens},role:kind,target:[n,j],anchor:ref.n,
          whole:marked?whole:undefined,short:marked?undefined:form};
      }
      if(marked && available(marked)) return {missingCue:true};
    }
    function addresses(group,head,number) {
      if(group) return {speaker:head.speaker||'',listener:head.listener||''};
      return number%2?{speaker:'B',listener:'A'}:{speaker:'A',listener:'B'};
    }
    function select(history,pair,cue) {
      const n=layout.recall(history,pair.speaker,pair.listener,cue);
      if(!n) return null;
      const prior=history[n-1].turn;
      if(typeof cue==='number') return prior;
      const rows=prior.rows.filter(row=>topics(row).includes(cue));
      if(rows.length!==1) return null;
      return {...prior,rows,tokens:rows[0].tokens};
    }
    function spokenCue(history,pair,prior) {
      // A word in another sentence might select only part of the target.
      if(prior.rows.length!==1) return;
      const candidates=history[prior.number-1].topics.filter(w=>
        boundary.safe(['лэм',...w.split(' ')]) && select(history,pair,w)?.number===prior.number);
      const best=candidates.sort((a,b)=>beats(a)-beats(b)||a.length-b.length)[0];
      return best && 'лэм '+best+', ';
    }
    function pauseForTopic(row,message) {
      if(row.reading!=='outside') row.reading='context';
      row.notes=[message];
      delete row.expanded;
      delete row.short;
    }
    const countBeats=tokens=>tokens.reduce((n,t)=>n+beats(/^\d+$/u.test(t.word) && t.source==='Грамматика' ?
      t.gloss:t.word||''),0);
    const sameTarget=(a,b)=>a?.[0]===b?.[0] && a?.[1]===b?.[1];
    const experience=optional(()=>window.inputExperience.prepare(stock,
      {layout,check,analyse,decode,flip,topics,fullAnswer,verb,spell,strip,beats,boundary}));
    // Resolve the listener from an explicit address before interpreting
    // "again". Preserve the original characters and pronunciation note.
    function namedEpisode(text,raw,pair,events,issue) {
      const n=layout.vocative(raw)?.end;
      if(!n || n>=raw.length || raw[n-1].raw!==',' || raw.some(t=>t.error || t.quote)) return;
      const tail=raw.slice(n);
      if(tail.some(t=>t.raw==='‹' || t.raw==='›')) return;
      const marker=topicStart(tail);
      if(marker?.at || marker?.marker.length===tail.length) return;
      const clause=analyse(tail.slice(marker?.marker.length||0),true);
      const envelope=strip(clause.ws);
      if(envelope.prefix.length || envelope.suffix.length) return;
      const result=experience.recover(events,pair,clause,marker,issue) ||
        (!issue && !marker && experience.shorten(events,pair,clause));
      if(!result) return;
      const lead=text.slice(raw[0].start,raw[n].start);
      const parts=(result.parts||clause.parts).map(([role,i,j])=>[role,n+i,n+j]);
      return {...clause,...result,tokens:raw,parts:[['Обращение',0,n-2],...parts],lead,named:true,
        text:lead+clause.text,expanded:result.expanded && lead+result.expanded,editAt:n};
    }
    let innerReader;
    function read(text,mode=false,speech=false,offer=true,budget={left:64}) {
      if(typeof text!=='string' || text.length>4096) return;
      const group=mode==='group', routes=layout.routing();
      const pendingQuestions=new WeakMap();
      const nounQuestion=r=>r.question && !r.quotes && openRole(r)==='nominal';
      const polarQuestion=r=>r.question && r.gap==='polar' && !r.quotes;
      const turns=[],all=[],history=[];
      const background=experience?.load(group || mode===true ? experiences():'',group) || {events:[],cost:0};
      let events=background.events.slice(), experienceIssue=background.unbound && background.issue;
      const ground=(group || mode===true) && (fixedSites() || fixedFocus());
      function infer(pair,previous,row,explicit) {
        if(explicit && !previous) return;
        const match=ground && situated(history,pair,previous,row,!!explicit);
        if(explicit) return match;
        if(match) return match;
        if(history.length>1 || !previous || previous.rows.length>1)
          return delayed(history,pair,previous,row);
      }
      let previous=null,number=0;
      for(const block of layout.lines(text)) {
        const {line,start}=block;
        if(!line.trim()) {
          if(turns.length) {events=[];experienceIssue='';}
          previous=null;number=0;history.length=0;routes.clear();continue;}
        const dash=layout.dashLength(line);
        const head=group ? layout.header(line.slice(dash)) : {speaker:'',listener:'',skip:0};
        const offset=dash+head.skip;
        const pointer=group || mode===true ? layout.pointer(line,offset):{skip:offset};
        const issue=block.error || head.error || pointer.error;
        if(issue) {
          if(--budget.left<0) return {error:budgetMessage};
          const draft=pointer.draft && !head.error && !block.error;
          const row={tokens:[],text:line,reading:draft?'context':'outside',parts:[],
            kind:draft?'draft':'outside',notes:[issue]};
          const turn={number:++number,rows:[row],tokens:[],speaker:head.speaker||'',listener:head.listener||'',source:0};
          turns.push(turn);
          // A malformed copy of the same question must still prevent
          // silent fallback to the first occurrence of its topic.
          const outer=line.slice(offset).replace(/«[^«»]*»|‹[^‹›]*›/gu,' ');
          const visible=decode(outer).toLowerCase().match(/[аэиоупбтквсмнрл]+/gu)||[];
          history.push({...addresses(group,head,number-1),ok:false,topics:visible.filter(noun),
            slots:visible.map(w=>questionSlot(w) || (['эмки','эмси','эмир','эмас'].includes(w)?'nominal':'')),answers:[],turn});
          if(group && turn.speaker) routes.record(turn,false);
          else routes.clear();
          previous=null;
          continue;
        }
        const raw=layout.lex(block,pointer.skip,check,decode);
        if(!raw.length) continue;
        const topical=(group || mode===true) && topicStart(raw);
        const marker=topical?.marker||[];
        const tokens=marker.length && raw.length>marker.length ? raw.slice(marker.length):raw;
        const labeled=group && topical?.at?layout.directed(head,raw):head;
        const target=group?layout.directed(labeled,tokens):head;
        const {speaker,listener,conflict}=target;
        const one=group?!!listener && !conflict:mode===true;
        const pair=addresses(group,target,number);
        const cue=pointer.number || topical?.topic;
        let reference;
        if(cue) {
          previous=one?select(history,pair,cue):null;
          const bad=topical && (pointer.number || tokens===raw || marker.some(t=>t.error));
          if(bad) previous=null;
          reference={cue,marker,at:topical?.at||0,bad};
          if(pointer.number && previous) {
            reference.start=start+pointer.start;
            reference.end=start+pointer.skip;
          }
        } else if(group) previous=conflict?null:routes.previous(target);
        const quoted=block.quotes.length || /[‹›]/u.test(line);
        // Parse each quoted passage in its own empty scene. Its participants
        // and questions never enter the reporter's conversation. Quoted words
        // are counted once and must never be edited by an outside suggestion.
        for(const t of raw) {
          all.push(t);
          if(!t.quote || !speech) continue;
          const original=text.slice(t.start+1,t.end-1);
          if(!original.trim()) {t.error='Внутри кавычек нужна реплика.';continue;}
          innerReader ||= prepare(stock,{check,syntax,readers,complete,compact,decode});
          const inner=innerReader.read(original,layout.innerMode(original),true,false,budget);
          if(inner.error) return inner;
          t.quote.scene=inner;
          // Quoted replies are immutable. Never offer an edit inside them.
          for(const child of inner.turns) if(child.reference) {
            delete child.reference.spoken;
            delete child.reference.start;
            delete child.reference.end;
          }
          for(const part of inner.tokens) {
            part.start+=t.start+1;
            part.end+=t.start+1;
            all.push(part);
          }
        }
        const clauses=split(tokens);
        if((budget.left-=clauses.length)<0) return {error:budgetMessage};
        const rows=clauses.map(part=>{
          const insert=part.some(t=>t.raw==='‹' || t.raw==='›');
          if(insert) {
            const named=address(part,text,one,speech);
            if(named) return named;
          }
          if(part.some(t=>t.quote)) return quotation(part,text,speech);
          if(!insert) return analyse(part,one);
          return {tokens:part,text:text.slice(part[0].start,part.at(-1).end),reading:'outside',
            kind:'outside',parts:[],notes:['Проверь парные кавычки «…», „…“, “…” и ‹…›.']};
        });
        if(one && rows.length===2 && !reference && !quoted) askListener(selfReport(rows[0]),rows[1],offer);
        continueStory(rows,offer && mode===false);
        const first=rows[0];
        const response=openingRow(rows);
        const canRecall=experience && one && !pointer.number && !reference?.bad &&
          rows.length===1 && (experienceIssue || experience.active(events,pair,topical?.topic));
        const episode=canRecall && (quoted ? group && namedEpisode(text,raw,pair,events,experienceIssue) :
          experience.recover(events,pair,first,topical,experienceIssue) ||
          (!reference && !experienceIssue && experience.shorten(events,pair,first)));
        if(episode) {
          if(!offer) delete episode.short;
          Object.assign(first,episode);
          previous=null;
          reference=undefined;
        }
        const inferred=!episode && one && response && history.length && infer(pair,previous,response,reference);
        if(inferred && !reference) previous=inferred.prior;
        const used=one && !inferred && previous && !previous.rows[0].memory && !quoted && !previous.named && previous.rows.length===1 &&
          previous.rows[0].reading==='ok' && !rows.some(r=>r.tokens.some(t=>t.error));
        // A whole-turn reader must not resolve an ambiguous “yes” just
        // because the speaker follows it with a reciprocal question.
        const pendingPair=rows.length===2 && !reference && pendingQuestions.get(previous);
        const ambiguousAnswer=pendingPair?.polar>1 && first.body?.length===1 &&
          ['ла','ли'].includes(first.body[0]);
        let linked=!!episode, echoShort;
        if(first.also && rows.length===1) {
          if(used && !reference && history.at(-1)?.turn===previous)
            sharePredicate(history,previous,first,offer);
          linked=true;
        } else if(used && !ambiguousAnswer) {
          const repeated=rows.length===1 && optional(()=>repeatQuestion(previous.rows[0],tokens,!!reference));
          // A personal reaction such as “I don't know” never selects a
          // question further back in the conversation.
          const personal=!reference && history.length===1;
          const match=optional(()=>echo?.read(previous.tokens,tokens)) ||
            optional(()=>reply?.read(previous.tokens,tokens,personal));
          if(repeated) {
            Object.assign(first,repeated);
            linked=true;
          } else if(match) {
            const last=rows.at(-1), part=last.tokens;
            const full=rows.length===2 ? match.restored.slice(first.text.length).trim() : match.restored;
            const restored=analyse(check(full),true);
            if(rows.length===2) explain(previous.rows,first);
            Object.assign(last,{reading:'ok',expanded:full,notes:match.notes,
              kind:restored.question?'question':['wish','directive'].includes(restored.kind)?restored.kind:
                match.personal?'statement':'reply',
              question:restored.question,gap:restored.gap,
              body:restored.body,parts:[['Ответ собеседника',0,part.length-1]]});
            linked=true;
          } else if(offer) {
            const option=optional(()=>echo?.suggest(previous.tokens,tokens)) ||
              optional(()=>reply?.suggest(previous.tokens,tokens,personal));
            if(option) echoShort=rows.length===2 ? option.short.slice(first.text.length).trim():option.short;
          }
        }
        for(const [index,row] of rows.entries()) {
          if(linked) break;
          if(index===1 && rows.length===2 && used && !reference && !previous.reference &&
             history.at(-1)?.turn===previous) {
            const q=previous.rows[0];
            if(q.gap==='polar' && !ambiguousAnswer) returnQuestion(q,first,row,offer);
            if(q.gap==='object' && !(pendingPair?.nominal>1)) askBack(previous,first,row,offer);
          }
          const opening=index===0 || index===1 && first.kind==='greeting';
          // Different sentences of one reply may answer different turns.
          // A single missing fact can only be supplied once within that reply.
          let link=row===response ? inferred : !opening && one && (!reference || previous) &&
            rows.slice(0,index).every(r=>r.reading==='ok' && !r.question) &&
            infer(pair,pointer.number?previous:null,row,pointer.number);
          if(link?.anchor && index>0 && observation(rows.slice(0,index))[link.role]!==undefined)
            link=link.whole?{missingCue:true}:undefined;
          if(link?.target && rows.some(r=>sameTarget(r.target,link.target))) link={competing:true};
          const direct=one && (opening || pointer.number && index>0) && previous;
          // A second answer may belong to another part of the very
          // same exchange. Require a unique match even among filled slots.
          if(!link && !direct && one && !reference && index>0 && row.reading==='context' &&
             rows.slice(0,index).every(r=>r.reading==='ok' && !r.question)) {
            const n=rows[index-1].target?.[0];
            const turn=n && history[n-1]?.turn;
            if(turn?.rows?.length>1 && turn.rows.filter(q=>q.question).length>1) {
              const matches=turn.rows.flatMap((q,j)=>q.question && resolve([q],row)?.expanded?[j]:[]);
              if(matches.length===1) {
                const j=matches[0], target=[n,j+1];
                if(!rows.some(r=>sameTarget(r.target,target)))
                  link={prior:{...turn,rows:[turn.rows[j]]},target};
              }
            }
          }
          const prior=link ? link.prior?.rows : direct?.rows;
          // Sending the second offer on a new line must not make “yes”
          // unambiguous. An explicit number or topic still chooses one.
          const pending=!link && !reference && pendingQuestions.get(direct);
          const nounChoice=pending?.nominal>1, polarChoice=pending?.polar>1;
          const multiple=nounChoice || polarChoice;
          if((nounChoice && row.kind==='group' && row.reading==='context' && nominal.group(row.body)) ||
             (polarChoice && row.body?.length===1 && ['ла','ли'].includes(row.body[0]))) {
            pauseForTopic(row,'Подходят разные вопросы. Назови тему или повтори фразу целиком.');
            continue;
          }
          if(link?.missingCue) {
            pauseForTopic(row,'Неясно, на что указывает собеседник. Назови место или предмет.');
            continue;
          }
          if(link?.whole) {
            Object.assign(row,{reading:'ok',expanded:link.whole,kind:'reply',notes:[]});
          } else if(row.reading!=='outside' && !row.quotes) explain(prior,row);
          if(!link && direct) {
            row.target=answeredPart(history,direct,row);
            if(row.target && rows.some(r=>r!==row && sameTarget(r.target,row.target))) {
              delete row.target;
              if(row.kind==='reply') {
                row.reading='context';
                delete row.expanded;
                row.notes=['На этот вопрос уже ответили. Уточни, какой ответ ты хочешь изменить.'];
              }
              continue;
            }
          }
          if(link) {
            if(link.competing && row.reading==='context')
              row.notes=['Подходят разные вопросы. Назови тему или повтори фразу целиком.'];
            if(link.target) row.target=link.target;
            if(link.anchor) {
              row.anchor=link.anchor;
              row.cueKind=link.role;
              if(row.text==='тоу.') row.parts=[['Место',0,0]];
              row.notes.push(link.role==='place'?'Место названо раньше в этой беседе.':'Собеседник показывает на тот же предмет.');
            }
            if(offer && link.short) row.short=link.short;
            if(row.kind==='reply' && row.expanded) row.notes.push('Форма ответа подходит к одному открытому вопросу этой пары.');
            continue;
          }
          if(offer && !conflict && row.reading==='ok' && !row.named && !row.quotes && !pointer.number) {
            if(row===rows.at(-1) && echoShort) row.short=echoShort;
            if(row.expanded && prior?.length===1 && prior[0].kind==='open' && !prior[0].quotes) {
              const full=analyse(check(row.expanded),false);
              if(full.reading==='ok') row.short ||= optional(()=>recoverShort(prior,full));
            }
            if(prior?.length===1) row.short ||= optional(()=>briefRepeat(prior[0],row));
            row.short ||= suggest(row,multiple ? undefined : prior,one);
          }
        }
        if(experience && one && !quoted && !reference && rows.length===1 && first.reading==='outside') {
          // A well-formed "again?" with no antecedent calls for a repair.
          const missing=experience.recover([],pair,first);
          if(missing) Object.assign(first,missing);
        }
        if(conflict) {
          for(const row of rows) {
            if(row.reading==='ok') row.reading='context';
            row.notes.push('Сверь обращение и подпись. Для разных адресатов начни новую строку.');
            delete row.short;
          }
        } else if(group && !listener) for(const row of rows) {
          const addressed=w=>canonical(owner(w)?stock[w].base:w)==='а';
          const twoCalls=!greetings.has(row.ws?.[0]) && row.parts.filter(([role])=>role==='Обращение').length>1;
          if(row.reading==='ok' && (twoCalls || (row.body || row.tokens.map(t=>t.word).filter(Boolean)).some(addressed))) {
            row.reading='context';
            row.notes.push(twoCalls?'Неясный адресат':'Назови адресата. «Ты» здесь может относиться к разным людям.');
            delete row.short;
          }
        }
        if(reference && !previous) {
          const message=reference.bad?'Сначала укажи одну тему. Для нового ответа начни новую строку.':
            pointer.number?'Укажи адресата и номер его реплики к тебе в этой сцене.':
            'Тема должна быть названа в одной реплике собеседника. Уточни номер или повтори вопрос.';
          for(const row of rows) pauseForTopic(row,message);
        }
        const turn={number:++number,rows,tokens,named:!!quoted,speaker,listener,source:previous?.number||0,implicit:inferred?.role,reference};
        turns.push(turn);
        const valid=rows.every(r=>r.reading==='ok');
        if(valid && pointer.number && previous) reference.spoken=spokenCue(history,pair,previous);
        if(valid && linked && response) response.target=answeredPart(history,previous,response);
        if(one) experience?.record(events,history,turn,pair,valid);
        history.push({...pair,ok:valid,topics:[...new Set(rows.flatMap(topics))],turn,
          observed:ground?observation(rows):undefined,slots:rows.map(openRole),answers:rows.map(row=>row.target).filter(Boolean)});
        if(group) {
          // Look up the previous message in the same direction. Switching
          // partners, answering or starting a new scene clears this route.
          // A run of messages can mix questions. Asking a yes/no question
          // between two object questions doesn't answer either of them.
          if(valid && rows.some(r=>r.question && !r.quotes)) {
            const earlier=routes.previous({speaker:listener,listener:speaker});
            const prev=pendingQuestions.get(earlier);
            pendingQuestions.set(turn,{
              nominal:(prev?.nominal||0)+rows.filter(nounQuestion).length,
              polar:(prev?.polar||0)+rows.filter(polarQuestion).length
            });
          }
          routes.record(turn,valid);
        }
        else previous=one && valid ? turn:null;
      }
      let shorter=text, saved=0;
      for(const row of turns.flatMap(t=>t.rows).reverse()) if(row.short) {
        // A written number still costs all the vowels of its spoken name.
        const edit=row.editAt || 0;
        const first=row.tokens[edit];
        const delta=countBeats(edit?row.tokens.slice(edit):row.tokens)-beats(row.short);
        if(/^\d+$/u.test(first.word) && first.source==='Грамматика' && row.short===first.gloss+'.')
          row.short=first.raw+'.';
        if(delta<=0) {delete row.short;continue;}
        row.saved=delta;
        saved+=delta;
        shorter=shorter.slice(0,first.start)+row.short+shorter.slice(row.tokens.at(-1).end);
      }
      if(offer && saved) {
        // Re-read the WHOLE edited exchange with offers disabled. The same
        // reply may have relied on precisely the detail that was removed.
        const back=read(shorter,mode,speech,false);
        const same=back?.turns?.length===turns.length && countBeats(all)-back.beats===saved && turns.every((t,i)=>{
          const b=back.turns[i];
          return b.number===t.number && b.source===t.source && b.implicit===t.implicit && b.reference?.cue===t.reference?.cue &&
            b.speaker===t.speaker && b.listener===t.listener &&
            b.rows.length===t.rows.length && t.rows.every((r,j)=>{
            const other=b.rows[j];
            return sameTarget(r.target,other.target) && r.anchor===other.anchor && r.memory===other.memory && r.reading===other.reading &&
              (r.expanded||r.text)===(other.expanded||other.text);
          });
        });
        if(!same) {
          for(const row of turns.flatMap(t=>t.rows)) {delete row.short;delete row.saved;}
          shorter=text;
          saved=0;
        }
      }
      const total=countBeats(all);
      return {turns,tokens:all,shorter,saved,beats:total,duo:mode===true,contextCost:background.cost,experienceIssue:background.issue};
    }
    return {read};
  }
  function view({stock,check,syntax,readers,complete,compact,render,replace,roleRow,node,forParser}) {
    const parser=prepare(stock,{check,syntax,readers,complete,compact,decode:t=>forParser(t,false),
      experiences:()=>$('past').value,
      fixedSites:()=>$('fixedSites').checked,fixedFocus:()=>$('fixedFocus').checked,
      sharedPlace:()=>$('samePlace').checked,sameReferent:()=>$('sameReferent').checked});
    const $=id=>document.getElementById(id), mode=$('talkMode'), field=$('phrase');
    const examples={two:'мали, эмкуа а ки лу?\nи ки лу куа тив.\nа ми нэпу эм?\nла, малу.',
      story:'о ки ло. о нум нэпу. о пи мулом пува.\nу ки ло. ли роки лу.'};
    const kindNames={draft:'Начат ответ',quotation:'Цитата',greeting:'Приветствие',reply:'Ответ на вопрос',statement:'Утверждение',
      question:'Вопрос',open:'Открытый вопрос',answer:'Ответ собеседника',accept:'Согласие с просьбой',
      decline:'Отказ от просьбы',group:'Только часть мысли',directive:'Побуждение',request:'Побуждение',
      sequence:'Связанные события',courtesy:'Вежливая реплика',contrast:'Противопоставление',
      interjection:'Бранное междометие',wish:'Пожелание',pair:'Два действия',outside:'За границей разбора'};
    const heading=$('conversation'), intro=heading.nextElementSibling;
    const hint=intro.textContent;
    const speech=$('speech'), speechLabel=speech.closest('label');
    const originalParent=speechLabel.parentNode, originalNext=speechLabel.nextSibling;
    const link=new URLSearchParams(location.search);
    const groupSample='Mia → Lia: нулун, эмас а пи?\nLia → Mia: и пи ви вэви.\nRin → Lia: эмас а ми?\nLia → Rin: и ми помэр.';
    const topicsSample='Mia → Lia: эмбо а пи ло ви вэви?\nRin → Lia: эмас а ми?\nLia → Rin: мэлут.\nLia → Mia: лэм вэви, тив.';
    const quotation='и мит ло тэ «Mia → Lia: эмкуа ки лу?\nLia → Mia: тив.» эт.\nо тули тэ «у мит тэ «и нум нэпу.» эт.» эт.';
    function controls() {
      const duo=mode.value==='two', active=mode.value!=='plain', group=mode.value==='group';
      field.rows=active?6:3;
      heading.textContent=active?'Проверка речи':'Проверка фразы';
      $('inputLabel').textContent=active?'Ваш текст':'Ваша фраза';
      intro.textContent=group?'Подпиши каждую реплику. Имена и стрелку произносить не нужно. Нажми на роль, чтобы выделить исходные слова.':
        duo?'Пишите кириллицей или латиницей. Начинайте каждую реплику с новой строки. Нажмите на роль под текстом, чтобы выделить слово.':
        active?'Ведите рассказ от одного лица. Пишите кириллицей или латиницей, по одному отрывку в строке.':hint;
      $('readingKind').previousElementSibling.textContent=active?'Разбор':'По фразе';
      $('readingKind').textContent=group?'Разговор в группе':duo?'Разговор':active?'Рассказ':'Разбор простых фраз';
      $('experiencePanel').hidden=$('sceneFacts').hidden=$('samePlaceOption').hidden=!duo && !group;
      $('sameHeroOption').hidden=mode.value!=='story';
      $('talkHelp').textContent=group?'До стрелки укажи говорящего, после неё — собеседника. Без стрелки реплику услышат все. Можно набрать ->. Пустая строка начинает новую сцену.':
        duo?'Каждая строка — ответ другого собеседника на «ты». Пустая строка начинает новую сцену.':
        active?'Один рассказчик. Новая строка начинает отдельный отрывок.':
        'В режиме «Вдвоём» можно разобрать диалог по строкам.';
      $('talkSample').hidden=!active;
      $('returnSample').hidden=$('returnHelp').hidden=!duo && !group;
      $('talkSample').textContent=group?'Пример для группы':duo?'Пример разговора':'Пример рассказа';
      $('quoteOptions').hidden=!active;
      if(active) $('quoteOptions').prepend(speechLabel);
      else originalParent.insertBefore(speechLabel,originalNext);
    }
    $('talkControls').hidden=false;
    $('fixedSites').onchange=$('fixedFocus').onchange=$('sameReferent').onchange=$('samePlace').onchange=()=>render();
    let chosenSpeech=false;
    speech.addEventListener('change',()=>{chosenSpeech=true;});
    mode.onchange=()=>{
      if(!chosenSpeech) speech.checked=mode.value!=='plain';
      $('fixedSites').checked=$('fixedFocus').checked=$('samePlace').checked=false;
      $('sceneFacts').open=$('experiencePanel').open=false;
      $('past').value='';
      $('sameReferent').checked=false;
      controls();render();
    };
    $('talkSample').onclick=()=>replace(mode.value==='group'?groupSample:examples[mode.value]);
    $('quoteSample').onclick=()=>{
      speech.checked=true;
      replace(mode.value==='group'?quotation.split('\nо тули').join('\nMia: о тули').replace(/^и /u,'Rin: и '):quotation);
    };
    $('returnSample').onclick=()=>replace(mode.value==='group'?topicsSample.replace('лэм вэви,','#1'):
      'эмбо а пи ло ви вэви?\nми мэлут эм?\nла.\nлэм вэви, и пи ло ви вэви ин тив.');
    const recall=location.hash==='#recall';
    const recallSample='Mia → Lia: эмас ила нум ло ин тив?\nLia → Mia: ила нум ло нэпу ин тив.\nMia → Lia: ила ролу нум лу нэпу ин тив эм?\nLia → Mia: ла.';
    const memory=location.hash==='#memory';
    const past=$('past');
    past.oninput=()=>render();
    $('memoryClear').onclick=()=>{past.value='';render();past.focus();};
    for(const id of ['talkSample','returnSample','quoteSample'])
      $(id).addEventListener('click',()=>{past.value='';},{capture:true});
    function memoryExample() {
      const group=mode.value==='group';
      const a=group?'Mia → Lia: ':'', b=group?'Lia → Mia: ':'';
      const sample=a+'ила нум ло нэпу ин тив.\n'+a+'ила нум ло нэпу ин мэпон.';
      past.value=window.laiuLocal?.(sample) || sample;
      $('experiencePanel').open=true;
      replace((group?b:'')+'ила ролу нум лу нэпу ин тив эм?\n'+a+'ла.');
    }
    $('memoryExample').onclick=memoryExample;
    const setting=location.hash==='#setting';
    const settingSample='Mia → Lia: и ри ин мэпон.\nMia → Lia: то ри мулом пува.\nLia → Mia: эмбо а нум нэпу? эмас а ми?\nMia → Lia: то. тоу.';
    const threads=location.hash==='#threads';
    const implicit=location.hash==='#implicit';
    const topics=threads || implicit || location.hash==='#topics';
    const speakers=recall || memory || setting || topics || link.get('conversation')==='group' || location.hash==='#speakers';
    if(speakers || link.get('conversation')==='1' || location.hash==='#conversation') {
      mode.value=speakers?'group':'two';
      speech.checked=true;
      const untouched=field.value===field.defaultValue || field.value===window.laiuLocal?.(field.defaultValue);
      if(untouched && setting) $('sceneFacts').open=$('fixedSites').checked=$('fixedFocus').checked=true;
      if(untouched && memory) memoryExample();
      else if(untouched && !location.hash.startsWith('#example=')) replace(
        recall?recallSample:setting?settingSample:
        threads?topicsSample.replace('эмбо а пи ло ви вэви?','эмбо а ри? эмлу а ки?').replace('лэм вэви, тив.','тумлу. ин там.'):
        implicit?topicsSample.replace('лэм вэви, тив.','ин тив.'):topics?topicsSample:speakers?groupSample:examples.two);
    }
    controls();
    function renderTurns(box,scene,one,depth=0) {
      const blocks=new Map();
      const lastStart=scene.turns.findLastIndex(t=>t.number===1);
      for(const [i,turn] of scene.turns.entries()) {
        const {speaker,listener,number,source}=turn;
        if(number===1) blocks.clear();
        if(i && number===1 && (one || speaker)) box.append(node('p','Новая сцена','scene'));
        const block=node('div','','turn');
        block.tabIndex=-1;
        block.dataset.reading=turn.rows.some(r=>r.reading==='outside')?'outside':
          turn.rows.some(r=>r.reading==='context')?'context':'ok';
        const badge=node('b',one?(number%2?'A':'B'):String(number),'speaker');
        block.append(badge);
        const reference=turn.reference;
        const byPart=turn.rows.some(r=>r.target && (turn.rows.length>1 ||
          blocks.get(r.target[0])?.querySelectorAll(':scope > .line').length>1));
        if(speaker || one) {
          const names=node('div','','names');
          if(speaker) {
            const author=node('b',speaker);
            author.translate=false;
            const recipient=node('span',listener || 'Всем');
            if(listener) recipient.translate=false;
            names.append(author,node('span','→'),recipient);
          } else names.append(node('b','#'+number));
          const target=blocks.get(source);
          if(target && !byPart && (reference || turn.implicit || turn.rows.some(r=>['reply','accept','decline'].includes(r.kind)))) {
            const jump=node('button','','turn-link');
            jump.append(node('span','К реплике'),document.createTextNode(' '+source));
            jump.onclick=()=>{target.focus({preventScroll:true});target.scrollIntoView({block:'center'});};
            names.append(jump);
          }
          // Buttons can only insert a reply in the current scene. In duo
          // mode the next line must belong to the other speaker.
          if(!depth && i>=lastStart && block.dataset.reading==='ok' &&
              (listener || one && (scene.turns.length-i)%2===1) && !/\n\s*\n\s*$/u.test(field.value)) {
            const lead=(listener?listener+' → '+speaker+': ':'')+'#'+number+' ';
            const value=field.value.replace(/\n?[^\S\n]*$/u,'')+'\n'+lead;
            if(value.length<=4096) {
              const reply=node('button','Ответить','reply-to');
              reply.onclick=()=>{replace(value,true);field.focus();};
              names.append(reply);
            }
          }
          block.append(names);
        }
        if(reference) {
          const cue=node('div','','anchor');
          const written=typeof reference.cue==='number';
          if(!written) {
            const spans=[['Тема ответа',reference.at,reference.marker.length-1]];
            if(reference.at) spans.unshift(['Обращение',0,reference.at-1]);
            cue.append(roleRow(reference.marker,spans));
          } else {
            cue.append(node('b','#'+reference.cue));
            if(!depth && reference.spoken) {
              const choice=node('button','Сказать вслух','speak-topic');
              const value=field.value;
              const lead=/[a-z]/iu.test(value.slice(reference.end,turn.tokens.at(-1).end)) ?
                window.laiuRoman(reference.spoken):reference.spoken;
              const edited=value.slice(0,reference.start)+lead+value.slice(reference.end);
              if(edited.length<=4096) {
                choice.append(document.createTextNode(' · '+lead.trim().slice(0,-1)+' (+'+beats(reference.spoken)+')'));
                choice.onclick=()=>replace(edited,true);
                cue.append(choice);
              }
            }
          }
          if(source) cue.append(node('small',written?'Номер виден в переписке. Вслух назови тему или повтори вопрос.':
            'Тема и пауза остаются в ответе.'));
          block.append(cue);
        }
        blocks.set(number,block);
        for(const row of turn.rows) {
          const line=node('div','','line');
          const called=row.kind==='greeting' && row.parts.some(([role])=>role==='Обращение');
          line.append(node('small',called?'Обращение':kindNames[row.kind] || 'Реплика'));
          if(byPart && row.target) {
            const [n,j]=row.target;
            const sourceLine=blocks.get(n)?.querySelectorAll(':scope > .line')[j-1];
            if(sourceLine) {
              const jump=node('button','','part-link');
              jump.append(node('span','К вопросу'),document.createTextNode(' '+n+'.'+j));
              jump.onclick=()=>{
                sourceLine.tabIndex=-1;
                sourceLine.focus({preventScroll:true});
                sourceLine.scrollIntoView({block:'center'});
              };
              line.append(jump);
            }
          }
          if(row.memory) {
            const n=Number(row.memory.slice(1)), fromPast=row.memory.startsWith('m');
            const sourceBlock=fromPast?past:blocks.get(n);
            const jump=node('button','','cue-link memory-link');
            jump.append(node('span',fromPast?'Ранее вдвоём':row.memory.startsWith('a')?'Событие из ответа':'Подтверждение в реплике'),
              document.createTextNode(' '+n));
            jump.onclick=()=>{
              if(fromPast) {
                $('experiencePanel').open=true;
                const lines=past.value.split('\n');
                const start=lines.slice(0,n-1).reduce((a,s)=>a+s.length+1,0);
                past.setSelectionRange(start,start+lines[n-1].length);
              }
              sourceBlock.focus({preventScroll:true});
              sourceBlock.scrollIntoView({block:'center'});
            };
            line.append(jump);
          }
          if(row.anchor && blocks.has(row.anchor)) {
            const sourceBlock=blocks.get(row.anchor);
            const jump=node('button','','cue-link');
            jump.append(node('span',row.cueKind==='place'?'Место из реплики':'Предмет из реплики'),
              document.createTextNode(' '+row.anchor));
            jump.onclick=()=>{
              sourceBlock.focus({preventScroll:true});
              sourceBlock.scrollIntoView({block:'center'});
            };
            line.append(jump);
          }
          if(row.parts.length) {
            const spans=roleRow(row.tokens,row.parts);
            // The full quotation is rendered below. Its role button still
            // selects the exact span in the original text, including newlines.
            for(const [j,[,start]] of row.parts.entries())
              if(row.tokens[start]?.quote) spans.children[j].lastChild.textContent='«…»';
            line.append(spans);
          } else {
            const literal=node('p',row.tokens.length ?
              field.value.slice(row.tokens[0].start,row.tokens.at(-1).end):row.text);
            literal.translate=false;
            line.append(literal);
          }
          if(row.expanded) {
            line.append(node('small','Развёртка'));
            const expanded=node('b',row.expanded,'restored');
            if(row.editAt) {
              expanded.translate=false;
              const tail=row.expanded.slice(row.lead.length);
              expanded.textContent=row.lead+(window.laiuLocal?.(tail)??tail);
            } else if(/[«„“"]/u.test(row.expanded)) {
              // Preserve names and the user's spelling inside direct speech.
              expanded.translate=false;
              const a=row.expanded.search(/[«„“"]/u),b=row.expanded.search(/[»“”"][^»“”"]*$/u)+1;
              const local=s=>window.laiuLocal?.(s)??s;
              expanded.textContent=local(row.expanded.slice(0,a))+row.expanded.slice(a,b)+local(row.expanded.slice(b));
            }
            expanded.dataset.expanded='';
            line.append(expanded);
          }
          for(const q of row.quotes || []) if(q.scene) {
            const panel=node('div','','quoted');
            panel.append(node('small',depth?'Цитата внутри цитаты':'Цитата'));
            renderTurns(panel,q.scene,q.scene.duo,depth+1);
            line.append(panel);
          }
          for(const message of row.notes) line.append(node('p',message));
          if(row.short) {
            const offer=node('div','','offer');
            const anchor=reference?.marker;
            const variant=node('b',row.short);
            if(row.editAt) {
              variant.textContent=row.lead+(window.laiuLocal?.(row.short)??row.short);
              variant.translate=false;
            } else if(row===turn.rows[0] && anchor?.length) {
              const lead=field.value.slice(anchor[0].start,anchor.at(-1).end);
              variant.textContent=lead+' '+(window.laiuLocal?.(row.short)??row.short);
              variant.translate=false;
            }
            variant.dataset.saved=String(row.saved);
            offer.append(node('small','Как сказать короче'),variant,node('small','−'+row.saved));
            line.append(offer);
          }
          block.append(line);
        }
        box.append(block);
      }
    }
    function show(scene) {
      const title=$('syntaxTitle'), box=$('syntax');
      if(scene.error) {
        title.dataset.state='outside';
        title.textContent=scene.error;
        return;
      }
      if(!scene.turns.length) return;
      const one=mode.value==='two';
      const ok=scene.turns.every(t=>t.rows.every(r=>r.reading==='ok'));
      title.dataset.state=ok?'ok':'outside';
      title.textContent=ok?'Фразы разобраны':'Есть места для уточнения';
      const totals=node('div','','scene-total');
      totals.append(node('small','Гласные доли во всём тексте'),node('b',scene.saved ?
        scene.beats+' → '+(scene.beats-scene.saved) : String(scene.beats)));
      if(mode.value==='group') totals.append(node('small','Голоса в цитате учитываются. Подписи и переспросы не входят в подсчёт.'));
      else if(one) totals.append(node('small','Включая оба голоса. Переспросы в расчёт не входят.'));
      if(scene.experienceIssue) totals.append(node('small',scene.experienceIssue,'past-warning'));
      else if(scene.contextCost) {
        const cost=node('small','','past-cost');
        cost.append(node('span','Сначала передать предысторию, гласных долей'),document.createTextNode(' +'+scene.contextCost));
        totals.append(cost);
      }
      box.append(totals);
      if(scene.saved && ok) {
        const use=node('button','Сохранить в поле короткую запись','use-short');
        use.onclick=()=>{
          // Preserve the user's alphabet, case, spacing between turns and
          // untouched clauses, including passages written in another script.
          let text=field.value;
          for(const row of scene.turns.flatMap(t=>t.rows).reverse()) if(row.short) {
            const start=row.tokens[row.editAt||0].start, end=row.tokens.at(-1).end;
            const source=text.slice(start,end);
            let short=/[a-z]/iu.test(source) ? window.laiuRoman(row.short) : row.short;
            if(/^\p{Lu}/u.test(source)) short=short[0].toUpperCase()+short.slice(1);
            text=text.slice(0,start)+short+text.slice(end);
          }
          replace(text,true);
        };
        box.append(use);
      }
      renderTurns(box,scene,one);
    }
    return {read:(text,speech)=>mode.value==='plain'?undefined:parser.read(text,mode.value==='group'?'group':mode.value==='two',speech),show};
  }
  return {prepare,labels,view};
})();
