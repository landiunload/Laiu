// Optional conversational readings for one question and the next speaker's turn.
// Keep the spoken answer boundary. Bare «ли» inside a clause is never a cue.
window.inputReply = (() => {
  'use strict';
  const labels = {
    "Каждое имя получает свой признак. После «ла» повторяются предмет и признак из вопроса.":"Each noun has its own description. After “la”, repeat the subject and quality from the question.",
    "Ответ уточняет, как происходит действие. Участники и время те же, что в вопросе.": "The reply says how. The action, participants and any tense marker come from the question.",
    "«Ла» подтверждает разрешение. К отвечающему может подойти или вернуться тот, кто спросил.": "“La” confirms permission. The person who asked may approach or return to the person replying.",
    "«Ла» принимает просьбу. Отвечающий идёт или возвращается к тому, кто позвал.": "“La” accepts the request. The person replying is walking or coming back to the one who called.",
    "После «ла» повторяется то, что видно. Признак или место относятся к нему.": "After “la”, repeat what is in sight. The description or location refers to it.",
    "«Ла» отвечает на вопрос. «Ила мо» приглашает сделать это вдвоём.": "“La” answers the question. “Ila mo” invites the other person to join in.",
    "Вопрос уточняет тему сказки. Рассказчиком станет тот, кого об этом попросили.": "The question asks about the story’s topic. The person asked to tell it is the proposed storyteller.",
    "Отвечающий повторяет слово о своём чувстве к собеседнику. Взаимность не утверждается.": "The reply repeats the verb about the speaker’s own feeling towards the listener. It does not imply mutual feelings.",
    "«На» возвращает доброе пожелание первому говорящему. Сохраняется и то, каких снов пожелали.": "“Na” returns the good wish to the first speaker, keeping the description of the dreams.",
    "Оба участника действуют друг по отношению к другу. Действие названо в вопросе.":"The same action goes both ways between the two speakers. The question names the action.",
    "Отвечающий отрицает, что дал этот предмет. По его словам, собеседник сам взял его.":"The respondent denies giving the item and says the person asking took it from them.",
    "Собеседник говорит о своём восприятии. Время вопроса относится только к первому действию ответа.": "The respondent describes their own perception. The tense of the question applies only to the first action in the reply.",
    "После «эна» действует тот же человек. «Ли» отрицает только вторую часть.": "The same person acts after “ena”. “Li” negates only the second clause.",
    "Надежда взаимна. В каждой реплике «а» называет того, к кому обращаются.": "The hope is mutual. In each turn, “a” refers to the person being addressed.",
    "Говорящий отвечает за себя. «Ли» без паузы отрицает следующий глагол. Сам вопрос остаётся открытым.": "The speaker answers for themselves. Without a pause, “li” negates the following verb. The question remains open.",
    "Говорящий называет своё чувство. Исход события остаётся открытым.": "The speaker names their feeling. The outcome remains open.",
    "Говорящий обращается к собеседнику. Его слова не подтверждают и не отрицают услышанное.": "The speaker addresses the other person. Their words neither confirm nor deny what they heard.",
    "Говорящий сообщает, что он здесь. Оба собеседника имеют в виду одно место.": "The speaker says they are here. Both speakers mean the same place.",
    "Уточняют свойство того, что собеседник попросил передать.": "The speaker asks about a property of the item requested.",
    "«Ли» опровергает вопрос. Меняется только признак предмета.": "«Ли» rejects the question. Only the property of the object changes.",
    "«Ли» опровергает вопрос. В ответе указан другой владелец.": "«Ли» rejects the question. The reply identifies a different owner.",
    "Название предмета известно из вопроса. Владелец остался тем же при смене говорящего.": "The question supplies the object. Its owner stays the same when the speakers switch.",
    "Отвечающий называет место того же предмета. Оба собеседника различают «здесь» и «там» одинаково.": "The reply locates the same object. Both speakers share a reference for “here” and “there”.",
    "Собеседника просят взять тот предмет, о котором он спросил.": "The other speaker is asked to take the item they asked about.",
    "Говорящий согласен выполнить просьбу. Будущее и повтор действия произнесены явно.": "The speaker agrees to carry out the request. Both future tense and repetition are explicit.",
    "На надежду собеседника отвечает тот, чьего действия ждут. Время названо в ответе.": "The person expected to act responds to the other speaker’s hope. The reply states when.",
    "«Ми» выражает желание говорящего. Обещания в ответе нет.": "«Ми» expresses the speaker’s wish. The reply makes no promise.",
    "Первая часть задаёт время. После паузы названо то, о чём спросили.": "The first clause sets the time. After the pause comes the requested object.",
    "Собеседник повторяет признак и название того же предмета.": "The other speaker repeats both the quality and the name of the same object.",
    "Предмет назван в вопросе. Владелец указан в ответе.": "The question names the object. The reply identifies its owner.",
    "Ответ раскрывает содержание чувства или воспоминания. Внутреннее отрицание остаётся на месте.": "The reply gives the content of a feeling or memory. Any inner negation stays in place.",
    "Ответ указывает место из вложенного вопроса. Он не утверждает, кто что знает.": "The reply gives the location requested by the embedded question. It makes no claim about who knows what.",
    "В ответе названо другое желание того же человека.": "The reply names another wish of the same person.",
    "«Ла» подтверждает желание. Предлог уточняет место или направление движения.": "“La” confirms the wish. The preposition specifies the location or direction of movement.",
    "«Ли» опровергает прежнее место. Новое место названо со своим предлогом.": "“Li” rejects the original location. The reply names the new location with its own preposition.",
    "Подтверждение повторено с теми же ролями.": "The confirmation is repeated with the same roles.",
    "После ответа собеседник спрашивает о месте названного предмета.": "After answering, the speaker asks where the named object is.",
    "«Ли» опровергает весь вопрос. После паузы звучит поправка без отрицания.": "“Li” rejects the whole question. A positive correction follows the pause.",
    "«Ла» подтверждает весь вопрос. После паузы названо ещё одно действие.": "“La” confirms the whole question. A second action follows the pause.",
    "Название предмета меняется. Действие, его время и участник прежние.": "The object changes. The action, its time and the participant stay the same.",
    "«Бу» относится к названному предмету.": "“Bu” restricts the named object.",
    "Меняется только участник действия.": "Only the person performing the action changes.",
    "Действие названо в ответе. Участник и время известны из вопроса.": "The reply names the action. The question supplies the participant and the tense.",
    "Собеседник уточняет, что это за предмет или какой он.": "The other speaker clarifies what the thing is or what it is like.",
    "Поправка касается скорости движения.": "The correction concerns the pace of movement.",
    "Собеседник поправляет время. Отсчёт дней общий для обеих реплик.": "The other speaker corrects the time. Both turns count days from the same reference date.",
    "Встречный вопрос обращён к первому говорящему. Ответ на первый вопрос в него не входит.": "The question is put back to the first speaker. The first answer is separate.",
    "Говорящий добавляет себя. Действие и его обстоятельства сохраняются.": "The speaker adds themselves. The action and its circumstances stay the same.",
    "Ласковое обращение остаётся в своей реплике.": "The term of endearment stays in its own turn."
  };
  const set = text => new Set(text.split(' '));
  const person = set('и а о у э ила омэ умэ эмэ');
  const motion = set('ки ру роки');
  const simple = set('ву нум но');
  const perception = set('пи би бис');
  const senses = set('пи би бис ко');
  const times = set('ло лэ лу');
  const pace = set('сиу носу');
  const day = set('тумло тумлэ тумлу');
  const hour = set('нуу аруу');
  const moment = set('лоло лэлэ лулу');
  const when = w => day.has(w) || hour.has(w) || moment.has(w);
  const agrees = (w,time) => !time || hour.has(w) || w.endsWith(time);
  const swap = w => w==='и' ? 'а' : w==='а' ? 'и' : w;
  const beats = s => (s.match(/[аиоуэ]/giu)||[]).length;
  const profile = s => s.replace(/(.)\1+/gu,'$1');
  const note = {
    paired:'Каждое имя получает свой признак. После «ла» повторяются предмет и признак из вопроса.',
    manner:'Ответ уточняет, как происходит действие. Участники и время те же, что в вопросе.',
    grant:'«Ла» подтверждает разрешение. К отвечающему может подойти или вернуться тот, кто спросил.',
    approach:'«Ла» принимает просьбу. Отвечающий идёт или возвращается к тому, кто позвал.',
    seen:"После «ла» повторяется то, что видно. Признак или место относятся к нему.",
    invite:"«Ла» отвечает на вопрос. «Ила мо» приглашает сделать это вдвоём.",
    topicAsk:"Вопрос уточняет тему сказки. Рассказчиком станет тот, кого об этом попросили.",
    feeling:"Отвечающий повторяет слово о своём чувстве к собеседнику. Взаимность не утверждается.",
    wishes:"«На» возвращает доброе пожелание первому говорящему. Сохраняется и то, каких снов пожелали.",
    mutual:"Оба участника действуют друг по отношению к другу. Действие названо в вопросе.",
    takeBack:"Отвечающий отрицает, что дал этот предмет. По его словам, собеседник сам взял его.",
    perceive:'Собеседник говорит о своём восприятии. Время вопроса относится только к первому действию ответа.',
    reciprocate:'Надежда взаимна. В каждой реплике «а» называет того, к кому обращаются.',
    unsure:'Говорящий отвечает за себя. «Ли» без паузы отрицает следующий глагол. Сам вопрос остаётся открытым.',
    outlook:'Говорящий называет своё чувство. Исход события остаётся открытым.',
    respond:'Говорящий обращается к собеседнику. Его слова не подтверждают и не отрицают услышанное.',
    present:'Говорящий сообщает, что он здесь. Оба собеседника имеют в виду одно место.',
    offered:'Уточняют свойство того, что собеседник попросил передать.',
    property:'«Ли» опровергает вопрос. Меняется только признак предмета.',
    holder:'«Ли» опровергает вопрос. В ответе указан другой владелец.',
    owned:'Название предмета известно из вопроса. Владелец остался тем же при смене говорящего.',
    locate:'Отвечающий называет место того же предмета. Оба собеседника различают «здесь» и «там» одинаково.',
    take:'Собеседника просят взять тот предмет, о котором он спросил.',
    request:'Говорящий согласен выполнить просьбу. Будущее и повтор действия произнесены явно.',
    soon:'На надежду собеседника отвечает тот, чьего действия ждут. Время названо в ответе.',
    desire:'«Ми» выражает желание говорящего. Обещания в ответе нет.',
    setting:'Первая часть задаёт время. После паузы названо то, о чём спросили.',
    identify:'Собеседник повторяет признак и название того же предмета.',
    owner:'Предмет назван в вопросе. Владелец указан в ответе.',
    content:'Ответ раскрывает содержание чувства или воспоминания. Внутреннее отрицание остаётся на месте.',
    embedded:'Ответ указывает место из вложенного вопроса. Он не утверждает, кто что знает.',
    wish:'В ответе названо другое желание того же человека.',
    path:'«Ла» подтверждает желание. Предлог уточняет место или направление движения.',
    place:'«Ли» опровергает прежнее место. Новое место названо со своим предлогом.',
    confirm:'Подтверждение повторено с теми же ролями.',
    follow:'После ответа собеседник спрашивает о месте названного предмета.',
    object:'Название предмета меняется. Действие, его время и участник прежние.',
    actor:'Меняется только участник действия.',
    action:'Действие названо в ответе. Участник и время известны из вопроса.',
    copula:'Собеседник уточняет, что это за предмет или какой он.',
    pace:'Поправка касается скорости движения.',
    time:'Собеседник поправляет время. Отсчёт дней общий для обеих реплик.',
    ask:'Встречный вопрос обращён к первому говорящему. Ответ на первый вопрос в него не входит.',
    also:'Говорящий добавляет себя. Действие и его обстоятельства сохраняются.'
  };

  function prepare(stock,{sharedPlace=()=>false}={}) {
    const pool = new Set(Object.keys(stock).map(profile));
    const seams = window.shortSeams?.prepare(stock);
    const noun = w => stock[w]?.group==='Существительные' || stock[w]?.op==='-ам';
    const quality = w => stock[w]?.group==='Прилагательные';
    const owner = w => stock[w]?.op==='сул-' && ['и','а','ила'].includes(stock[w].base);
    const sameOwner = w => owner(w) ? 'сул'+swap(stock[w].base) : '';
    const nickname = token => !!window.inputCheck.nickname(stock,token?.word);
    const validToken = t => ['.',',','?','!'].includes(t.raw) ||
      t.source==='Атлас' && Object.hasOwn(stock,t.word) ||
      t.source==='Грамматика' && t.raw?.toLowerCase()===t.word && nickname(t);
    const pair = (a,b) => a.at(-1)!==b[0] && !pool.has(profile(a+b));
    function audible(words) {
      return (!seams || seams.safe(words)) && words.every((w,i)=>!i || pair(words[i-1],w)) &&
        (words.length===1 || !pool.has(profile(words.join(''))));
    }

    // Only the punctuation immediately following a standalone answer can
    // introduce a correction. The prefix is retained even across a full stop.
    function line(tokens,reply) {
      if (!Array.isArray(tokens) || !tokens.length || tokens.some(t=>!t || t.error || !validToken(t))) return;
      const body=tokens.slice();
      const last=body.at(-1).raw;
      const end=['.','?','!'].includes(last) ? body.pop().raw : body.at(-1).word==='эм' ? '?' : '.';
      let before='',after='',cue='',stop='';
      function address() {
        if (nickname(body[0]) && body[1]?.raw===',') {
          before+=body[0].raw+', ';
          body.splice(0,2);
          return true;
        }
        return false;
      }
      let named=address();
      if (reply && ['ла','ли'].includes(body[0]?.word) && [',','.'].includes(body[1]?.raw)) {
        cue=body[0].word;
        stop=body[1].raw;
        before+=body[0].raw+stop+' ';
        body.splice(0,2);
        if (!named) named=address();
      }
      if (!named && nickname(body.at(-1)) && body.at(-2)?.raw===',') {
        after=', '+body.at(-1).raw;
        body.splice(-2);
        named=true;
      }
      // A nickname outside the dictionary is licensed only at a paused
      // address. Never carry it into the proposition or the time clause.
      if (body.some(t=>t.source==='Грамматика')) return;
      // The time clause has an overt actor and its own pause. Only the
      // answer following that boundary may be shortened.
      let setting;
      if (reply && !cue && body[0]?.word==='луа' && body[6]?.raw===',') {
        const head=body.splice(0,7).slice(0,6);
        setting=head.map(t=>t.word);
        const [,who,v,time,r,p]=setting;
        if (!person.has(who) || v!=='ри' || !times.has(time) || r!=='ин' ||
            !['тив','там','ти'].includes(p) || !audible(setting)) return;
        before+=head.map(t=>t.raw).join(' ')+', ';
      }
      if (!body.length || body.some(t=>!t.word)) return;
      const open=['эмас','эмси','эмбо','эмкуа','эмэн','эмлу','эмир','эмти'].includes(body[0].word);
      if ((end==='?')!==(open || body.at(-1).word==='эм')) return;
      const words=body.map(t=>t.word);
      return {cue,stop,named,setting,words,question:end==='?',say:w=>before+w.join(' ')+after+end};
    }

    // Each supported reading has at most one time expression, one actor
    // and one complement. Never skip an unparsed word or a second clause.
    function context(old) {
      const w=old.words.slice();
      if (old.question) w.pop();
      if (w.length===3 && w[1]==='ри' && old.question) {
        const [topic,,value]=w;
        const pointed=['то','во'].includes(topic);
        if (pointed && !sharedPlace()) return;
        if ((pointed || noun(topic)) && quality(value)) return {topic,value,accept:quality};
        if (pointed && noun(value)) return {topic,value,accept:noun};
        return;
      }
      const initial=when(w[0]);
      const at=initial ? w.shift() : when(w.at(-1)) ? w.pop() : '';
      // Calendar dates head a clause with an explicit participant. Unlike
      // a time-of-day adverb, a day cannot trail the verb in this grammar.
      if (day.has(at) && (!initial || !person.has(w[0]))) return;
      const who=person.has(w[0]) ? w.shift() : old.question ? 'а' : '';
      const verb=w.shift();
      const time=times.has(w[0]) ? w.shift() : '';
      if (!who || !verb) return;
      const core=[verb,...(time ? [time] : [])];
      const frame={who,actor:swap(who),verb,time,core,initial,at,tail:w};
      if (motion.has(verb)) {
        if (at) return !w.length && agrees(at,time) ? frame : null;
        if (!w.length || (w.length===1 && pace.has(w[0])) ||
            (w.length===2 && ['ин','куа','эн'].includes(w[0]) && ['там','тив','ти'].includes(w[1]))) return frame;
        return;
      }
      if (at) return;
      if (simple.has(verb)) return !w.length || (verb!=='но' && w.length===1 && noun(w[0])) ? frame : null;
      if (verb==='ми' && w.length===1 && (motion.has(w[0]) || simple.has(w[0]) || noun(w[0]))) return frame;
      if (senses.has(verb) && (w.length===1 || (w.length===2 && w[0]==='ас'))) {
        const target=w.at(-1);
        if (noun(target) || (['и','а'].includes(target) && who!==target)) return frame;
      }
    }

    // Keep a single noun phrase in focus. A speaker switch changes the
    // spelling of «my» and «your», even when the owner stays the same.
    function itemFrame(old) {
      const ws=old.words;
      if (old.question && ws.at(-1)!=='эм') return;
      const prompt=ws.slice(ws[0]==='а' ? 1 : 0,old.question ? -1 : undefined);
      if (!old.question && prompt[0]==='мо' && prompt[1]==='му' && prompt.length===5 &&
          ['ил','вус'].includes(prompt[2]) && prompt[3]==='куа' && prompt[4]==='и')
        return {offer:prompt[2]};
      if (old.question && ['то','во'].includes(ws[0]) && ws.length===5 &&
          ws[1]==='ри' && noun(ws[2]) && owner(ws[3]) && sharedPlace())
        return {item:ws[2],whose:sameOwner(ws[3]),there:ws[0]==='то'?'воу':'тоу'};
      if (!old.question && ws[0]!=='и') return;
      const body=old.question ? prompt : ws.slice(1);
      const verb=body[0];
      if (!senses.has(verb) && !['ми','ву','нум','ро'].includes(verb)) return;
      let i=times.has(body[1]) ? 2 : 1;
      const head=body.slice(0,i);
      const attribute=quality(body[i]) ? body[i++] : '';
      const item=body[i++];
      const whose=sameOwner(body[i]);
      if (!noun(item) || (!attribute && !whose) || i+Number(!!whose)!==body.length) return;
      return {head,attribute,item,whose,body};
    }

    function refer(f,old,reply,short) {
      const {cue,stop,question}=reply;
      const [x,y,z]=short;
      const result=(kind,full)=>({kind,full,detail:true});
      if (f.offer) {
        const prompt=x==='а' ? short.slice(1) : short;
        if (!cue && question && prompt.length===3 && prompt[0]==='ми' &&
            quality(prompt[1]) && prompt[2]==='эм')
          return result('offered',['а','ми',prompt[1],f.offer,'эм']);
        return;
      }
      if (f.there) {
        if (cue==='ли' && stop===',' && !question && short.length===3 &&
            x===f.whose && y==='ри' && z===f.there)
          return result('locate',[f.item,...short]);
        return;
      }
      if (!f.whose && x==='на' && short.length===2) {
        if (old.question && question && cue && stop==='.' && y==='эм')
          return result('ask',['а',...f.body,'эм']);
        if (!old.question && !question && !cue && y==='и')
          return result('also',['на','и',...f.body]);
      }
      if (!old.question || question) return;
      if (cue==='ла' && stop==='.' && f.whose && !f.attribute && short.length===3 &&
          x===f.whose && y==='ри' && quality(z))
        return result('owned',[f.item,...short]);
      if (cue!=='ли' || short.length!==1) return;
      if (f.attribute && quality(x) && x!==f.attribute)
        return result('property',['и',...f.head,x,f.item,...(f.whose?[f.whose]:[])]);
      if (f.whose && owner(x) && x!==f.whose)
        return result('holder',['и',...f.head,...(f.attribute?[f.attribute]:[]),f.item,x]);
    }

    // A reply may fill an open slot, or add a new clause after an audible
    // answer. These have different scopes. Do not treat either as a bare yes.
    function detail(old,reply,short) {
      const {cue,stop,question}=reply;
      const [x,y,z]=short;
      const q=old.words;
      const result=(kind,full)=>({kind,full,detail:true});
      if (reply.setting) {
        if (old.question && !question && q.length===4 && q[0]==='эмас' &&
            person.has(q[1]) && swap(q[1])===reply.setting[1] && ['пи','би','бис'].includes(q[2]) &&
            q[3]===reply.setting[3] && short.length===1 && noun(x))
          return result('setting',[swap(q[1]),q[2],q[3],x]);
        return;
      }
      if (!old.question && !question) {
        const request=q[0]==='а' ? q.slice(1) : q;
        if (cue==='ла' && stop==='.' && request.length===3 && request[0]==='мо' &&
            request[1]==='ролу' && (motion.has(request[2]) || request[2]==='мит') &&
            short.length===3 && x==='ролу' && y===request[2] && z==='лу')
          return result('request',['и',...short]);
        if (!cue && (q.length===6 || q.length===7 && q[6]==='эт') &&
            q[0]==='и' && q[1]==='мэу' && q[2]==='тэ' && q[3]==='а' &&
            motion.has(q[4]) && q[5]==='лу' && short.length===2 && x==='лулу' && y===q[4])
          return result('soon',[x,'и',y]);
      }
      if (!old.question) return;
      if (!cue && !question && q[0]==='эмси' && q.length===4 && ['то','во'].includes(q[1]) &&
          sharedPlace() && q[2]==='ри' && noun(q[3]) && short.length===1 && owner(x))
        return result('owner',[...q.slice(1),x]);
      if (!cue && !question && q[0]==='эмас' && q.length===3 && person.has(q[1]) &&
          ['нэм','ро'].includes(q[2]) && x==='тэ' && person.has(y)) {
        let i=z==='ли' ? 3 : 2;
        if (!motion.has(short[i]) && !simple.has(short[i])) return;
        i++;
        if (times.has(short[i])) i++;
        if (short[i]==='эт') i++;
        if (i===short.length) return result('content',[swap(q[1]),q[2],...short]);
        return;
      }
      if (q.at(-1)!=='эм') return;
      const [v,a,b,c,d,e,...rest]=q.slice(q[0]==='а' ? 1 : 0,-1);
      if (rest.length) return;
      if (!cue && !question && v==='та' && a==='тэ' && b==='эмбо' && ['о','у','э'].includes(c) &&
          d==='ри' && e==='эт' && x==='ин' && short.length===2 && ['тив','там','ти'].includes(y))
        return result('embedded',[c,'ри',x,y]);
      if (cue==='ла' && stop==='.' && question && v==='му' && times.has(a) &&
          ['ил','вус'].includes(b) && c==='куа' && d==='и' && !e &&
          x==='эмбо' && y===b && short.length===2)
        return result('follow',[x,y,'ри']);
      if (question) return;
      if (cue==='ла' && stop==='.' && v==='сум' && ['ил','вус'].includes(a) && !b &&
          short.length===2 && x==='мо' && y==='кэ')
        return result('take',['а','мо','кэ',a]);
      if (cue==='ла' && stop===',' && sharedPlace() && ['то','во'].includes(q[0]) &&
          a==='ри' && quality(b) && noun(c) && !d && short.length===2 && x===b && y===c)
        return result('identify',[v,a,x,y]);
      if (!cue && motion.has(v) && a==='лу' && !b && short.length===2 && x==='ми' && y===v)
        return result('desire',['и',x,y]);
      if (cue==='ла' && stop==='.' && v==='ри' && quality(a) && !b &&
          x==='ми' && motion.has(y) && ['ин','куа','эн'].includes(z) &&
          ['тив','там','ти'].includes(short[3]) && short.length===5 && owner(short[4]))
        return result('desire',['и',...short]);
      if (v==='ми' && !b && (motion.has(a) || simple.has(a))) {
        if (cue==='ла' && motion.has(a) && ['ин','куа','эн'].includes(x) &&
            short.length===2 && ['тив','там','ти'].includes(y))
          return result('path',['и','ми',a,x,y]);
        if ((!cue || cue==='ла' && stop==='.') && x==='ми' && y!==a &&
            (motion.has(y) || simple.has(y)) && (short.length===2 ||
              (motion.has(y) && ['ин','куа','эн'].includes(z) && ['тив','там','ти'].includes(short[3]) &&
                (short.length===4 || short.length===5 && owner(short[4])))))
          return result('wish',['и',...short]);
      }
      if (v==='ри' && q[0]==='а') {
        if (cue==='ли' && a==='ин' && noun(b) && (!c || owner(c)) && !d && short.length===2 &&
            ['лав','бо','ин'].includes(x) && noun(y) && y!==b)
          return result('place',['и','ри',x,y]);
        if (cue==='ла' && stop==='.' && sharedPlace() && times.has(a) && ['тоу','воу'].includes(b) &&
            !c && short.length===3 && x===v && y===a && z===b)
          return result('confirm',['и',...short]);
      }
      if (cue==='ла' && stop==='.' && q[0]==='и' && a==='тал' && motion.has(b) &&
          c==='куа' && d==='а' && !e && short.length===4 && x===a && y===b && z===c && short[3]==='и')
        return result('confirm',['а',...short]);
    }

    // A personal statement leaves an open fact unresolved. Its tense,
    // polarity and complement are entirely local to the second turn.
    function openFact(ws) {
      const gap=ws[0];
      if (gap==='эмбо' && ws.length===2 && noun(ws[1])) return true;
      if (gap==='эмбо' && noun(ws[1]) && ws[2]==='ри')
        return ws.length===3 || ws.length===4 && times.has(ws[3]);
      let i=gap!=='эмир' && person.has(ws[1]) ? 2 : 1;
      const mutual=gap==='эмлу' && ws[1]==='ила';
      const again=mutual && ws[i]==='ролу';
      if (again) i++;
      const v=ws[i++];
      if (times.has(ws[i])) i++;
      if (mutual && v==='пи') return i+1===ws.length && ws[i]==='наа';
      if (i!==ws.length || again) return false;
      if (gap==='эмбо' && v==='ри') return true;
      if (gap==='эмас') return senses.has(v) || ['ро','ми','ву','нум'].includes(v);
      return ['эмбо','эмкуа','эмэн','эмлу','эмир'].includes(gap) && motion.has(v);
    }

    function personal(old,reply,short) {
      if (reply.setting || reply.question) return;
      const {cue,stop}=reply, [x,y,z]=short;
      const q=old.words;
      if (!cue && !old.question && q[0]==='и' && x==='мэу' && y==='тэ' && z==='а' &&
          (motion.has(short[3]) || simple.has(short[3])) && short[4]==='лу' &&
          (short.length===5 || short.length===6 && short[5]==='эт') &&
          q.length===short.length+1 && short.every((w,i)=>w===q[i+1])) return 'reciprocate';
      if (!cue && old.question && q.at(-1)!=='эм' && x==='ли' && ['та','ро','тим'].includes(y) &&
          (short.length===2 || short.length===3 && times.has(z)) && openFact(q)) return 'unsure';
      if (!cue && !old.question && q[0]==='и' && short.length===2 && y==='а' &&
          ['тим','рэл'].includes(x)) {
        let i=q[1]==='ли' ? 2 : 1;
        if (!['ра','ро','мэу','нэм','тим'].includes(q[i++]) || q[i++]!=='тэ' || q[i++]!=='а') return;
        if (q[i]==='ли') i++;
        if (!motion.has(q[i]) && !simple.has(q[i])) return;
        i++;
        if (times.has(q[i])) i++;
        if (q[i]==='эт') i++;
        if (i===q.length) return 'respond';
      }
      if (!cue && old.question && q.at(-1)==='эм' && short.length===1 && ['мэу','нэм'].includes(x)) {
        let i=['и','а','ила'].includes(q[0]) ? 1 : 0;
        const modal=q[i]==='лип';
        if (modal) i++;
        if (modal && q[i++]!=='лу') return;
        const v=q[i++];
        if (!modal && q[i++]!=='лу') return;
        if (!motion.has(v) && !(v==='ко' && q[i]==='ка')) return;
        if (q[i]==='ка') i++;
        if (i===q.length-1) return 'outlook';
      }
      if (x!=='ри' || y!=='тоу' || short.length!==2 || !sharedPlace()) return;
      const body=q[0]==='а' ? q.slice(1) : q;
      // «Here» reports the respondent’s location now. It does not import
      // the request’s duration or the tense of a question about waiting.
      if (!cue && !old.question && q.join(' ')==='а мо ри лан и рэв пур') return 'present';
      if (cue==='ла' && stop===',' && old.question && ['тун и эм','тун лу и эм'].includes(body.join(' '))) return 'present';
      if (!cue && !old.question && body[0]==='мо' && body[1]==='ри' && body.at(-1)==='тоу' &&
          (body.length===3 || body.length===4 && body[2]==='ри')) return 'present';
      if (cue==='ла' && stop===',' && body.at(-1)==='эм' && body[0]==='бис' &&
          (body.length===2 || body.length===3 && ['бис','и'].includes(body[1]))) return 'present';
    }

    // Both objects must be spoken. Only the first predicate inherits tense
    // from the question. Across эна the only shared role is the subject.
    function contact(frame,old,reply,short) {
      if (reply.cue || reply.setting || reply.question || !old.question || old.words.at(-1)!=='эм' ||
          frame?.who!=='а' || !perception.has(frame.verb) || frame.tail.at(-1)!=='и' ||
          !perception.has(short[0]) || short[1]!=='а') return;
      if (short.length!==2) {
        const [,,link,neg,v,t]=short;
        if (link!=='эна' || neg!=='ли' || !['тим','рэл','нэм'].includes(v) || short.at(-1)!=='а' ||
            !(short.length===6 || short.length===7 && times.has(t))) return;
      }
      return ['и',short[0],...frame.core.slice(1),...short.slice(1)];
    }

    // The explicit subject in the second clause repeats the visible object.
    // The pause keeps the answer apart from the new fact about that object.
    function seen(old,reply,short) {
      if (!seams || !old.question || reply.question || reply.setting || reply.cue!=='ла') return;
      const q=old.words[0]==='а' ? old.words.slice(1) : old.words;
      const [topic,property,place]=short;
      if (q.length!==3 || q[0]!=='пи' || q[1]!==topic || q[2]!=='эм' ||
          !(stock[topic]?.group==='Существительные' || stock[topic]?.op==='-ур')) return;
      const describes=short.length===2 && quality(property);
      const locates=short.length===3 && property==='ин' && stock[place]?.group==='Существительные';
      if (!(describes || locates) || !audible(short) ||
          !short.every((w,i)=>!i || seams.nounLink(short[i-1],w))) return;
      return {kind:'seen',full:[topic,'ри',...short.slice(1)]};
    }

    // Repeat the quality after each of two nouns. Adjacent bare nouns
    // could instead be a head and its owner (an omitted «си»).
    function paired(old,reply,short) {
      if (!seams || !old.question || reply.question || reply.setting ||
          reply.cue!=='ла' || reply.stop!=='.' || short.length!==4) return;
      const [x,p,y,q]=short;
      if (x===y || p!==q || !noun(x) || !noun(y) || !quality(p) ||
          old.words.join(' ')!==[x,'ри',p,'эм'].join(' ') ||
          !short.every((w,i)=>!i || seams.nounLink(short[i-1],w))) return;
      return {kind:'paired',full:[x,'ри',p,'на',y,'ри',p]};
    }

    function proposal(old,reply,short) {
      if (reply.setting) return;
      const q=old.words;
      if (reply.question) {
        const request=q[0]==='а' ? q.slice(1) : q;
        // The topic can be filled only once. Keep both the topic marker
        // and the question particle, and check the two boundaries separately.
        if (old.question || reply.cue || request.join(' ')!=='мо мит мэра куа и' ||
            short.length!==3 || short[0]!=='лэм' || stock[short[1]]?.group!=='Существительные' ||
            short[2]!=='эм' || !seams?.nounLink(short[0],short[1]) || !seams.nounLink(short[1],short[2])) return;
        return {kind:'topicAsk',full:['и','мит','мэра','куа','а',...short]};
      }
      // “May I come to you?” The questioner still moves towards
      // the respondent. An invitation to go together is a different reply.
      if (old.question && reply.cue==='ла' && short.length===1 && short[0]==='тал' &&
          motion.has(q[2]) && q.join(' ')==='и тал '+q[2]+' куа а эм' && seams?.nounLink('ла','тал'))
        return {kind:'grant',full:['а','тал',q[2],'куа','и']};
      // “Come to me. — Yes. Coming.” The destination changes grammatical
      // person, not reference. Do not lose «ла», the pause or the motion verb.
      if (!old.question && reply.cue==='ла' && short.length===1 && motion.has(short[0])) {
        const request=q[0]==='а' ? q.slice(1) : q;
        const [v]=short;
        if (request.join(' ')==='мо '+v+' куа и' && seams?.nounLink('ла',v))
          return {kind:'approach',full:['и',v,'куа','а']};
      }
      if (!old.question || reply.cue!=='ла' || short.length!==2 ||
          short[0]!=='ила' || short[1]!=='мо' || q.at(-1)!=='эм') return;
      // The yes answers either “do you want to …?” or “may I …?”.
      // Only a bare action can be repeated after the invitation.
      const direct=q[0]==='а' ? q.slice(1) : q;
      const want=direct.length===3 && direct[0]==='ми';
      const permission=q[0]==='и' && q[1]==='тал' &&
        (q.length===4 || q.length===6 && q[3]==='лан' && q[4]==='а');
      const action=want ? direct[1] : permission ? q[2] : null;
      if (motion.has(action) || simple.has(action)) return {kind:'invite',full:[...short,action]};
    }

    function goodWish(q) {
      return q.length===4 && ['ал','сим'].includes(q[0]) && q[1]==='мэмиам' && q[2]==='куа' && q[3]==='а';
    }

    // The pair is explicit in the answer. «Ила наа» supplies both
    // directions; a correction keeps the taker, the verb and its time.
    // Test alternative word splits too, e.g. кэ лу vs кэ элу.
    function pairAnswer(old,reply,short) {
      if (reply.question || reply.setting || !seams) return;
      const q=old.words;
      if (!old.question) {
        if (!reply.cue && goodWish(q) && short.length===2 && short[0]==='на' &&
            short[1]===q[1] && seams.nounLink(...short)) return {kind:'wishes',full:q};
        return;
      }
      // A repeated verb answers just the original direction. An explicit
      // time, negative, command, focus or reciprocal marker stays audible.
      if (!reply.cue && short.length===1 && ['мил','мэло','тим','рэл','ро'].includes(short[0])) {
        const i=Number(q[0]==='а');
        if (q.length===i+3 && q[i]===short[0] && q[i+1]==='и' && q[i+2]==='эм')
          return {kind:'feeling',full:['и',short[0],'а']};
      }
      if (!reply.cue && short.length===2 && short[0]==='ила' && short[1]==='наа') {
        if (!seams.nounLink(short[0],short[1])) return;
        const open=q.length===3 && q[0]==='эмир' && q[2]==='эмир';
        const i=Number(['а','и'].includes(q[0]));
        const action=open ? q[1] : q[i];
        if (!perception.has(action) && !['мил','та'].includes(action) && !(open && action==='ко')) return;
        if (!open) {
          const j=i+1+Number(q[i+1]==='ас');
          if (q.length!==j+2 || q[j]!==swap(i?q[0]:'а') || q[j+1]!=='эм') return;
        }
        return {kind:'mutual',full:['ила',action,'наа']};
      }
      if (reply.cue!=='ли' || short[0]!=='а' || short[1]!=='кэ') return;
      const verb=Number(q[0]==='а');
      const timed=times.has(q[verb+1]);
      const item=verb+1+Number(timed);
      if (q[verb]!=='му' || q.length!==item+4 || !noun(q[item]) || q[item+1]!=='куа' ||
          q[item+2]!=='и' || q[item+3]!=='эм' || short.length!==2+Number(timed) ||
          timed && short[2]!==q[verb+1] ||
          !short.every((w,i)=>!i || seams.nounLink(short[i-1],w))) return;
      return {kind:'takeBack',full:[...short,q[item],'эн','и']};
    }

    // A frequency such as «нутану» (“rarely”) is a valid adverb in a
    // full clause, but does not tell us how the action is performed.
    function manner(old,reply,short) {
      if (!old.allowPersonal || !old.question || reply.cue || reply.setting || reply.question || short.length!==1) return;
      const [,who,v,...tail]=old.words;
      if (who!=='а' || !(motion.has(v) || v==='мит' || v==='вэл')) return;
      const [how]=short;
      if (!pace.has(how) && !['мулому','ратэс','лику'].includes(how) &&
          !(v==='мит' && ['тарону','тисэку'].includes(how))) return;
      const time=times.has(tail[0]) ? [tail.shift()] : [];
      if (v==='вэл' ? tail.length!==1 || tail[0]!=='и' : tail.length!==0) return;
      return {kind:'manner',detail:true,full:['и',v,...time,...tail.map(swap),how]};
    }

    function recover(frame,old,reply,short) {
      if (!audible(reply.cue ? [reply.cue,...short] : short)) return;
      if (old.words[0]==='эмти') return manner(old,reply,short);
      if (old.allowPersonal) {
        const pair=paired(old,reply,short) || seen(old,reply,short) || proposal(old,reply,short) || pairAnswer(old,reply,short);
        if (pair) return {...pair,personal:true,detail:true};
        const full=contact(frame,old,reply,short);
        if (full) return {kind:'perceive',personal:true,detail:true,full};
        const kind=personal(old,reply,short);
        if (kind) return {kind,personal:true,detail:true,full:['и',...short]};
      }
      if (old.item && !reply.setting) return refer(old.item,old,reply,short);
      const extra=detail(old,reply,short);
      if (extra || reply.setting || !frame) return extra;
      const {who,actor,verb,time,core,initial,at,tail,topic}=frame;
      const {cue,stop,question}=reply;
      const [x,y]=short, one=short.length===1;
      const result=(kind,full)=>({kind,full});
      if (topic) {
        if (cue==='ли' && !question && one && frame.accept(x) && x!==frame.value)
          return result('copula',[topic,'ри',x]);
        return;
      }
      const timed=(p,t)=>[...(initial && t ? [t] : []),p,...core,...tail,...(!initial && t ? [t] : [])];
      if (!old.question || question) {
        // No shifts inside a complement, no two-person affection and no
        // negation. Limit this extension to predicates outside inputEcho.
        if (senses.has(verb) || short.length!==2 || x!=='на') return;
        if (old.question && cue && stop==='.' && y==='эм' && who==='а')
          return result('ask',[...timed('а',at),'эм']);
        if (!old.question && !question && !cue && y==='и' && who==='и' && !initial &&
            (simple.has(verb) || (motion.has(verb) && (at || pace.has(tail[0])))))
          return result('also',['на',...timed('и',at)]);
        return;
      }
      if (!cue) return;
      if (cue==='ла') {
        // Confirmation plus an independently spoken action. Never turn
        // «ли, глагол» into a positive action if a lost pause could negate it.
        if (senses.has(verb) && senses.has(x) && x!==verb && short.length===2 &&
            ['и','а'].includes(tail.at(-1)) && y===swap(tail.at(-1)))
          return result('action',[actor,x,...core.slice(1),y]);
        return;
      }
      if (at) {
        if (x===at || !agrees(x,time)) return;
        if (one && [hour,moment,day].some(group=>group.has(at) && group.has(x)))
          return result('time',timed(actor,x));
        if (initial && day.has(at) && day.has(x) && hour.has(y) && short.length===2)
          return result('time',[...timed(actor,x),y]);
        return;
      }
      if (!tail.length && one && person.has(x) && x!==actor &&
          ![x,actor].includes('ила') && (motion.has(verb) || simple.has(verb)))
        return result('actor',[x,...core]);
      if (motion.has(verb) && one && pace.has(tail[0]) && pace.has(x) && x!==tail[0])
        return result('pace',[actor,...core,x]);
      if (tail.length===1 && noun(tail[0]) && noun(x) && x!==tail[0] &&
          (senses.has(verb) || verb==='ву' || verb==='нум' || verb==='ми') &&
          (one || (senses.has(verb) && short.length===2 && y==='бу')))
        return result('object',[actor,...core,...short]);
    }

    function run(previous,current,offer,allowPersonal) {
      const old=line(previous,false), reply=line(current,true);
      if (!old || !reply) return null;
      const frame=context(old);
      old.allowPersonal=allowPersonal;
      old.item=itemFrame(old);
      if (!frame && !old.question && !['а','и','мо'].includes(old.words[0]) && !goodWish(old.words)) return null;
      const w=reply.words;
      if (offer) {
        // The inverse only proposes fragments. The decoder must reconstruct
        // every word, including explicit tense, focus and both personal roles.
        const candidates=[[w.at(-1)],[w[0]],w.slice(-2),[w[0],w.at(-1)],['на','и'],['на','эм']];
        if (w.length===3 && w[0]==='и' && w[2]==='а') candidates.push([w[1]]);
        if (goodWish(w)) candidates.push(['на',w[1]]);
        if (reply.cue==='ла' && w.length===4 && w[2]==='куа') candidates.push([w[1]]);
        if (reply.cue==='ла' && w.length===7 && w[3]==='на')
          candidates.push([w[0],w[2],w[4],w[6]]);
        if (reply.cue==='ла' && w.length===4 && w[1]==='ри') candidates.push([w[0],...w.slice(2)]);
        if (reply.cue==='ла' && w.length===3 && w[0]==='ила') candidates.push(w.slice(0,2));
        if (reply.question && w.length===8 && w.at(-3)==='лэм') candidates.push(w.slice(-3));
        if (old.item?.offer && reply.question && (w.length===4 || w.length===5))
          candidates.push([w.at(-4),w.at(-3),w.at(-1)]);
        if (old.item?.attribute && reply.cue==='ли' && w.length>=4)
          candidates.push([w[1+old.item.head.length]]);
        if (reply.cue==='ли' && w[0]==='а' && w[1]==='кэ') candidates.push(w.slice(0,-3));
        if (w.length>2 && w.length<=8) {
          // Prefer the modal alone only if it restores this exact grant.
          // Otherwise retain the older option with the action and goal spoken.
          const grant=w[1]==='тал' && recover(frame,old,reply,['тал']);
          candidates.push(grant?.kind==='grant' && grant.full.join(' ')===w.join(' ') ?
            ['тал'] : w.slice(1),w.slice(2));
        }
        if (reply.question && w.at(-1)==='ри') candidates.push(w.slice(0,-1));
        if (reply.cue==='ла' && w.at(-3)==='мо') candidates.push(w.slice(-3,-1));
        if ((w.length===4 || w.length<=9 && w[4]==='эна') && times.has(w[2]))
          candidates.push([w[1],...w.slice(3)]);
        const accepted=new Set();
        for (const short of candidates) {
          const value=recover(frame,old,reply,short);
          // A noun and its owner or a directive without its addressee may
          // already be understood as a full clause by the conversation reader.
          if (value && (value.full.join(' ')===w.join(' ') ||
              value.kind==='owner' && w.length===2 && value.full.slice(-2).join(' ')===w.join(' ') ||
              ['take','offered'].includes(value.kind) && value.full.slice(1).join(' ')===w.join(' ')))
            accepted.add(reply.say(short));
        }
        if (accepted.size!==1) return null;
        const [short]=accepted;
        const saved=beats(reply.say(w))-beats(short);
        return saved>0 ? {short,saved} : null;
      }
      const answer=recover(frame,old,reply,w);
      if (!answer) return null;
      const notes=[note[answer.kind]];
      if (answer.kind==='perceive' && w[2]==='эна')
        notes.push('После «эна» действует тот же человек. «Ли» отрицает только вторую часть.');
      if (reply.cue && !reply.question && !answer.detail) notes.unshift(reply.cue==='ли' ?
        '«Ли» опровергает весь вопрос. После паузы звучит поправка без отрицания.' :
        '«Ла» подтверждает весь вопрос. После паузы названо ещё одно действие.');
      if (w.at(-1)==='бу') notes.push('«Бу» относится к названному предмету.');
      if (reply.named) notes.push('Ласковое обращение остаётся в своей реплике.');
      return {restored:reply.say(answer.full),notes,...(answer.personal ? {personal:true} : {})};
    }

    // The host knows whether these are still the two immediate turns of
    // a fresh exchange. Older readers supply a single pair by definition.
    return {read:(previous,current,allowPersonal=true)=>run(previous,current,false,allowPersonal),
            suggest:(previous,current,allowPersonal=true)=>run(previous,current,true,allowPersonal)};
  }
  return {prepare,labels};
})();
