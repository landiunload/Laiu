// Quantifier order and the context of short questions are read from the text.
window.inputScope = (() => {
  'use strict';
  const labels = {
    "Отрицание количества": "Quantity negation",
    "Количество": "Quantity",
    "Кто действует": "Agent",
    "Кого или что": "Whom or what",
    "О ком речь": "Who is discussed",
    "Отрицание действия": "Action negation",
    "Пассив": "Passive",
    "Начало": "Start",
    "Прекращение": "End",
    "Глагол": "Verb",
    "Время": "Time",
    "Результат": "Result",
    "Перед исполнителем": "Before the agent",
    "Перед объектом": "Before the object",
    "Куда": "Destination",
    "Откуда": "Origin",
    "Где": "Where",
    "Вместе": "Together",
    "Вопрос": "Question",
    "Ответ": "Answer",
    "Повтор": "Repetition",
    "Продолжение": "Continuation",
    "Граница реплик": "Turn boundary",
    "Повторённая часть": "Repeated phrase",
    "Предмет передачи": "Transferred item",
    "Источник": "Source",
    "Получатель": "Recipient",
    "Только этот участник": "Only this actor",
    "Только это действие": "Only this action",
    "Только этот предмет": "Only this item",
    "Только этот источник": "Only this source",
    "Только этот получатель": "Only this recipient",
    "Благодарность": "Thanks",
    "Вопрос сохраняет участников и уточнения действия с точки зрения спрашивающего.": "The question keeps the participants and details of the action from the questioner’s perspective.",
    "Из названных действий получается один полный вопрос.": "The actions mentioned yield one full question.",
    "Ограничение «бу» остаётся при той же части фразы.": "«Бу» still restricts the same part of the clause.",
    "«Ли» опровергает высказывание вместе с «бу». Отрицание одного действия изменило бы смысл.": "«Ли» denies the entire claim including «бу». Negating only the action would change its meaning.",
    "«Ли» опровергает всё содержание вопроса.": "«Ли» denies the entire proposition.",
    "Для полной реплики нужно уточнить, кого обозначает местоимение.": "A full reply needs more context to identify the people meant by the pronoun.",
    "«Ролу» предполагает более ранний случай и выделяет новое действие.": "«Ролу» presupposes an earlier occurrence and marks a new action.",
    "Две формы глагола обозначают продолжение одного действия.": "The two copies of the verb express one continuing action.",
    "Обе группы взяты из предыдущей фразы с той же точки зрения.": "Both groups are carried over from the previous sentence, keeping the same viewpoint.",
    "Время взято из предыдущей фразы.": "The time comes from the previous sentence.",
    "В вопросе ожидают «ла». Ответ может быть и другим.": "The question anticipates «ла». Either answer is possible.",
    "В вопросе ожидают «ли». Ответ может быть и другим.": "The question anticipates «ли». Either answer is possible.",
    "Дальше показано, что подтвердит ответ «ла».": "The following reading is what «ла» would confirm.",
    "«Ла» подтверждает всё содержание вопроса.": "«Ла» confirms the whole proposition in the question.",
    "«Ли» опровергает всё содержание вопроса. В ответе отрицание меняется у первой группы.": "«Ли» denies the entire proposition. Negation changes on the first group in the answer.",
    "«Ли» опровергает всё содержание вопроса. Если первый участник назван, отрицание меняется у глагола.": "«Ли» denies the entire proposition. With a named first participant, negation changes on the verb.",
    "«А» в вопросе становится «и» в ответе.": "«А» in the question becomes «и» in the answer.",
    "«И» в вопросе становится «а» в ответе.": "«И» in the question becomes «а» in the answer.",
    "Парные «ли» перед одним словом снимают друг друга.": "Pairs of li before the same word cancel out.",
    "Первой названа группа исполнителей.": "The agents come first.",
    "Первой названа группа объектов действия.": "The objects of the action come first.",
    "Отрицание перед глаголом действует внутри первой группы и охватывает вторую.": "Negation before the verb applies within the first group and includes the second.",
    "Проверяется участие. Можно действовать в одиночку или в составе группы.": "Participation may be individual or as part of a group.",
    "Проверяется действие каждого в одиночку.": "Each person is considered acting alone.",
    "Проверяется совместное действие всей группы как одного целого.": "The entire group is considered acting together as one unit.",
    "Совместное действие всей группы утверждается.": "The whole group acts together.",
    "Совместное действие всей группы отрицается.": "The statement denies that the whole group acts together.",
    "Охват группы — все без исключения.": "Group scope · all without exception.",
    "Охват группы — хотя бы один. Возможно, все.": "Scope covers at least one member, possibly all.",
    "Охват группы — ни одного.": "Group scope · none.",
    "Охват группы — не все. Есть хотя бы одно исключение.": "Not all are covered. There is at least one exception.",
    "Действие выполняется для каждой пары.": "The action holds for every pair.",
    "Действие не выполняется ни для одной пары.": "The action holds for no pair.",
    "Для каждого из первой группы подходит хотя бы один из второй. Это могут быть разные участники.": "For each member of the first group, at least one member of the second fits. These may differ.",
    "Для каждого из первой группы есть хотя бы один из второй, с которым действие не выполняется.": "For each member of the first group, there is at least one in the second for whom the action does not hold.",
    "Хотя бы один из первой группы подходит сразу для всех из второй. Таких общих участников может быть несколько.": "At least one member of the first group works for everyone in the second. There may be several such common members.",
    "Есть хотя бы один из первой группы, для которого действие не выполняется ни с кем из второй.": "For at least one member of the first group the action holds with nobody in the second.",
    "Есть хотя бы один исполнитель и хотя бы один объект, с которым он выполняет действие.": "At least one agent performs the action on at least one object.",
    "Есть хотя бы одна пара, для которой действие не выполняется.": "For at least one pair the action does not hold."
  };
  const pairs = {
    all: {
      all:['Действие выполняется для каждой пары.', 'Действие не выполняется ни для одной пары.'],
      some:['Для каждого из первой группы подходит хотя бы один из второй. Это могут быть разные участники.',
            'Для каждого из первой группы есть хотя бы один из второй, с которым действие не выполняется.']
    },
    some: {
      all:['Хотя бы один из первой группы подходит сразу для всех из второй. Таких общих участников может быть несколько.',
           'Есть хотя бы один из первой группы, для которого действие не выполняется ни с кем из второй.'],
      some:['Есть хотя бы один исполнитель и хотя бы один объект, с которым он выполняет действие.',
            'Есть хотя бы одна пара, для которой действие не выполняется.']
    }
  };
  const single = {
    all:'Охват группы — все без исключения.',
    some:'Охват группы — хотя бы один. Возможно, все.',
    none:'Охват группы — ни одного.',
    notAll:'Охват группы — не все. Есть хотя бы одно исключение.'
  };
  const quantities = new Set(['ам','мэви','иам','нэ']);
  const verbs = new Set(['пи','би','бис','ко','мил','та']);
  const movement = new Set(['ки','роки','ру']);
  const transfer = new Set(['му','кэ']);
  const people = new Set(['и','а','у','о','э','ии','ила','инэ','аа','ааа','уу','оо','ээ']);
  const focusLabels = {actor:'Только этот участник',action:'Только это действие',item:'Только этот предмет',
    source:'Только этот источник',recipient:'Только этот получатель'};
  const times = new Set(['ло','лэ','лу']);
  const markers = new Set(['эм','лам','лим']);
  const unclearReply = new Set(['ии','инэ','аа','ааа']);
  const derived = new Set(['-ур','-ас','-ив','-ум','-ри','-эвэ','-ал']);
  const relations = {куа:'Куда',эн:'Откуда',ин:'Где'};
  const shiftPerson = word => word==='а' ? 'и' : word==='и' ? 'а' : word;

  function interpret({first, second, denied, joint}, notes) {
    const agent = first.role === 'agent' ? first : second;
    const mode = joint ? 'joint' : agent.q === 'мэви' ? 'alone' : agent.q ? 'participant' : 'named';
    const order = [];
    let negative = false;
    function bind(arg) {
      // Push denial through each quantifier separately. A named argument
      // and the whole acting group are fixed, so neither introduces a loop.
      negative = negative !== arg.negative;
      let binder = 'fixed';
      if (arg.role === 'agent' && joint) binder = 'whole';
      else if (arg.q) {
        if (arg.q === 'нэ') negative = !negative;
        const universal = arg.q === 'ам' || arg.q === 'мэви';
        binder = universal !== negative ? 'all' : 'some';
      }
      order.push([arg.role,arg.word,binder]);
    }
    bind(first);
    negative = negative !== denied;
    if (second) bind(second);
    const scope = {order,negative,mode};
    const loops = order.map(row=>row[2]).filter(q=>q==='all'||q==='some');
    if (second && notes) {
      if (loops.length===2) notes.push(first.role==='agent' ? 'Первой названа группа исполнителей.'
        : 'Первой названа группа объектов действия.');
      if (denied && first.q && !joint)
        notes.push('Отрицание перед глаголом действует внутри первой группы и охватывает вторую.');
      if (mode === 'participant') notes.push('Проверяется участие. Можно действовать в одиночку или в составе группы.');
      if (mode === 'alone') notes.push('Проверяется действие каждого в одиночку.');
      if (mode === 'joint' && loops.length) notes.push('Проверяется совместное действие всей группы как одного целого.');
    }
    let coverage = null, summary;
    if (loops.length === 2) summary = pairs[loops[0]][loops[1]][Number(negative)];
    else if (!loops.length) summary = negative ? 'Совместное действие всей группы отрицается.'
                                              : 'Совместное действие всей группы утверждается.';
    else {
      const meaning = negative ? (loops[0]==='all' ? 'none' : 'notAll') : loops[0];
      summary = single[meaning];
      if (!second || (first.role==='agent' && !first.q)) coverage = meaning;
    }
    return {scope,coverage,summary};
  }

  function render(frame) {
    const {first,second,denied,aspect,passive,phase,verb,time,result,role,spatial,joint} = frame;
    if (frame.event) {
      const {actor,focus,item,source,recipient} = frame.event;
      const mark = slot => focus===slot && 'бу';
      return [actor,mark('actor'),denied && 'ли',aspect==='again' && 'ролу',phase,verb,time,
        aspect==='continuing' && verb,result,mark('action'),item,mark('item'),source && 'эн',source,mark('source'),
        recipient && 'куа',recipient,mark('recipient'),...spatial].filter(Boolean).join(' ');
    }
    const group = a => a ? [a.negative && 'ли',a.q,a.word] : [];
    return [...group(first),denied && 'ли',aspect==='again' && 'ролу',passive,phase,verb,time,
      aspect==='continuing' && verb,result,role,...group(second),...spatial,joint && 'наау'].filter(Boolean).join(' ');
  }

  function answer(frame, word, notes) {
    // The respondent changes viewpoint before affirming or denying the whole
    // proposition. Group membership and polite address need extra context.
    const {first,second} = frame;
    if ([first,second].some(a=>a && !a.q && unclearReply.has(a.word))) return null;
    const shift = a => {
      if (!a || a.q || !['и','а'].includes(a.word)) return a;
      notes.push(a.word==='а' ? '«А» в вопросе становится «и» в ответе.' : '«И» в вопросе становится «а» в ответе.');
      return {...a,word:shiftPerson(a.word)};
    };
    const reply = {...frame,first:shift(first),second:shift(second)};
    if (word==='ла') notes.push('«Ла» подтверждает всё содержание вопроса.');
    else if (first.q) {
      reply.first = {...first,negative:!first.negative};
      notes.push('«Ли» опровергает всё содержание вопроса. В ответе отрицание меняется у первой группы.');
    } else {
      reply.denied = !reply.denied;
      notes.push('«Ли» опровергает всё содержание вопроса. Если первый участник назван, отрицание меняется у глагола.');
    }
    const {scope,coverage,summary} = interpret(reply);
    notes.push(summary);
    return {scope,coverage,full:render(reply)};
  }

  function eventAnswer(frame, word, notes) {
    const {actor,source,recipient,focus} = frame.event;
    const deny = word==='ли';
    if (deny && focus) {
      notes.push('«Ли» опровергает высказывание вместе с «бу». Отрицание одного действия изменило бы смысл.');
      return {word};
    }
    notes.push(deny ? '«Ли» опровергает всё содержание вопроса.' : '«Ла» подтверждает всё содержание вопроса.');
    if ([actor,source,recipient].some(person=>unclearReply.has(person))) {
      notes.push('Для полной реплики нужно уточнить, кого обозначает местоимение.');
      return {word};
    }
    const event = {...frame.event,actor:shiftPerson(actor),source:shiftPerson(source),recipient:shiftPerson(recipient)};
    return {word,full:render({...frame,event,denied:deny!==frame.denied})};
  }

  // Compare the recovered questions rather than the original statements.
  // An explicit tense can settle a time difference but cannot change a role.
  function recover(context, verb, stated, denied, retained) {
    let chosen, key;
    for (const candidate of context) {
      if (verb && verb!==candidate.verb) continue;
      if (retained.length && (retained.length!==candidate.tail.length ||
          retained.some((word,i)=>word!==candidate.tail[i]))) continue;
      const frame = {...candidate,time:stated || candidate.time,denied,aspect:verb ? 'continuing' : 'again'};
      const meaning = render({...frame,time:frame.time || 'лэ',role:frame.role==='ас' ? '' : frame.role});
      if (key && key!==meaning) return null;
      if (!chosen || !frame.time) chosen = frame;
      key = meaning;
    }
    return chosen;
  }

  function prepare(stock) {
    const singular = new Set();
    const named = new Set(['то','во','том','вом']);
    for (const [word,d] of Object.entries(stock)) {
      if ((d.group==='Существительные' && d.op!=='-ам') || derived.has(d.op)) singular.add(word);
      // Some basic nouns are grouped by register. The address itself is not a noun here.
      if (d.op==='-ун') singular.add(d.base);
      if (d.op==='-ам' || (d.theme==='Местоимения' && ['Местоимения','Ясные формы'].includes(d.group)))
        named.add(word);
    }
    return tokens => {
      const end = tokens.at(-1)?.raw;
      const body = ['.','?'].includes(end) ? tokens.slice(0,-1) : tokens;
      if (body.length<3 || tokens.some(t=>t.error) ||
          body.some(t=>!['.','?',','].includes(t.raw) && (t.source!=='Атлас' || !Object.hasOwn(stock,t.word)))) return null;
      const words = body.map(t=>t.word ? stock[t.word].alias || t.word : t.raw);
      const thanks = words.at(-1)==='малу' ? (words.at(-2)===',' ? 2 : 1) : 0;
      const candidate = words.at(-1-thanks);
      const replyWord = words.at(-2-thanks)==='?' && ['ла','ли'].includes(candidate) ? candidate : '';
      const last = words.length-(replyWord ? 3+thanks : 1);
      const marker = markers.has(words[last]) ? words[last] : '';
      if (thanks && !replyWord) return null;
      if (replyWord && !marker) return null;
      if (end==='?' && (!marker || replyWord)) return null;
      if (end==='.' && marker && !replyWord) return null;
      const parts = [], notes = [], canonical = [];
      let at = 0, repeated = false;
      function part(label, size=1) {
        parts.push([label,at,at+size-1]);
        const word = words[at];
        canonical.push(...words.slice(at,at+size));
        at += size;
        return word;
      }
      const option = (word,label) => words[at]===word && part(label);
      const takeTime = () => times.has(words[at]) ? part('Время') : '';
      function negation(label) {
        const start = at;
        while (words[at]==='ли') at++;
        const count = at-start;
        if (count) parts.push([label,start,at-1]);
        if (count>1) repeated = true;
        if (count%2) canonical.push('ли');
        return count;
      }
      function argument() {
        const count = negation('Отрицание количества');
        const q = quantities.has(words[at]) ? part('Количество') : '';
        const word = words[at];
        if (!singular.has(word) && (q || !named.has(word))) return null;
        if (count && !q) return null;
        const index = parts.length;
        part('Кто действует');
        return {word,q,negative:count%2===1,index,role:'agent'};
      }
      function readSpatial() {
        if (!Object.hasOwn(relations,words[at])) return [];
        if (!['тив','там','ти'].includes(words[at+1])) return null;
        const pair = words.slice(at,at+2);
        part(relations[words[at]],2);
        return pair;
      }
      function clause() {
        const first = argument();
        if (!first) return null;
        const focuses = [];
        function focus(slot) {
          if (option('бу',focusLabels[slot])) focuses.push(slot);
        }
        focus('actor');
        const denied = negation('Отрицание действия')%2===1;
        const again = option('ролу','Повтор');
        const passive = option('сэ','Пассив');
        const phase = option('тиа','Начало') || option('нэо','Прекращение');
        const verb = words[at];
        const sleep = verb==='но';
        const motion = movement.has(verb), giving = transfer.has(verb);
        if (!motion && !giving && !sleep && !verbs.has(verb)) return null;
        if (sleep && (passive || phase || !first.q || first.q==='мэви')) return null;
        if (!giving && focuses.length) return null;
        part('Глагол');
        const time = takeTime();
        const continuing = option(verb,'Продолжение');
        if (again && continuing) return null;
        const aspect = again ? 'again' : continuing ? 'continuing' : 'ordinary';
        const tail = canonical.length;
        const result = !sleep && option('ка','Результат');
        const frame = {first,denied,aspect,passive,phase,verb,time,result,spatial:[]};
        if (motion || giving) {
          if (first.q || passive || !people.has(first.word)) return null;
          const event = {mode:motion ? 'movement' : 'transfer',actor:first.word,verb,phase:phase || '',result:!!result};
          if (giving) {
            focus('action');
            if (!['ил','вус'].includes(words[at])) return null;
            event.item = part('Предмет передачи');
            focus('item');
            for (const [prep,slot,label] of [['эн','source','Источник'],['куа','recipient','Получатель']]) {
              if (words[at]!==prep) continue;
              if (!people.has(words[at+1])) return null;
              event[slot] = words[at+1];
              part(label,2);
              focus(slot);
            }
            if (focuses.length>1) return null;
            event.focus = focuses[0] || '';
          }
          frame.event = event;
        } else if (sleep) parts[first.index][0] = 'О ком речь';
        else {
          if (passive) {
            frame.role = option('рэн','Перед исполнителем');
            if (!frame.role) return null;
          } else frame.role = option('ас','Перед объектом');
          const second = argument();
          if (!second || (!first.q && !second.q)) return null;
          const patient = passive ? first : second;
          if (patient.q==='мэви') return null;
          patient.role = 'patient';
          parts[patient.index][0] = 'Кого или что';
          frame.second = second;
        }
        if (motion || frame.second) {
          frame.spatial = readSpatial();
          if (!frame.spatial) return null;
        }
        if (frame.second) {
          frame.joint = !!option('наау','Вместе');
          if (frame.joint && (passive ? frame.second : first).q!=='ам') return null;
        }
        frame.tail = canonical.slice(tail);
        return frame;
      }

      const boundary = words.lastIndexOf('.');
      const followUp = boundary>=0;
      let frame;
      if (!followUp) {
        frame = clause();
        if (!frame || frame.event) return null;
      } else {
        if (!marker) return null;
        const context = [];
        while (at<=boundary) {
          const earlier = clause();
          if (!earlier || earlier.verb==='но' || earlier.aspect!=='ordinary' || !option('.','Граница реплик')) return null;
          context.push(earlier);
        }
        let stated = takeTime(), verb = '', retained = [];
        const denied = negation('Отрицание действия')%2===1;
        if (!option('ролу','Повтор')) {
          if (stated || at>=last) return null;
          verb = part('Глагол');
          stated = takeTime();
          if (!option(verb,'Продолжение')) return null;
          if (at<last) {
            retained = words.slice(at,last);
            part('Повторённая часть',retained.length);
          }
        }
        frame = recover(context,verb,stated,denied,retained);
        if (!frame) return null;
        if (context.length>1) notes.push('Из названных действий получается один полный вопрос.');
        notes.push(frame.event || context.length>1
          ? 'Вопрос сохраняет участников и уточнения действия с точки зрения спрашивающего.'
          : 'Обе группы взяты из предыдущей фразы с той же точки зрения.');
        if (frame.event?.focus) notes.push('Ограничение «бу» остаётся при той же части фразы.');
        if (!stated) notes.push('Время взято из предыдущей фразы.');
      }
      const {time,aspect} = frame;
      if (marker) {
        if (at!==last) return null;
        part('Вопрос',replyWord ? 2 : 1);
        if (replyWord) part('Ответ');
        if (thanks) part('Благодарность',thanks);
      }
      if (at!==words.length) return null;
      if (repeated) notes.push('Парные «ли» перед одним словом снимают друг друга.');
      if (aspect==='again') notes.push('«Ролу» предполагает более ранний случай и выделяет новое действие.');
      if (aspect==='continuing') notes.push('Две формы глагола обозначают продолжение одного действия.');
      if (marker==='лам') notes.push('В вопросе ожидают «ла». Ответ может быть и другим.');
      if (marker==='лим') notes.push('В вопросе ожидают «ли». Ответ может быть и другим.');
      const kind = replyWord || followUp ? 'sequence' : marker ? 'question' : 'statement';
      const row = {kind,parts,notes,canonical:canonical.join(' ').replace(/ ([.?,])/g,'$1'),aspect,time:time || 'лэ'};
      if (marker) row.marker = marker;
      if (followUp) row.expanded = render(frame)+' '+marker;
      if (frame.event) {
        row.scope = {...frame.event,negative:frame.denied,spatial:frame.spatial};
        if (replyWord) row.reply = eventAnswer(frame,replyWord,notes);
        return row;
      }
      const {scope,coverage,summary} = interpret(frame,notes);
      row.scope = scope;
      row.coverage = coverage;
      if (replyWord) {
        row.reply = answer(frame,replyWord,notes);
        if (!row.reply) return null;
      } else {
        if (marker) notes.push('Дальше показано, что подтвердит ответ «ла».');
        notes.push(summary);
      }
      return row;
    };
  }
  return {prepare,labels};
})();
