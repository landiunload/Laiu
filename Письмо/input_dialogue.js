// Dialogue patterns on top of the single-utterance reader.
window.inputDialogue = (() => {
  'use strict';
  function hint(r, stock) {
    const words = r.words.map(t => t.word).join(' ');
    const last = r.words.at(-1);
    const text = {
      person:'Кого обозначает «' + words + '»? Без вопроса неизвестно, кто действует и к кому обращаются.',
      location:'«' + words + '» указывает на место. Не названо, кто или что там находится.',
      moment:'«' + words + '» указывает на время. Какое событие вы имеете в виду?',
      pointing:'Для «' + words + '» нужен предмет, на который указывают, или предыдущее упоминание.',
      count:r.words.length > 1 ? 'Названо количество и что считают. Какое действие связывает их с разговором?'
        : 'Число само по себе не называет того, что считают. Нужен вопрос или название предмета.',
      place:'«' + words + '» задаёт место. Для полной мысли назовите, кто там находится или что там происходит.',
      noun:stock[last.word]?.op === 'сул-' && r.words.length > 1
        ? 'У группы «' + words + '» назван владелец. Действие или вопрос, к которому она относится, не указаны.'
        : '«' + words + '» называет предмет или человека. Без предыдущего вопроса неизвестна его роль в ответе.',
    }[r.fragment];
    // @study
    return {...r, text:(r.address ? 'Этикет или обращение отделены. ' : '') + text};
    // @end
    // @core return {...r, text};
  }

  function prepare(stock, base) {
    const person = t => ['Местоимения','Ясные формы'].includes(stock[t?.word]?.group);
    const noun = t => stock[t?.word]?.group === 'Существительные';
    const owner = t => stock[t?.word]?.op === 'сул-';
    const pointing = t => ['то','во'].includes(t?.word);
    const listener = {word:'а', supplied:true};
    const role = (kind, marker, value) => ({kind, marker, value});
    const independent = (p, o) => person(o) && !(p.word === o.word && ['и','а'].includes(p.word));

    // Two distinct clauses. Matching demonstratives do not prove identity.
    function pair(list, single) {
      const split = list.findIndex(t => t.raw === '.');
      if (split !== 3 || !pointing(list[0]) || !noun(list[2])) return;
      const first = base(list.slice(0, split));
      if (first.status !== 'ok' || first.kind !== 'statement' || first.main.verb.word !== 'ри') return;
      const second = list.slice(split+1);
      const who = person(second[0]) ? second.shift() : single ? listener : null;
      const [verb,object,question] = second;
      if (!who || second.length !== 3 || verb.word !== 'пи' || !pointing(object) || question.word !== 'эм') return;
      // @study
      return {kind:'pair', trial:'Две фразы', main:first.main, child:{who,verb,object,question},
      // @end
      // @core return {kind:'pair', main:first.main, child:{who,verb,object,question},
        note:'Сначала сообщение, затем отдельный вопрос. Для указательных слов нужен общий ориентир. Совпадение предметов не установлено.'};
    }

    // Only the subject may be copied across эна. Each side needs its own
    // object and its own complete parse. No inherited tense or polarity.
    function contrast(list) {
      // The address belongs to the whole turn, never to the second clause.
      const address = list[1]?.raw === ',' && stock[list[0].word]?.op === '-ун' ? list[0] : null;
      if (address) list = list.slice(2);
      const split = list.findIndex(t => t.word === 'эна');
      if (split < 1 || !person(list[0]) || !list[split+1] || list.some(t => !t.word)) return;
      const first = base(list.slice(0, split));
      const right = list.slice(split+1);
      const shared = !person(right[0]);
      const second = base(shared ? [list[0], ...right] : right);
      const simple = r => r.status === 'ok' && r.kind === 'statement' && !r.child &&
        person(r.main?.who) && person(r.main.object) && !r.main.role && !r.main.focus &&
        !r.main.mark && !r.main.phase && !r.main.again && !r.main.continuing && !r.main.result;
      if (!simple(first) || !simple(second) || !['би','бис','пи'].includes(first.main.verb.word) ||
          !['тим','рэл','нэм','мил'].includes(second.main.verb.word)) return;
      // @study
      return {kind:'contrast', trial:'Союз эна', main:first.main, joint:list[split],
      // @end
      // @core return {kind:'contrast', main:first.main, joint:list[split],
        ...(address ? {address} : {}), child:{...second.main, restored:shared},
        note:shared ? 'После «эна» восстановлено подлежащее «' + first.main.who.word +
          '». Время и отрицание каждой части самостоятельны.' : 'У каждой части собственное подлежащее.'};
    }

    function story(words) {
      const [verb,object,to,recipient,marker,topic] = words;
      if (verb?.word !== 'мит' || object?.word !== 'мэра' || to?.word !== 'куа' || !person(recipient) ||
          !(words.length === 4 || (words.length === 6 && marker.word === 'лэм' && noun(topic)))) return;
      return {verb,object,role:role('recipient',to,recipient),extra:marker ? role('topic',marker,topic) : null};
    }

    function utterance(list, single) {
      const items = [...list];
      let preface, address, polite;
      if (['ла','ли'].includes(items[0]?.word) && [',','.'].includes(items[1]?.raw)) {
        preface = items.shift();
        items.shift();
      }
      if (items[1]?.raw === ',') {
        if (items[0].word === 'малэ') polite = items.shift();
        else if (stock[items[0].word]?.op === '-ун') address = items.shift();
        else return;
        items.shift();
      }
      const closing = items.at(-2)?.raw === ',' && items.at(-1)?.word === 'малэ';
      if (closing) {
        if (polite) return;
        polite = items.pop();
        items.pop();
      }
      if (!items.length || items.some(t => !t.word)) return;
      const question = items.at(-1).word === 'эм' ? items.pop() : null;
      const [a,b,c,d,e] = items;
      const n = items.length;
      // @study
      const result = (main, note, child) => ({trial:'TALK', preface, address, polite,
      // @end
      // @core const result = (main, note, child) => ({preface, address, polite,
        kind:question ? 'question' : main.directive ? 'directive' : main.verb ? 'statement' : 'wish',
        main:{...main, question}, child, note});
      if (polite && !closing) {
        if (single && !question && n === 4 && a.word === 'мо' && b.word === 'ролу' && c.word === 'мит' && pointing(d))
          return result({who:listener,directive:a,again:b,verb:c,object:d}, 'Просьба повторить указанную реплику. Её содержание нужно знать отдельно.');
        return;
      }
      if (closing && (question || b?.word !== 'тал' || c?.word !== 'вэл')) return;
      if (!question && n === 4 && stock[a.word]?.group === 'Прилагательные' &&
          b.word === 'мэмиам' && c.word === 'куа' && d.word === 'а')
        return result({quality:a,object:b,role:role('recipient',c,d)}, 'Пожелание адресовано собеседнику. Взаимность зависит от предыдущего хода.');
      if (address) return;
      if (question && n === 4 && a.word === 'мэс' && person(b) && c.word === 'ри' && ['тоу','воу'].includes(d.word))
        return result({moment:a,who:b,verb:c,role:role('location',null,d)}, '«Мэс» отсылает к выбранному моменту отсчёта.');
      if (['тумло','тумлэ','тумлу'].includes(a?.word) && person(b) && ['ки','ру','роки'].includes(c?.word) &&
          (n === 3 || (n === 4 && d.word === 'нуу'))) {
        const action = base(items.slice(1));
        if (action.status === 'ok')
          return result({...action.main, day:a}, 'День отсчитывается от общей даты разговора.');
      }
      if (question && n === 3 && person(a) && b.word === 'ри' && c.word === 'вэн')
        // @study
        return result({who:a,verb:b,property:c}, 'Пробный признак усталости.');
        // @end
        // @core return result({who:a,verb:b,property:c}, 'Вопрос о том, устал ли собеседник или другой участник.');
      if (!question && d && ['лав','нэн'].includes(items.at(-2).word) && noun(items.at(-1)) &&
          items.at(-3).word === 'ри' && ((n === 4 && person(a)) || (n === 5 && noun(a) && owner(b)))) {
        const marker = items.at(-2);
        return result({who:a,holder:n === 5 ? b : null,verb:items.at(-3),
          role:role(marker.word === 'лав' ? 'beside' : 'behind',marker,items.at(-1))},
          marker.word === 'лав' ? 'Рядом с ориентиром, снаружи.' : 'Сторону обзора собеседники согласуют отдельно.');
      }
      if (!person(a)) return;
      if (question && !preface && b?.word === 'ми' && c?.word === 'тэ' && person(d) && items.at(-1).word === 'эт') {
        const inner = story(items.slice(4,-1));
        if (inner) return result({who:a,verb:b,modal:true},
          'Вопрос о желании. Рассказчик и получатель названы отдельно. Рассказ мог ещё не начаться.',
          {who:d,...inner});
        return;
      }
      if (question && !preface && b?.word === 'мит' && c?.word === 'лу') {
        const future = story([b,...items.slice(3)]);
        if (future) return result({who:a,time:c,...future},
          'Вопрос о будущем рассказе. Предложение рассказать зависит от ситуации.');
        return;
      }
      const directive = b?.word === 'мо' ? b : null;
      if (directive && (a.word !== 'а' || question)) return;
      const modal = b?.word === 'тал';
      const tail = items.slice(directive || modal ? 2 : 1);
      const [verb,x,y,z,t] = tail;
      const action = (part,note) => modal
        ? result({who:a,verb:b,modal:true},note,{who:a,shared:true,...part})
        : result({who:a,directive,...part},note);
      if (['тун','пум','вэл'].includes(verb?.word) && independent(a,tail.at(-1)) &&
          (tail.length === 2 || (tail.length === 3 && x.word === 'лу' && !directive)))
        return action({verb,object:tail.at(-1),time:y ? x : null},
          modal ? 'Речь о разрешении. Само действие не утверждается.' : 'Названы два участника действия.');
      if (modal && verb?.word === 'ки' && tail.length === 3 && x.word === 'лан' && person(y))
        return action({verb,role:role('companion',x,y)}, 'Разрешение относится к действующему, спутник назван отдельно.');
      if (directive && verb?.word === 'ри' && tail.length === 5 && x.word === 'лан' && person(y) &&
          z.word === 'рэв' && t.word === 'пур')
        return action({verb,role:role('companion',x,y),extra:role('until',z,t)}, 'Конечная граница — начало утра.');
      const telling = !modal && story(tail);
      if (telling) return action(telling,question
        // @study
        ? 'Вопрос о самом рассказе. Чтобы спросить о желании, используйте «а ми тэ … эт эм?».'
        : t ? 'Порядок темы после получателя экспериментальный.' : 'Получатель сказки назван явно.');
        // @end
        // @core ? t ? 'После просьбы о сказке этот вопрос уточняет тему. Ответ собеседника ещё неизвестен.'
        // @core   : 'Вопрос о самом рассказе. Чтобы спросить о желании, используйте «а ми тэ … эт эм?».'
        // @core : t ? 'После получателя названа тема сказки.' : 'Получатель сказки назван явно.');
    }

    // @study
    return (tokens, single = false, enabled = false) => {
    // @end
    // @core return (tokens, single = false) => {
      const prior = base(tokens,single);
      if (prior.fragment) return hint(prior,stock);
      // @study
      if (enabled !== true || prior.status === 'ok' || !tokens.length || tokens.some(t =>
          t.error || (t.word && !['Атлас','TALK'].includes(t.source)))) return prior;
      // @end
      // @core if (prior.status === 'ok' || !tokens.length || tokens.some(t =>
      // @core     t.error || (t.word && t.source !== 'Атлас'))) return prior;
      const list = [...tokens];
      const ending = ['.','!','?'].includes(list.at(-1).raw) ? list.pop().raw : '';
      // @study
      const trial = list.some(t => t.source === 'TALK');
      const result = trial ? utterance(list,single === true) :
        list.some(t => t.raw === '.') ? pair(list,single === true) : contrast(list);
      if (!result || (ending === '?' && !['question','pair'].includes(result.kind)))
        return trial ? {...prior, text:'Встречается слово TALK, но целая реплика не подходит ни под одну проверяемую рамку диалога.'} : prior;
      // @end
      // @core const result = utterance(list,single === true) ||
      // @core   (list.some(t => t.raw === '.') ? pair(list,single === true) : contrast(list));
      // @core if (!result || (ending === '?' && !['question','pair'].includes(result.kind))) return prior;
      return {status:'ok',...result};
    };
  }
  return {prepare};
})();
