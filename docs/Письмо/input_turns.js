// Additional complete turns in the conversation edition. Never fill an
// addressee from another clause or turn a previous answer into a subject.
window.inputTurns = (() => {
  'use strict';
  function prepare(stock) {
    const syntax = window.inputSyntax.prepare(stock);
    const roots = new Set(Object.values(stock).filter(d => d.op === '-ун').map(d => d.base));
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w]?.group);
    const label = {statement:'Сообщение', directive:'Побуждение', question:'Вопрос'};

    // Both halves must stand on their own with explicit participants.
    function clause(tokens) {
      if (!tokens.length || tokens.some(t => !t.word)) return;
      const now = tokens[0].word === 'лэлэ';
      const result = syntax(now ? tokens.slice(1) : tokens);
      const {kind, main} = result;
      if (result.status !== 'ok' || !label[kind] || !main?.who || main.who.supplied ||
          result.child || result.complete || result.preface || result.answer) return;
      // Current feeling without a second time marker, a phase or an object.
      if (now && (kind !== 'statement' || main.verb.word !== 'нэм' || !person(main.who.word) ||
          tokens.length !== (main.negative ? 4 : 3))) return;
      return result;
    }

    return tokens => {
      if (tokens.length < 2 || tokens.length > 24 ||
          tokens.some(t => t.error || (t.word && t.source !== 'Атлас'))) return;
      const end = tokens.at(-1).raw;
      const list = ['.', '?', '!'].includes(end) ? tokens.slice(0, -1) : tokens;
      const [a, b, c] = list;
      const last = list.length - 1;
      if (a.word === 'эмбо' && last === 1 && end !== '!' && end !== '.') {
        // GoalQuestions.locate and ShortJoin.clearJoin, standalone only.
        const seams = window.shortSeams?.prepare(stock);
        const w = b.word;
        if (!seams || !(roots.has(w) || person(w) && seams.reduced(w) === w) ||
            !seams.goal('эмбо',w)) return;
        return {kind:'open', parts:[['Где',0,0],['Кто или что',1,1]],
          notes:['Полная запись — эмбо ' + w + ' ри']};
      }
      if (a.word === 'ла' && b?.raw === ',' && c?.word === 'малэ' && last === 2 && end !== '?')
        return {kind:'answer', parts:[['Подтверждение',0,0],['Вежливость',2,2]],
          notes:['Без вопроса нельзя восстановить, к чему относится ответ.']};
      if (a.word === 'луа' && end !== '?') {
        const comma = list.findIndex(t => t.raw === ',');
        if (comma < 2) return;
        const when = clause(list.slice(1,comma)), event = clause(list.slice(comma+1));
        if (when?.kind !== 'statement' || event?.kind !== 'statement' ||
            when.main.verb.word !== 'ри' || when.main.role?.kind !== 'place' ||
            !person(when.main.who.word) || !person(event.main.who.word)) return;
        return {kind:'statement', parts:[['Когда',0,comma-1],['Основное сообщение',comma+1,last]],
          notes:['«Луа» отвечает на вопрос «когда?». Эта связь сама по себе не указывает причину.']};
      }

      let start = 0;
      const parts = [], notes = [];
      if (['ла','ли'].includes(a.word) && b?.raw === '.') {
        parts.push([a.word === 'ла' ? 'Подтверждение' : 'Опровержение',0,0]);
        notes.push('Это отдельный ответ. Предыдущий вопрос неизвестен.');
        start = 2;
      }
      const split = list.findIndex((t,i) => i >= start && (t.raw === '.' || t.word === 'на'));
      if (split <= start || split >= last) return;
      const left = clause(list.slice(start,split)), right = clause(list.slice(split+1));
      if (!left || !right || left.kind === 'question' ||
          (right.kind === 'question' ? ['.','!'].includes(end) : end === '?')) return;
      parts.push([label[left.kind],start,split-1]);
      if (list[split].word === 'на') {
        if (![left,right].every(r => r.kind === 'statement' && r.main.property)) return;
        parts.push(['Союз',split,split]);
        notes.push('У каждой части собственное подлежащее.');
      }
      parts.push([label[right.kind],split+1,last]);
      return {kind:right.kind === 'question' ? 'pair' : 'sequence', parts, notes};
    };
  }
  // The package builder indexes the card links. User text never enters the
  // URL and an example never acts as a parser.
  const examples = new Map([["и лэ мэу на нэм тэ а роки лу эт", "?card=1&side=a"], ["лэлэ и мэу лэ тэ а роки лу эт на и нэм лэ тэ а роки лу эт", "?card=1&side=a&full=1"], ["и мэу лэ тэ а роки лу эт на и нэм лэ тэ а ли роки лу эт", "?card=1&side=b"], ["и мэло тэ то лури ри лэ ри эт", "?card=2&side=a"], ["и мэло тэ то лури ри ло ри эт", "?card=2&side=b"], ["и мэло тэ тэсу и ло лэмэ а эт", "?card=3&side=a"], ["и мэло тэ тэсу а ло лэмэ и эт", "?card=3&side=b"], ["и тим тэ ли нэпо эт эна и рис рис тэ нэпо эт", "?card=4&side=a"], ["и ли тим тэ нэпо эт эна и рис рис тэ нэпо эт", "?card=4&side=b"], ["и ми тэ и ми тэ и вэри нал тэпу эн тэ и вэри ло эт эт эт", "?card=5&side=a"], ["и ми ми тэ и вэри нал тэпу эн тэ и вэри ло эт эт", "?card=5&side=b"], ["и ми тэ и рувэ роум си то тэвин на и лэром то тэвин эт", "?card=6&side=a"], ["и ми тэ и рувэ то тэвин на и лэром роум си то тэвин эт", "?card=6&side=b"], ["и мэти эн лу тэ и мэло лэ тэ то лури ри лэ ри эт эт", "?card=7&side=a"], ["и мэти эн лэ тэ и мэло лу тэ то лури ри лэ ри эт эт", "?card=7&side=b"], ["мэн о тэ у тэпо ааму тэ а но ло эт эт", "?card=8&side=a"], ["мэн у тэ о тэпо ааму тэ а но ло эт эт", "?card=8&side=b"], ["о нэм ло ааму на лэ ооу тэ а ки лу эт", "?card=9&side=a"], ["о нэм ло ааму тэ а ки лу эт на о нэм лэ ооу тэ а ки лу эт", "?card=9&side=a&full=1"], ["о нэм ло ооу на лэ ааму тэ а ки лу эт", "?card=9&side=b"], ["о нэм ло ооу тэ а ки лу эт на о нэм лэ ааму тэ а ки лу эт", "?card=9&side=b&full=1"], ["у ру лу нал сиу эн тэ о ки ло эт", "?card=10&side=a"], ["у ру лу нал тэпу эн тэ о ки ло эт", "?card=10&side=b"]]);
  const related = new Map([["тэсу", "?card=3&side=a"], ["лэмэ", "?card=3&side=a"], ["нэпо", "?card=4&side=a"], ["вэри", "?card=5&side=a"], ["тэпу", "?card=5&side=a"], ["рувэ", "?card=6&side=a"], ["тэвин", "?card=6&side=a"], ["лэром", "?card=6&side=a"], ["мэти", "?card=7&side=a"], ["тэпо", "?card=8&side=a"]]);
  function mapLink(tokens) {
    if (tokens.some(t => t.error)) return;
    const body = tokens.at(-1)?.raw === '.' ? tokens.slice(0,-1) : tokens;
    const exact = body.every(t => t.word) && examples.get(body.map(t => t.word).join(' '));
    const query = exact || related.get(body.find(t => related.has(t.word))?.word);
    if (query) return {href:'Мысль.html' + query, exact:!!exact};
  }
  return {prepare, mapLink};
})();
