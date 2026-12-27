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
  const examples = new Map(/* examples */ []);
  const related = new Map(/* related */ []);
  function mapLink(tokens) {
    if (tokens.some(t => t.error)) return;
    const body = tokens.at(-1)?.raw === '.' ? tokens.slice(0,-1) : tokens;
    const exact = body.every(t => t.word) && examples.get(body.map(t => t.word).join(' '));
    const query = exact || related.get(body.find(t => related.has(t.word))?.word);
    if (query) return {href:'Мысль.html' + query, exact:!!exact};
  }
  return {prepare, mapLink};
})();
