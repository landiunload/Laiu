// Four independent, complete statements. Offsets are inclusive token indices.
window.inputRoles = (() => {
  'use strict';
  const verbs = new Set(['пи','би','бис','ко','мил','та']);
  const times = new Set(['ло','лэ','лу']);
  const phases = new Set(['тиа','нэо']);
  const quantities = new Set(['ам','иам','нэ']);
  const nounEndings = new Set(['-ур','-ас','-ив','-ум','-ри','-эвэ','-ал','-ам']);
  const independent = (a,b) => a !== b || !['и','а'].includes(a);
  function sleepMeaning(scope, tense) {
    const [one,many] = tense === 'ло' ? ['спал','спали']
      : tense === 'лу' ? ['будет спать','будут спать'] : ['спит','спят'];
    return {
      all:'Все в группе ' + many + '.',
      notAll:'Не все ' + many + '. Хотя бы один не ' + one + '. Возможно, не ' + one + ' никто.',
      some:'Хотя бы один ' + one + '. Возможно, ' + many + ' все.',
      none:'Никто в группе не ' + one + '.',
    }[scope];
  }
  const complement = {all:'notAll', notAll:'all', some:'none', none:'some'};

  function prepare(stock) {
    const nouns = new Set();
    const persons = new Set();
    for (const [w, entry] of Object.entries(stock)) {
      if (['Местоимения', 'Ясные формы'].includes(entry.group) && entry.theme === 'Местоимения')
        persons.add(w);
      if (entry.group === 'Существительные' || nounEndings.has(entry.op)) nouns.add(w);
      // The Atlas also groups some basic nouns by register.
      if (entry.op === '-ун') nouns.add(entry.base);
    }
    const participant = w => persons.has(w) || nouns.has(w);
    const singular = w => nouns.has(w) && stock[w].op !== '-ам';

    return tokens => {
      const end = tokens.length - Number(tokens.at(-1)?.raw === '.');
      if (end < 3 || end > 10 || tokens.some(t => t.error)) return;
      const body = tokens.slice(0,end);
      if (body.some(t => t.source !== 'Атлас' || !stock[t.word])) return;
      const words = body.map(t => t.word);
      const parts = [];
      const notes = [];
      let i = 0;
      function part(label, size = 1) {
        const start = i;
        i += size;
        parts.push([label, start, i-1]);
        return words[start];
      }
      const take = (word, label) => words[i] === word && part(label);
      const time = label => times.has(words[i]) && part(label);

      function passive() {
        if (!participant(words[i])) return;
        const patient = part('Кого или что');
        const negative = take('ли', 'Отрицание');
        if (!take('сэ', 'Пассив')) return;
        if (phases.has(words[i])) part(words[i] === 'тиа' ? 'Начало' : 'Прекращение');
        if (!verbs.has(words[i])) return;
        part('Глагол');
        time('Время');
        take('ка', 'Результат');
        notes.push('«Сэ» ставит на первое место того, на кого направлено действие, или сам предмет.');
        if (take('рэн', 'Перед исполнителем')) {
          if (!participant(words[i]) || !independent(words[i], patient)) return;
          part('Кто действует');
          notes.push('После «рэн» назван исполнитель.');
        } else notes.push('Исполнитель не назван. Сколько исполнителей, неизвестно.');
        if (negative) notes.push('«Ли» отрицает действие в пассиве.');
        return true;
      }

      function cause() {
        if (!persons.has(words[i])) return;
        const initiator = part('Кто побуждает');
        part('Побуждение другого');
        time('Время побуждения');
        if (!persons.has(words[i]) || !independent(initiator, words[i])) return;
        const actor = part('Кто действует');
        if (!['кэ','ву','ки','но','мит'].includes(words[i])) return;
        const verb = part('Действие исполнителя');
        time('Время действия');
        take('ка', 'Результат действия');
        if (verb === 'кэ' || verb === 'ву') {
          take('ас', 'Перед объектом');
          if (!nouns.has(words[i])) return;
          part('Объект');
        } else if (verb === 'ки' && words[i] === 'куа') {
          if (!['там','тив','ти'].includes(words[i+1])) return;
          part('Куда', 2);
        }
        notes.push('От «' + initiator + '» исходит побуждение. Исполнитель «' + verb + '» — «' + actor + '».');
        if (verb === 'кэ') notes.push('«Мут» означает побуждение. Для передачи вещи служит «му».');
        return true;
      }

      function sleep() {
        const outer = take('ли', 'Отрицание количества');
        if (!quantities.has(words[i]) || !singular(words[i+1])) return;
        const q = part('Количество');
        part('О ком речь');
        const inner = take('ли', 'Отрицание сна');
        if (!take('но', 'Глагол')) return;
        const tense = time('Время');
        // The two negatives cannot be cancelled across the subject.
        const base = (inner ? {ам:'none', иам:'notAll', нэ:'all'}
                            : {ам:'all', иам:'some', нэ:'none'})[q];
        if (outer) notes.push('«Ли» перед «' + q + '» отрицает количество.');
        if (inner) notes.push('«Ли» перед «но» отрицает сон.');
        notes.push(sleepMeaning(outer ? complement[base] : base, tense));
        return true;
      }

      function witness() {
        const first = words[i];
        if (!['ам','иам'].includes(first) || !singular(words[i+1])) return;
        const pass = words[i+2] === 'сэ';
        part(pass ? 'Кого или что' : 'Кто действует', 2);
        if (pass) part('Пассив');
        if (!verbs.has(words[i])) return;
        part('Глагол');
        time('Время');
        if (pass) {
          if (!take('рэн', 'Перед исполнителем')) return;
        } else take('ас', 'Перед объектом');
        if (words[i] !== (first === 'ам' ? 'иам' : 'ам') || !singular(words[i+1])) return;
        part(pass ? 'Кто действует' : 'Кого или что', 2);
        notes.push(first === 'ам'
          ? 'Для каждого из первой группы нужен хотя бы один из второй. Это могут быть разные участники.'
          : 'Хотя бы один из первой группы связан со всеми из второй. Таких общих участников может быть несколько.');
        return true;
      }

      const read = words[1] === 'мут' ? cause : participant(words[0]) ? passive
        : words[0] === 'ли' || words[2] === 'ли' || words[2] === 'но' ? sleep : witness;
      if (read() && i === end) return {kind:'statement', parts, notes};
    };
  }
  return {prepare};
})();
