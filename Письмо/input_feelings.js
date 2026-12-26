// EXPR-01/04, only when explicitly selected. Two present attitudes, each
// with its own strength. A full input never inherits a word from its neighbour.
window.inputFeelings = (() => {
  'use strict';
  const actions = new Set(['ки', 'роки', 'ру', 'но']);
  const clocks = new Set(['ло', 'лэ', 'лу']);
  const direct = who => who === 'и' || who === 'а';

  function prepare(stock) {
    const person = w => ['Местоимения', 'Ясные формы'].includes(stock[w]?.group);
    const canonical = w => stock[w]?.alias ?? w;

    return tokens => {
      if (!Array.isArray(tokens) || tokens.length < 10 || tokens.length > 27) return;
      const body = tokens.at(-1)?.raw === '.' ? tokens.slice(0, -1) : tokens;
      if (body.length > 26 || body.some(t => !t?.word || t.error || t.source !== 'Атлас')) return;
      const ws = body.map(t => t.word);
      const parts = [];
      let i = 0;
      function take(word, label) {
        if (ws[i] !== word) return false;
        parts.push([label, i, i]);
        i++;
        return true;
      }
      function subject() {
        const word = ws[i];
        if (!person(word)) return;
        take(word, 'Кто чувствует');
        return canonical(word);
      }
      function feeling(who, full) {
        const negative = full && take('ли', 'Отрицание чувства');
        const verb = ws[i];
        if (!(take('мэу', 'Надежда') || take('нэм', 'Страх'))) return;
        if (full && !take('лэ', 'Время чувства')) return;
        const label = verb === 'мэу' ? 'Сила надежды' : 'Сила страха';
        const level = take('ааму', label) ? 'ааму' : take('ооу', label) ? 'ооу' : '';
        return {who, negative, verb, label, level};
      }
      function thought(label) {
        const start = i;
        if (ws[i++] !== 'тэ' || !person(ws[i])) return;
        const actor = canonical(ws[i++]);
        const negative = ws[i] === 'ли';
        if (negative) i++;
        const verb = ws[i++], time = ws[i++];
        if (!actions.has(verb) || !clocks.has(time) || ws[i++] !== 'эт') return;
        parts.push([label, start, i - 1]);
        return {actor, negative, verb, time};
      }
      function fullFeeling() {
        const who = subject();
        if (!who) return;
        const f = feeling(who, true);
        if (!f) return;
        f.target = thought(f.verb === 'мэу' ? 'Содержание надежды' : 'Содержание страха');
        return f.target ? f : undefined;
      }

      let left, right;
      const full = take('лэлэ', 'Общий момент');
      if (full) {
        left = fullFeeling();
        if (!left || !take('на', 'Связь')) return;
        right = fullFeeling();
        if (!right) return;
      } else {
        const who = subject();
        if (!who || !(take('лэ', 'Общий момент') || take('лэлэ', 'Общий момент'))) return;
        left = feeling(who, false);
        if (!left || !take('на', 'Связь')) return;
        right = feeling(who, false);
        if (!right) return;
        const shared = thought('Общее содержание');
        if (!shared) return;
        left.target = right.target = shared;
      }
      if (i !== ws.length || left.verb === right.verb) return;

      const a = left.target, b = right.target;
      const same = a.actor === b.actor && a.negative === b.negative &&
        a.verb === b.verb && a.time === b.time;
      const negated = left.negative || right.negative;
      const notes = [
        'Эксперимент EXPR. ' + (negated ? 'Обе части относятся к одному моменту.' :
          'У двух чувств есть общий момент.') + ' Одного союза «на» для этого недостаточно.'
      ];
      for (const f of [left, right]) {
        const strong = f.level === 'ааму';
        if (!f.negative) {
          notes.push(f.label + ' — ' + (!f.level ? 'не указана' : strong ? 'высокая' : 'слабая') + '.');
          continue;
        }
        const denial = '«Ли» перед «' + f.verb + '» отрицает ';
        if (!f.level) {
          notes.push(denial + 'это чувство по отношению к описанному событию. Степень не указана.');
          continue;
        }
        const phrase = f.verb === 'мэу' ? (strong ? 'сильная' : 'слабая') + ' надежда' :
          (strong ? 'сильный' : 'слабый') + ' страх';
        notes.push(denial + 'сочетание «' + phrase + '» для этого события. Реальная сила неизвестна.');
      }
      const frame = event => ['тэ', event.actor, event.negative && 'ли', event.verb, event.time, 'эт'];
      const head = f => [f.verb, f.level];
      const clause = f => [f.who, f.verb, 'лэ', f.level, ...frame(f.target)];
      const line = words => words.filter(Boolean).join(' ');
      if (!full) {
        notes.push('Одно содержание для обоих чувств. Ранний показатель времени относится к чувствам.',
          'Полная запись с обычными местоимениями — ' + line(['лэлэ', ...clause(left), 'на', ...clause(right)]) + '.');
      } else if (!same) {
        notes.push('Содержание различается. Сохрани обе рамки.');
      } else if (negated) {
        notes.push('В краткой записи потеряется отрицание перед чувством. Сохрани обе рамки.');
      } else if (left.who !== right.who) {
        notes.push('Чувства относятся к разным участникам. Сохрани обе рамки.');
      } else if (!direct(left.who) || !direct(a.actor)) {
        notes.push('Одинаковые местоимения могут указывать на разных людей. Сохрани обе рамки.');
      } else {
        // ExpressionMixture.compact? assumes the same I/you in one uninterrupted turn.
        notes.push('Одно содержание для обоих чувств. Если «и» и «а» сохраняют свои роли, рамку можно сказать один раз.',
          'Краткая запись в разговоре вдвоём — ' +
          line([left.who, 'лэ', ...head(left), 'на', ...head(right), ...frame(a)]) + '.');
      }
      if (a.negative || b.negative)
        notes.push('«Ли» внутри «тэ … эт» отрицает действие в этой рамке. Само чувство этим не отрицается.');
      notes.push('Время внутри «тэ … эт» относится к событию. Состоялось ли оно, фраза не сообщает.');
      return {kind:'statement', parts, notes};
    };
  }
  return {prepare};
})();
