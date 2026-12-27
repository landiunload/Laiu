// Standalone numbers and noun groups, plus two contrasting positions of a
// count with пи. This reader does not infer a subject or a missing predicate.
window.inputNumbers = (() => {
  'use strict';
  const fields = new Map();
  const digits = ['кати','кити','коти','оти','ото','уки','ики','оки','ати'];
  const ranks = ['', 'м', 'ми', 'к', 'ки', 'л', 'ли'];
  digits.forEach((root, i) => ranks.forEach((suffix, rank) =>
    fields.set(root + suffix, {rank, value:(i + 1) * 10 ** rank})));

  // Only a single seven-digit block ever becomes a JS number. Preserve every
  // following block, including zeroes, by concatenating its padded digits.
  function integer(words) {
    if (!words.length) return;
    let digits = '', start = 0;
    const terms = [];
    for (let i = 0; i <= words.length; i++) {
      if (i < words.length && words[i] !== 'па') continue;
      if (i === start) return;
      let block = 0, before = ranks.length;
      if (i === start + 1 && words[start] === 'нэ') {
        if (start === 0 && i < words.length) return;
      } else {
        for (let j = start; j < i; j++) {
          const field = fields.get(words[j]);
          if (!field || field.rank >= before) return;
          before = field.rank;
          block += field.value;
          terms.push(field.value);
        }
      }
      digits += start ? String(block).padStart(7, '0') : String(block);
      start = i + 1;
    }
    const note = digits.length > 7
      ? '«Па» разделяет блоки по семь разрядов. Блок «нэ» сохраняет семь нулей.'
      : terms.length > 1 ? terms.join(' + ') + ' = ' + digits + '.' : '';
    return {digits, note};
  }

  function quantity(words) {
    const end = words.length - 1;
    const parts = [], notes = [];
    const put = (label, start, stop, n) => {
      parts.push([label + ' · ' + n.digits, start, stop]);
      if (n.note) notes.push(n.note);
    };
    const slash = words.indexOf('тэл');
    if (slash >= 0) {
      const top = integer(words.slice(0, slash)), bottom = integer(words.slice(slash + 1));
      if (!top || !bottom || bottom.digits === '0') return;
      put('Числитель', 0, slash - 1, top);
      parts.push(['Черта дроби', slash, slash]);
      put('Знаменатель', slash + 1, end, bottom);
      notes.unshift('Доля ' + top.digits + '/' + bottom.digits +
        '. После «тэл» указано, на сколько равных частей разделено целое.');
    } else if (words[0] === 'ит') {
      const n = integer(words.slice(1));
      if (!n || n.digits === '0') return;
      parts.push(['Порядок', 0, 0]);
      put('Номер', 1, end, n);
      notes.push('«Ит» перед всем числом указывает место в ряду. Первое место имеет номер 1.');
    } else {
      const n = integer(words);
      if (!n) return;
      put('Количество', 0, end, n);
    }
    return {kind:'group', parts, notes};
  }

  const roles = new Map([
    ['-ур', 'деятель'], ['-ас', 'средство'], ['-ив', 'место'],
    ['-ри', 'процесс'], ['-ум', 'результат'], ['-эвэ', 'роль или занятие'], ['-ал', 'свойство']
  ]);
  const times = new Map([['ло','Прошлое'], ['лэ','Настоящее'], ['лу','Будущее']]);

  function noun(stock, w) {
    const plural = stock[w]?.op === '-ам';
    const stem = plural ? stock[w].base : w;
    const d = stock[stem];
    if (!d || (d.group !== 'Существительные' && !['савак','тусар','пэкат'].includes(stem) && !roles.has(d.op))) return;
    const notes = [];
    if (roles.has(d.op)) {
      notes.push('«' + d.base + '» — основа. Значение суффикса «' + d.op + '» — «' + roles.get(d.op) + '».');
      if (d.op === '-ур') notes.push('У деятеля может быть любой пол.');
    }
    if (plural) notes.push('«-ам» после «' + stem + '» обозначает множественное число.');
    return {plural, notes};
  }

  function prepare(stock) {
    const roots = new Set(Object.values(stock).filter(d => d.op === '-ун').map(d => d.base));
    const person = w => ['Местоимения','Ясные формы'].includes(stock[w]?.group);
    const adjective = w => stock[w]?.group === 'Прилагательные';
    const group = () => ({kind:'group', parts:[], notes:[]});

    // Possessives.parseGroup permits a chain of base nouns, with at most
    // one personal owner at its right edge. Each owner refers to its left neighbour.
    function ownership(words) {
      if (!roots.has(words[0])) return;
      const result = group();
      result.parts.push(['Что принадлежит', 0, 0]);
      let i = 1;
      while (i < words.length) {
        const first = i;
        let owner;
        if (words[i] === 'си') {
          owner = words[++i];
          if (!roots.has(owner) && !person(owner)) return;
        } else if (stock[words[i]]?.op === 'сул-') {
          owner = stock[words[i]].base;
          if (!person(owner)) return;
          result.notes.push('«' + words[i] + '» раскрывается как «си ' + owner + '».');
        } else return;
        if (person(owner)) {
          if (i !== words.length - 1) return;
          result.notes.push('Владелец обозначен местоимением «' + owner + '» (' + stock[owner].d + ').');
        }
        result.parts.push(['Владелец', first, i]);
        i++;
      }
      if (result.parts.length > 2) result.notes.push('Читай цепочку справа налево. Каждый владелец относится к имени слева.');
      return result;
    }

    function nominal(words) {
      const end = words.length - 1;
      const name = noun(stock, words[end]);
      if (!name) return;
      let start = end;
      while (start && adjective(words[start - 1])) start--;
      if (start && name.plural) return;
      const result = start ? quantity(words.slice(0, start)) : group();
      if (!result) return;
      if (start) {
        result.notes.push('После числа имя остаётся без «-ам».');
        if (start === 1 && words[0] === 'нэ')
          result.notes.push('Перед именем «нэ» также читается как «ни одного».');
      }
      for (let i = start; i < end; i++) result.parts.push(['Признак', i, i]);
      result.parts.push([name.plural ? 'Имя во множественном числе' : 'Имя', end, end]);
      result.notes.push(...name.notes);
      return result;
    }

    function occurrences(words) {
      const last = stock[words.at(-1)];
      if (last?.op !== '-вэ') return;
      return integer([...words.slice(0, -1), last.base]);
    }

    function seeing(words) {
      const at = words.indexOf('пи');
      const end = words.length - 1;
      if (at < 1 || at >= end) return;
      const name = noun(stock, words[end]);
      if (!name || name.plural) return;
      const parts = [['Кто видит', 0, 0]], notes = [];
      let i = at + 1;
      const predicate = [['Действие', at, at]];
      if (times.has(words[i])) {
        predicate.push([times.get(words[i]), i, i]);
        i++;
      }
      if (words[i] === 'ка') {
        predicate.push(['Результат', i, i]);
        i++;
      }
      if (at > 1) {
        const n = occurrences(words.slice(1, at));
        if (!n || i !== end) return;
        parts.push(['Число случаев · ' + n.digits, 1, at - 1], ...predicate);
        notes.push('«-вэ» на последнем слове числа указывает, сколько раз совершается действие.');
        if (n.digits !== '0' && n.digits !== '1')
          notes.push('Можно несколько раз увидеть один и тот же предмет.');
      } else {
        const n = integer(words.slice(i, end));
        // A bare нэ in object position belongs to the existing quantifier reader.
        if (!n || n.digits === '0') return;
        parts.push(...predicate, ['Число предметов · ' + n.digits, i, end - 1]);
        notes.push('Число перед именем относится к предметам. Число случаев действия здесь не указано.');
      }
      parts.push(['Объект', end, end]);
      return {kind:'statement', parts, notes:[...notes, ...name.notes]};
    }

    return tokens => {
      if (!Array.isArray(tokens) || !tokens.length || tokens.at(-1)?.end > 4096) return;
      const body = tokens.at(-1)?.raw === '.' ? tokens.slice(0, -1) : tokens;
      if (!body.length || body.some(t => !t?.word || t.error || t.source !== 'Атлас')) return;
      const words = body.map(t => t.word);
      const first = words[0];
      if (person(first)) {
        if (words.length > 1) return seeing(words);
        const d = stock[first];
        const note = d.alias ? 'Ясная запись местоимения «' + d.alias + '» (' + d.d + ').'
          : '«' + first + '» означает «' + d.d + '».';
        return {kind:'group', parts:[['Местоимение', 0, 0]], notes:[note]};
      }
      if (words.length > 1 && roots.has(first)) return ownership(words);
      const count = occurrences(words);
      if (count) return {kind:'group', parts:[['Число случаев · ' + count.digits, 0, words.length - 1]],
        notes:['«-вэ» указывает число повторений. Действие здесь не названо.']};
      return nominal(words) || quantity(words);
    };
  }
  return {prepare, integer, quantity, noun};
})();
