// Read exactly one bounded noun phrase. Only the standalone reader may supply
// an omitted си. In a clause the same two words can belong to different roles.
window.inputNominal = (() => {
  'use strict';
  const labels = {
    "Приблизительно":"Approximately",
    "Указание на один предмет": "Singular demonstrative",
    "Указание на несколько предметов": "Plural demonstrative",
    "Множественное число уже выражено указательным словом.": "The demonstrative already marks the plural.",
    "Вопрос о месте в ряду": "Question about position in a sequence",
    "Нужно назвать порядковый номер.": "Give the ordinal number.",
    "Превосходная степень": "Superlative",
    "Группа сравнения": "Comparison group",
    "После превосходной степени «ин» задаёт группу сравнения. Уточните, кто в неё входит.": "After a superlative, «in» marks the comparison group. Clarify who belongs to it.",
    "Совместные владельцы": "Joint owners",
    "Оба владельца относятся к одному имени.": "Both owners apply to the same noun.",
    "Отдельный участник": "Separate participant",
    "Последнее местоимение стоит за пределами группы владельца. Для общего владения нужна рамка «тэ … эт».": "The last pronoun is outside the owner phrase. Joint ownership requires a te … et frame.",
    "Между двумя именами можно восстановить «си».": "The two nouns can be linked explicitly with si.",
    "Равноправные признаки": "Coordinated properties",
    "Перечисленные признаки относятся к главному имени.": "The listed properties describe the head noun."
  };

  function prepare(stock) {
    const {noun, integer, quantity} = window.inputNumbers;
    const readSingle = window.inputNumbers.prepare(stock);
    const seams = window.shortSeams.prepare(stock);
    // Conservative extension of NounLink to the current Atlas. Even if the
    // seam is clear, avoid relying on length alone (e.g. ну versus нуу).
    const profiles = new Map();
    for (const word of Object.keys(stock)) {
      const sound = seams.reduced(word);
      profiles.set(sound, profiles.has(sound) ? null : word);
    }
    const clear = w => profiles.get(seams.reduced(w)) === w;
    const person = w => ['Местоимения', 'Ясные формы'].includes(stock[w]?.group);
    const ownerNote = w => 'Владелец обозначен местоимением «' + w + '» (' + stock[w].d + ').';
    const referent = w => person(w) || noun(stock, w);
    const adjective = w => stock[w]?.group === 'Прилагательные';
    const highest = w => stock[w]?.op === 'долгота' && adjective(stock[w].base);
    const degree = w => ['ув','ов','нал'].includes(w);
    const numeric = w => stock[w]?.group === 'Числительные' ||
      stock[stock[w]?.base]?.group === 'Числительные';

    function parse(words, start, end, standalone) {
      if (!Array.isArray(words) || !Number.isInteger(start) || !Number.isInteger(end) ||
          start < 0 || start >= end || end > words.length || end - start > 4096) return null;
      for (let j = start; j < end; j++) {
        if (typeof words[j] !== 'string' || !Object.hasOwn(stock, words[j])) return null;
      }
      const parts = [], notes = [];
      let i = start;
      const at = () => i < end ? words[i] : undefined;
      const part = (name, length = 1) => {
        parts.push([name, i, i + length - 1]);
        i += length;
      };

      // PointedNoun and the counted construction have different number rules.
      const one = ['то','во'].includes(at()), many = ['том','вом'].includes(at());
      let counted = false, several = false;
      if (one || many) {
        part(one ? 'Указание на один предмет' : 'Указание на несколько предметов');
        if (many) notes.push('Множественное число уже выражено указательным словом.');
      } else if (standalone && (at() === 'ам' || at() === 'иам')) {
        counted = true;
        notes.push(at() === 'ам' ? 'Охват группы — все без исключения.' : 'Охват группы — хотя бы один. Возможно, все.');
        part('Количество');
      } else if (at()==='морэ') {
        counted = several = true;
        part('Количество');
      } else if (numeric(at()) || at()==='лэпо') {
        if (at()==='лэпо') part('Приблизительно');
        const numeral = i;
        while (numeric(at())) i++;
        if (numeral===i) return null;
        const prefix = words.slice(numeral,i);
        const count = quantity(prefix);
        if (!count) return null;
        for (const [label,a,b] of count.parts) parts.push([label,numeral+a,numeral+b]);
        notes.push(...count.notes,'После числа имя остаётся без «-ам».');
        if (prefix[0] === 'нэ' && prefix.length === 1)
          notes.push('Перед именем «нэ» также читается как «ни одного».');
        const n = integer(prefix);
        counted = true;
        several = !!n && n.digits !== '0' && n.digits !== '1';
      }

      // Each comparison consumes precisely one word of reference, preserving
      // the head after it in e.g. ув лик эн там ир.
      let joined = false;
      while (degree(at()) || adjective(at()) || highest(at())) {
        const marker = at();
        const top = highest(marker);
        if (degree(marker)) {
          part('Степень');
          if (!adjective(at())) return null;
        }
        part(top ? 'Превосходная степень' : 'Признак');
        if (marker === 'нал') {
          if (!referent(at())) return null;
          part('Ориентир сравнения');
          notes.push('При равенстве ориентир идёт сразу за признаком.');
        } else if ((degree(marker) && at() === 'эн') || (top && at() === 'ин')) {
          if (i + 1 >= end || !referent(words[i+1])) return null;
          part(top ? 'Группа сравнения' : 'Ориентир сравнения', 2);
          notes.push(top ? 'После превосходной степени «ин» задаёт группу сравнения. Уточните, кто в неё входит.'
            : '«Эн» вводит ориентир сравнения.');
        }
        if (at() === 'на') {
          part('Равноправные признаки');
          if (!degree(at()) && !highest(at()) && !adjective(at())) return null;
          joined = true;
        }
      }
      if (joined) notes.push('Перечисленные признаки относятся к главному имени.');

      const head = at(), name = noun(stock, head);
      if (!name || (name.plural && (one || counted))) return null;
      const plural = many || several || name.plural;
      part(i + 1 < end ? 'Что принадлежит' : name.plural ? 'Имя во множественном числе' : 'Имя');
      notes.push(...name.notes);

      // Read owners iteratively. A personal owner or joint frame closes the chain.
      let owners = 0;
      while (i < end) {
        owners++;
        if (stock[at()].op === 'сул-') {
          const owner = stock[at()].base;
          if (!person(owner) || i + 1 !== end) return null;
          notes.push('«' + at() + '» раскрывается как «си ' + owner + '».', ownerNote(owner));
          part('Владелец');
        } else if (at() !== 'си' || i + 1 >= end) {
          return null;
        } else if (words[i+1] === 'тэ') {
          if (i + 6 !== end || words[i+3] !== 'на' || words[i+5] !== 'эт') return null;
          const a = words[i+2], b = words[i+4];
          if (!referent(a) || !referent(b) || (stock[a].alias || a) === (stock[b].alias || b)) return null;
          part('Совместные владельцы', 6);
          notes.push('Оба владельца относятся к одному имени.');
          for (const w of [a,b]) {
            if (person(w)) notes.push(ownerNote(w));
            else notes.push(...noun(stock,w).notes);
          }
        } else {
          const owner = words[i+1];
          if (person(owner)) {
            if (i + 2 !== end) return null;
            notes.push(ownerNote(owner));
          } else {
            const holder = noun(stock, owner);
            if (!holder) return null;
            notes.push(...holder.notes);
          }
          part('Владелец', 2);
        }
      }
      if (owners > 1) notes.push('Читай цепочку справа налево. Каждый владелец относится к имени слева.');
      return {head, plural, parts, notes};
    }

    function group(words, start = 0, end = words?.length) {
      return parse(words, start, end, false);
    }

    function read(tokens) {
      if (!Array.isArray(tokens) || !tokens.length || tokens.at(-1)?.end > 4096 || tokens.some(t => !t || t.error)) return null;
      const end = tokens.length - Number(['.', '?'].includes(tokens.at(-1).raw));
      const body = tokens.slice(0,end);
      if (!body.length || body.some(t => t.source !== 'Атлас' || typeof t.word !== 'string' || !Object.hasOwn(stock,t.word))) return null;
      const words = body.map(t => t.word);
      const [x,y] = words;
      if (tokens.at(-1).raw === '?') {
        if (x !== 'ит' || y !== 'эмки' || end !== 3 || noun(stock,words[2])?.plural !== false) return null;
        const name = group(words,2,end);
        return {kind:'group', parts:[['Порядок',0,0],['Вопрос о месте в ряду',1,1],...name.parts],
          notes:['Нужно назвать порядковый номер.',...name.notes]};
      }
      const result = parse(words,0,end,true);
      if (result) return {kind:'group', parts:result.parts, notes:result.notes};
      // A trailing pronoun after на is a separate participant. The explicit
      // frame си тэ X на Y эт must already have been consumed above.
      if (end >= 4 && words[end-2] === 'на' && person(words[end-1])) {
        const left = group(words,0,end-2);
        if (!left || left.parts.at(-1)[0] !== 'Владелец') return null;
        const right = readSingle([body.at(-1)]);
        return {kind:'group',parts:[...left.parts,['Союз',end-2,end-2],['Отдельный участник',end-1,end-1]],
          notes:[...left.notes,...right.notes,
            'Последнее местоимение стоит за пределами группы владельца. Для общего владения нужна рамка «тэ … эт».']};
      }
      if (end !== 2 || x === y) return null;
      const first = noun(stock,x), second = noun(stock,y);
      if (!first || !second || !clear(x) || !clear(y) || !seams.nounLink(x,y)) return null;
      return {kind:'group',parts:[['Что принадлежит',0,0],['Владелец',1,1]],
        notes:['Между двумя именами можно восстановить «си».',...first.notes,...second.notes]};
    }

    // A comma alone does not turn a subject, time or clause into an address.
    // Share the sentence reader's five-word limit with the conversation reader.
    function address(words,start=0) {
      const comma=words.indexOf(',',start);
      if (comma<=start || comma-start>5) return 0;
      const w=words[start], d=stock[w];
      if (comma===start+1 && (['Местоимения','Ясные формы'].includes(d?.group) ||
          window.inputCheck.nickname(stock,w))) return 2;
      if (!(noun(stock,w) || d?.group==='Прилагательные' || d?.op==='долгота')) return 0;
      return group(words,start,comma) ? comma-start+1 : 0;
    }

    return {read, group, address};
  }
  return {prepare, labels};
})();
