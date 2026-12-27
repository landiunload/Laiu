// Optional learner's reader for one statement. Call inputLinks.prepare(stock)
// on inputCheck tokens. Spans include both ends, count the original commas
// and never contain inferred words. No prior turn or default speaker.
window.inputLinks = (() => {
  'use strict';
  const times = new Set(['ло','лэ','лу']);
  const motion = new Set(['ки','ру','роки']);
  const objects = new Set(['та','пи','нум','ву','сум']);
  const places = new Set(['тив','ти','там']);
  const directions = new Set(['куа','ин','эн']);
  const otherNouns = new Set(['савак','тусар','пэкат']); // Morphology.nouns, grouped by register

  // @study
  function prepare(stock, pairOnly = false) {
  // @end
  // @core function prepare(stock) {
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w].group);
    const noun = w => stock[w]?.group === 'Существительные' || otherNouns.has(w);

    // Both эли and ли эли end in the same word. A missing or broken
    // seam module disables only this contraction, never the full reading.
    function afterEli(word) {
      try { return window.shortSeams?.prepare(stock)?.afterEli?.(word) === true; }
      catch { return false; }
    }

    // Syntax.Phrase for the source/stance frame. Elsewhere also a small
    // subset of EmotionalContent.simple. Accept a complete, canonical tail.
    function action(ws, travelOnly = false) {
      if (!person(ws[0])) return false;
      let i = 1;
      if (ws[i] === 'ли') i++;
      if (ws[i] === 'тиа' || ws[i] === 'нэо') i++;
      const v = ws[i++];
      if (times.has(ws[i])) i++;
      if (ws[i] === 'ка') i++;
      if (motion.has(v)) return i === ws.length ||
        (i + 2 === ws.length && directions.has(ws[i]) && places.has(ws[i+1]));
      if (travelOnly) return false;
      if (v === 'но') return i === ws.length;
      return objects.has(v) && (i === ws.length && v !== 'сум' ||
        i + 1 === ws.length && noun(ws[i]));
    }

    // @study
    // MAY. The explicit frame quantifies over a single possible course
    // of events. Repeating эли gives the two events separate scopes.
    if (pairOnly) return tokens => {
      if (!tokens?.length || tokens.length > 21) return;
      const end = tokens.length - Number(tokens.at(-1).raw === '.');
      const body = tokens.slice(0,end);
      if (body.some(t => t.error || t.source !== 'Атлас' || !t.word)) return;
      const ws = body.map(t => t.word);
      if (ws[0] !== 'эли') return;
      const joint = ws[1] === 'тэ';
      const join = ws.indexOf('на');
      if (join < 0 || (joint ? ws.at(-1) !== 'эт' : ws[join+1] !== 'эли')) return;
      const first = joint ? 2 : 1, second = join + (joint ? 1 : 2);
      const stop = end - Number(joint);
      if (!action(ws.slice(first, join), true) || !action(ws.slice(second, stop), true)) return;
      const parts = [[joint ? 'Общая возможность' : 'Возможность',0,first-1],
        ['Первое событие',first,join-1],['Связь',join,join]];
      if (!joint) parts.push(['Возможность',join+1,join+1]);
      parts.push(['Второе событие',second,stop-1]);
      if (joint) parts.push(['Конец рамки',stop,stop]);
      const notes = joint
        ? ['Есть хотя бы один вариант, в котором верны обе части, включая все отрицания.',
          'Одна рамка не означает, что события одновременны.']
        : ['Обе части возможны по отдельности. Могут ли они оказаться верны вместе, не сказано.'];
      return {kind:'statement',parts,notes};
    };

    // @end
    function sky(ws) {
      const i = times.has(ws[2]) ? 3 : 2;
      return ['ар','ну'].includes(ws[0]) && ws[1] === 'ри' &&
        ws.length === i+1 && ['боу','ниу'].includes(ws[i]);
    }

    return tokens => {
      const end = tokens.length - Number(tokens.at(-1)?.raw === '.');
      const list = tokens.slice(0, end);
      if (!end || list.some(t => t.error || (t.word
        ? t.source !== 'Атлас' || !Object.hasOwn(stock, t.word) : t.raw !== ','))) return;
      const ws = list.map(t => t.word || ',');
      const head = ws[0];
      const parts = [], notes = [];
      const result = {kind:'statement', parts, notes};

      // Stance is attached to the following complete proposition, never
      // to the named source, and never to the antecedent of a conditional.
      function stance(i) {
        const denied = ws[i] === 'ли';
        const j = i + Number(denied);
        if (ws[j] !== 'эли') return i;
        parts.push([denied ? 'Невозможность' : 'Возможность', i, j]);
        notes.push(denied
          ? '«Ли» перед «эли» исключает возможность того, что сказано дальше.'
          : '«Эли» допускает то, что сказано дальше. О самом факте здесь не судят.');
        return j + 1;
      }

      if (head === 'мэн' || head === 'эли' || head === 'ли') {
        const named = head === 'мэн';
        if (named) {
          if (!person(ws[1]) || ws[2] !== ',') return;
          parts.push(['Источник сведений',0,1]);
          notes.push('Всё после запятой передано со слов «' + ws[1] + '». Это само по себе не подтверждает событие.');
        }
        const start = stance(named ? 3 : 0);
        const body = ws.slice(start);
        if (!start || !action(body, true)) return;
        const negative = body[1] === 'ли';
        parts.push([negative ? 'Отрицание события' : 'Событие', start, end-1]);
        if (negative) {
          const scope = body[2] === 'тиа' ? 'начало действия' :
            body[2] === 'нэо' ? 'прекращение действия' : 'само действие';
          notes.push('«Ли» после «' + body[0] + '» отрицает ' + scope + '.');
        }
        if (negative && ws[named ? 3 : 0] === 'эли')
          notes.push('Возможно ли событие без этого «ли», здесь не сказано.');
        return result;
      }

      if (head === 'им' || head === 'ним' || head === 'луа') {
        const comma = ws.indexOf(',');
        if (comma < 2) return;
        const left = ws.slice(1, comma);
        const when = head === 'луа';
        const skyTime = when && sky(left);
        if (!skyTime && !action(left)) return;
        const label = when ? 'Когда' : head === 'им' ? 'Открытое условие' : 'Если бы';
        parts.push([label,0,comma-1]);
        notes.push(when ? '«Луа» отвечает на вопрос «когда?». Эта связь сама по себе не указывает причину.'
          : head === 'им' ? '«Им» оставляет открытым вопрос, выполнено ли условие.'
          : 'С «ним» говорящий считает условие невыполненным и представляет, что было бы иначе.');
        const start = when ? comma + 1 : stance(comma + 1);
        const tail = ws.slice(start);
        if (start > comma + 1) notes.push('Оценка возможности относится только к следствию.');
        if (!person(tail[0])) {
          // Inherit only the explicit subject of the first clause.
          // No addressee is supplied, even for an apparent question.
          if (skyTime || !tail.length || (start > comma + 1 && !afterEli(tail[0]))) return;
          tail.unshift(left[0]);
          notes.push('После запятой действует тот же участник «' + left[0] + '».');
        }
        if (!action(tail)) return;
        parts.push([when ? 'Основное сообщение' : 'Следствие', start, end-1]);
        return result;
      }

      const join = ws.findIndex(w => w === 'риа' || w === 'каи');
      if (join < 2) return;
      const cause = ws[join] === 'риа';
      const stop = join - Number(cause && ws[join-1] === ',');
      if (!action(ws.slice(0, stop))) return;
      const tail = ws.slice(join + 1);
      if (!cause && !person(tail[0])) {
        tail.unshift(head);
        notes.push('После «каи» действие относится к тому же участнику «' + head + '».');
      }
      if (!action(tail)) return;
      parts.push(['Основное сообщение',0,stop-1], [cause ? 'Причина' : 'Цель',join,end-1]);
      notes.push(cause
        ? 'Часть после «риа» объясняет первую. Каждое «ли» действует только в своей части.'
        : 'Часть после «каи» отвечает на вопрос «зачем?». Достигнута ли цель, неизвестно.');
      return result;
    };
  }
  // @study
  return {prepare, prepareMay:stock => prepare(stock,true)};
  // @end
  // @core return {prepare};
})();
