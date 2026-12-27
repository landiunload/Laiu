// Read a written condition without guessing a previous question. A frame's
// closing particle can carry time, so locate it before reading its children.
window.inputCondition = (() => {
  'use strict';
  const labels = {
    "Условие желания":"Condition on a wish",
    "Кто принимает решение":"Who decides",
    "Желание собеседника":"The listener’s wish",
    "Исполнитель главной части":"Subject of the main clause",
    "Исполнитель внутри рамки":"Subject inside the frame",
    "Начало группы действий":"Start of action group",
    "Конец группы действий":"End of action group",
    "Общее время группы":"Group tense",
    "Все действия":"All actions",
    "Хотя бы один вариант":"At least one option",
    "Ровно один вариант":"Exactly one option",
    "Отрицание при глаголе":"Negation of this verb",
    "Повторный случай":"Another occurrence",
    "Фаза действия":"Phase of the action",
    "Модальный глагол":"Modal verb",
    "Действие в прошлом":"Past action",
    "Действие в настоящем":"Present action",
    "Действие в будущем":"Future action",
    "Время этого глагола":"Tense of this verb",
    "Продолжение того же действия":"Continuation of the same action",
    "Завершение с результатом":"Completion with a result",
    "Предмет действия":"Object of the action",
    "Откуда":"Source",
    "Куда":"Destination",
    "Кому передают":"Recipient",
    "Место действия":"Location of the action",
    "Длительность":"Duration",
    "Когда происходит действие":"When the action occurs",
    "Подтверждение с условием":"Conditional confirmation",
    "Отрицание с условием":"Conditional denial",
    "Благодарность":"Thanks",
    "Здесь только условие. Нужна главная часть, чтобы узнать, что произойдёт при этом условии.":"This is only a condition. The main clause would say what happens if it holds.",
    "После «ми» действие не названо. Для понимания нужно одно ясное предложение из разговора.":"No action follows mi. The conversation needs to supply one clear proposal.",
    "Желание охватывает всё предложение до запятой.":"The wish covers the entire proposal before the comma.",
    "«Ла» подтверждает всё сказанное в предыдущем вопросе, включая возможное отрицание.":"La confirms the whole proposition in the previous question, including any negation.",
    "«Ли» отвергает всё высказывание из предыдущего вопроса. Если в нём было отрицание, ответ может означать согласие на действие.":"Li denies the entire proposition in the previous question. If it was negative, the reply may accept the action.",
    "Условие называет действие собеседника.":"The condition names the listener’s own action.",
    "Без подлежащего рамка сохраняет исполнителя внешней части.":"A frame with no subject keeps the actor of the enclosing clause.",
    "Явное подлежащее начинает свою часть с собственным временем, даже если исполнитель тот же.":"An explicit subject starts a clause with its own tense, even when the actor is unchanged.",
    "Время после «эт» действует внутри этой группы. У каждого глагола может быть своё время.":"A tense after et applies inside that group. Each verb can specify its own tense.",
    "Время при одном действии не меняет время соседних действий.":"A tense on one action does not change the tense of adjacent actions.",
    "«Ролу» указывает на новый случай. Повтор глагола показывает продолжение.":"Rolu marks another occurrence. A repeated verb marks continuation.",
    "Попытка не гарантирует, что действие удалось.":"An attempt does not guarantee success.",
    "Если «ро лу ро» может прозвучать как «ролу ро», выделите продолжение рамкой «тэ ро лу ро эт».":"If ro lu ro could sound like rolu ro, mark the continuing action with the frame te ro lu ro et."
  };

  const times = {ло:'Действие в прошлом', лэ:'Действие в настоящем', лу:'Действие в будущем'};
  const moments = {лоло:'ло', лэлэ:'лэ', лулу:'лу'};
  const links = {на:'Все действия', эу:'Хотя бы один вариант', эла:'Ровно один вариант'};
  const modals = new Set(['ми','мэру','лип','тал','тил']);
  const motion = new Set(['ки','ру','роки']);
  const transfer = new Set(['кэ','му']);
  const binding = new Set(['пи','би','бис','ко','мил','та']);
  const plural = new Set(['ии','ила','инэ','аа','уу','оо','ээ']);
  const objects = new Set([...binding,...transfer,'ву','нум','сум','ро','тим','мэло','рэл','нэм']);
  const required = new Set([...transfer,'сум','бис']);

  function prepare(stock) {
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w].group);
    const canonical = w => stock[w]?.alias || w;
    const noun = w => stock[w]?.group === 'Существительные' ||
      ['-ам','-ур','-ас','-ив','-ум','-ри','-ал'].includes(stock[w]?.op);
    const adjective = w => stock[w]?.group === 'Прилагательные';

    return function read(tokens) {
      if (!Array.isArray(tokens) || tokens.length < 3 || tokens.length > 192 ||
          tokens.some(t => !t || t.error || typeof t.raw !== 'string' ||
            (t.word ? t.word !== t.raw.toLowerCase() || t.source !== 'Атлас' ||
              !Object.hasOwn(stock,t.word) || stock[t.word].lexicalOnly : ![',','.'].includes(t.raw))))
        return null;
      const ws = tokens.map(t => t.word || t.raw);
      if (ws.at(-1) === '.') ws.pop();
      const at = ws.indexOf('им');
      if (at < 0 && (!person(ws[0]) || !modals.has(ws.find(w => stock[w]?.group === 'Глаголы'))))
        return null;
      const ends = new Map(), stack = [];
      for (const [i,w] of ws.entries()) {
        if (w === 'тэ') stack.push(i);
        if (w === 'эт') {
          if (!stack.length) return null;
          ends.set(stack.pop(),i);
        }
      }
      if (stack.length) return null;

      const parts = [], notes = new Set();
      let pos = 0;
      const peek = () => ws[pos];
      const take = label => {
        parts.push([label,pos,pos]);
        return ws[pos++];
      };
      const eat = (word,label) => peek() === word && take(label);

      function participant(label, actor, verb) {
        const first = pos;
        if (verb && peek() === 'ас') ++pos;
        const bound = binding.has(verb) && (peek() === 'сии' || (peek() === 'наа' && plural.has(actor)));
        if (person(peek())) {
          if (verb && ['и','а'].includes(actor) && canonical(peek()) === actor) return false;
        } else if (!bound) {
          while (adjective(peek())) ++pos;
          if (!noun(peek())) return false;
        }
        parts.push([label,first,pos++]);
        return true;
      }

      function complements(actor, verb) {
        const direct = peek() === 'ас' || noun(peek()) || adjective(peek()) || person(peek()) ||
          ['сии','наа'].includes(peek());
        if (direct && (!objects.has(verb) || !participant('Предмет действия',actor,verb))) return false;
        if (!direct && required.has(verb)) return false;
        if (motion.has(verb) || transfer.has(verb)) {
          if (eat('эн','Откуда') && !participant('Откуда')) return false;
          const goal = motion.has(verb) ? 'Куда' : 'Кому передают';
          if (eat('куа',goal) && !participant(goal)) return false;
        }
        if (eat('ин','Место действия') && !participant('Место действия')) return false;
        eat('луви','Длительность');
        return true;
      }

      // Each frame has one connector at its own level. Nested frames are
      // independent, including nested exclusive choices.
      function frame(actor, fallback, inner, controller) {
        const end = ends.get(pos);
        if (end === undefined) return false;
        take('Начало группы действий');
        if (person(peek())) {
          if (controller && !['ми','мэру'].includes(controller)) return false;
          actor = canonical(take('Исполнитель внутри рамки'));
          fallback = 'лэ';
          notes.add('Явное подлежащее начинает свою часть с собственным временем, даже если исполнитель тот же.');
        } else {
          notes.add('Без подлежащего рамка сохраняет исполнителя внешней части.');
        }
        const suffix = inner && Object.hasOwn(times,ws[end+1]) && ws[end+1];
        const time = suffix || fallback;
        let connector;
        for (;;) {
          if (peek() === 'тэ' ? !frame(actor,time,true) : !action(actor,time,'inside')) return false;
          if (pos === end) break;
          if (!Object.hasOwn(links,peek()) || (connector && connector !== peek())) return false;
          connector = take(links[peek()]);
        }
        take('Конец группы действий');
        if (suffix) {
          take('Общее время группы');
          notes.add('Время после «эт» действует внутри этой группы. У каждого глагола может быть своё время.');
        }
        if (connector) notes.add('Время при одном действии не меняет время соседних действий.');
        return true;
      }

      function action(actor, fallback, mode) {
        while (peek() === 'ли') take('Отрицание при глаголе');
        const again = eat('ролу','Повторный случай');
        if (['тиа','нэо'].includes(peek())) take('Фаза действия');
        const verb = peek();
        if (stock[verb]?.group !== 'Глаголы') return false;
        const index = parts.length;
        take('Модальный глагол');
        const stated = Object.hasOwn(times,peek()) && take('Время этого глагола');
        const continuing = eat(verb,'Продолжение того же действия');
        if (!continuing) eat('ка','Завершение с результатом');
        if (again || continuing) notes.add('«Ролу» указывает на новый случай. Повтор глагола показывает продолжение.');
        if (continuing && verb === 'ро' && stated === 'лу' && mode === 'dependent')
          notes.add('Если «ро лу ро» может прозвучать как «ролу ро», выделите продолжение рамкой «тэ ро лу ро эт».');
        const time = stated || fallback;
        if (modals.has(verb) && !(mode === 'inside' && verb === 'ми')) {
          if (mode === 'dependent') return false;
          if (verb === 'мэру') notes.add('Попытка не гарантирует, что действие удалось.');
          if (peek() === 'тэ') return frame(actor,time,false,verb);
          if (verb === 'ми' && continuing) return true;
          return action(actor,time,'dependent');
        }
        if (!objects.has(verb) && !motion.has(verb) && !['но','ми'].includes(verb)) return false;
        if (!complements(actor,verb)) return false;
        const fixed = Object.hasOwn(moments,peek()) && moments[take('Когда происходит действие')];
        if (fixed && stated && fixed !== stated) return false;
        parts[index][0] = times[fixed || time];
        return true;
      }

      function main(end) {
        if (!person(peek())) return false;
        const actor = canonical(take('Исполнитель главной части'));
        return action(actor,'лэ','main') && pos === end;
      }

      function condition(end, proposal) {
        if (!eat('им','Условие желания') || !person(peek())) return false;
        const actor = canonical(take('Кто принимает решение'));
        if (!['а','аа','ааа'].includes(actor) || !eat('ми','Желание собеседника')) return false;
        if (pos === end) {
          notes.add(proposal ? 'Желание охватывает всё предложение до запятой.'
            : 'После «ми» действие не названо. Для понимания нужно одно ясное предложение из разговора.');
          return true;
        }
        if (peek() === 'тэ') return frame(actor,'лэ',false,'ми') && pos === end;
        notes.add('Условие называет действие собеседника.');
        return action(actor,'лэ','dependent') && pos === end;
      }

      let kind = 'statement';
      if (at < 0) {
        if (!main(ws.length)) return null;
      } else if (at === 0) {
        const comma = ws.indexOf(',');
        if (comma < 0) {
          if (!condition(ws.length,false)) return null;
          kind = 'group';
          notes.add('Здесь только условие. Нужна главная часть, чтобы узнать, что произойдёт при этом условии.');
        } else {
          if (comma === 3 || !condition(comma,false)) return null;
          ++pos;
          if (!main(ws.length)) return null;
        }
      } else {
        if (ws[at-1] !== ',') return null;
        if (['ла','ли'].includes(peek())) {
          kind = 'answer';
          const confirm = peek() === 'ла';
          take(confirm ? 'Подтверждение с условием' : 'Отрицание с условием');
          if (ws[pos] === ',' && ws[pos+1] === 'малу') {
            ++pos;
            take('Благодарность');
          }
          if (pos !== at-1) return null;
          notes.add(confirm ? '«Ла» подтверждает всё сказанное в предыдущем вопросе, включая возможное отрицание.'
            : '«Ли» отвергает всё высказывание из предыдущего вопроса. Если в нём было отрицание, ответ может означать согласие на действие.');
        } else if (!main(at-1)) return null;
        ++pos;
        if (!condition(ws.length,kind === 'statement')) return null;
      }
      return {parts,kind,notes:[...notes]};
    };
  }
  return {prepare,labels};
})();
