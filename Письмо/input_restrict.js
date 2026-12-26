// RESTR-01. Called only by the optional experiment reader. Require both
// sides of the reported message, never infer an omitted closing эт.
window.inputRestrict = (() => {
  'use strict';
  const times = new Set(['ло','лэ','лу']);
  function prepare(stock) {
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w].group);
    return tokens => {
      const end = tokens.length - Number(tokens.at(-1)?.raw === '.');
      if (end < 10 || end > 12 || tokens.some(t => t.error)) return;
      const body = tokens.slice(0,end);
      if (body.some(t => t.source !== 'Атлас' || !stock[t.word])) return;
      const words = body.map(t => t.word);
      let i = 0;
      const parts = [];
      function part(label, size = 1) {
        parts.push([label, i, i+size-1]);
        i += size;
      }
      if (!person(words[i]) || words[i+1] !== 'мит') return;
      part('Кто говорит');
      part('Глагол речи');
      if (times.has(words[i])) part('Время речи');
      if (words[i] !== 'тэ' || !person(words[i+1]) || words[i+2] !== 'му') return;
      part('Начало сообщения');
      part('Кто даёт');
      part('Передача');
      if (times.has(words[i])) part('Время передачи');
      if (!['ил','вус'].includes(words[i]) || words[i+1] !== 'куа' || !person(words[i+2])) return;
      part('Что дают');
      part('Кому', 2);
      if (i+2 !== end) return;
      let scope;
      if (words[i] === 'бу' && words[i+1] === 'эт') {
        part('Только получатель');
        part('Конец сообщения');
        scope = '«Бу» перед «эт» ограничивает получателя. По словам говорящего, других получателей в обсуждаемом круге нет.';
      } else if (words[i] === 'эт' && words[i+1] === 'бу') {
        part('Конец сообщения');
        part('Только сообщение');
        scope = '«Бу» после «эт» ограничивает сообщение. Из обсуждаемых сообщений передано только это. Про других получателей ничего не сказано.';
      } else return;
      return {kind:'statement', parts, notes:[scope, 'Это пересказ. Он сам по себе не подтверждает передачу.']};
    };
  }
  return {prepare};
})();
