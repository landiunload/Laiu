// Word lookup and a few local rules. No spelling rewrite or whole-sentence parser.
window.inputCheck = (() => {
  'use strict';
  const alphabet = 'иуаоэлртксбпнвм';
  const valid = /^[аиоуэпбтквсмнрл]+$/u;
  const unsafe = /[\p{Cf}\p{Cs}\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f-\u009f]/u;
  const maxInput = 4096;
  // @study
  const maxFile = 1024 * 1024;
  // @end
  const reduce = s => s.replace(/(.)\1+/gu, '$1');

  // Undo the connecting л only after a vowel. A real stem ending in л
  // must be checked as well. Never let a derivation replace a dictionary word.
  function nickname(stock, form) {
    if (!form?.endsWith('ун')) return;
    if (stock[form]) return stock[form].op === '-ун' ? stock[form].base : undefined;
    const stem = form.slice(0,-2);
    const singular = w => stock[w]?.group === 'Существительные' ||
      (stock[w] && window.inputNumbers?.noun(stock,w)?.plural === false);
    const direct = /[пбтквсмнрл]$/u.test(stem) && singular(stem);
    const linked = /[аиоуэ]л$/u.test(stem) && singular(stem.slice(0,-1));
    if (direct && !linked) return stem;
    if (linked && !direct) return stem.slice(0,-1);
  }

  function refusal(s) {
    if (!valid.test(s)) {
      if (/^\d+$/u.test(s)) return 'Здесь число. Для проверки запишите его словами.';
      if (/[a-z]/iu.test(s)) return 'Вне вставки нужна кириллица. Для имени используйте ‹…›.';
      return 'Есть знаки вне пятнадцати букв Laiu. Проверьте алфавит и пробелы.';
    }
    if (/(.)\1{3}/u.test(s)) return 'Для четвёртого одинакового звука нет дуги повтора.';
    const runs = s.split(/[аиоуэ]/u);
    if (runs.length < 2) return 'Для слога нужна гласная.';
    if (runs[0].length > 1 || runs.at(-1).length > 1 || runs.some(x => x.length > 2))
      return 'Допустима одна согласная по краям слова и до двух между гласными.';
    return '';
  }

  // @study
  function readTerms(raw) {
    const lines = raw.replace(/^\uFEFF/u, '').replace(/\r\n/g, '\n').split('\n');
    if (lines.at(-1) === '') lines.pop();
    if (raw.length > maxFile || lines.length < 2 || lines.length > 8193 ||
        lines[0] !== 'форма\tзначение') throw Error('Нужен словарь PUD с двумя столбцами «форма» и «значение».');
    const words = new Map();
    for (let i=1; i<lines.length; i++) {
      const row = lines[i].split('\t');
      const [word, gloss] = row;
      if (row.length !== 2 || !valid.test(word) || word.length > 64 || words.has(word) ||
          !gloss || gloss.trim() !== gloss || gloss.length > 4096 || unsafe.test(gloss))
        throw Error('Неверные поля или повтор формы в строке ' + (i+1) + '.');
      words.set(word, gloss);
    }
    // The historical PUD sense must never shadow the productive TALK adverb.
    const archived = words.delete('вэну');
    return {words, archived};
  }

  // @end
  // @study
  function prepare(stock, trials = {}, pud = new Map()) {
  // @end
  // @core function prepare(stock) {
    const clear = new Map();
    const profiles = new Map();
    // @study
    const joint = new Set(window.inputJoint);
    // @end
    for (const [w, d] of Object.entries(stock)) if (d.alias) clear.set(d.alias, w);
    for (const [w, d] of Object.entries(stock)) {
      if (d.op === 'сул-' && clear.has(d.base)) {
        const alias = 'сул' + clear.get(d.base);
        if (stock[alias]?.base === clear.get(d.base)) clear.set(w, alias);
      }
    }
    // @study
    for (const w of new Set([...Object.keys(stock), ...Object.keys(trials), ...pud.keys()])) {
    // @end
    // @core for (const w of Object.keys(stock)) {
      const key = reduce(w);
      if (!profiles.has(key)) profiles.set(key, []);
      profiles.get(key).push(w);
    }

    function inspect(t) {
      const w = t.word;
      const error = refusal(w);
      if (error) return Object.assign(t, {error});
      const canonical = stock[w];
      const base = !canonical && nickname(stock,w);
      // @study
      const trial = trials[w];
      const extra = pud.get(w);
      // @end
      if (canonical) Object.assign(t, {source:'Атлас', gloss:canonical.d, parts:canonical.parts});
      else if (base) {
        Object.assign(t,{source:'Грамматика',gloss:stock[base].d,parts:[base,'-ун']});
        t.notes.push('Ласковое обращение. В начале фразы отдели его паузой.');
      }
      // @study
      else if (trial) Object.assign(t, {source:trial[0], gloss:trial[1]});
      else if (extra) Object.assign(t, {source:'PUD', gloss:extra});
      else t.error = w === 'бэло' ? 'Архивная форма. Для звука в Атласе есть «бэ».'
        : 'Такого слова нет в подключённых наборах. Проверьте написание, границу или словарь пробы.';
      if (extra && (canonical || trial)) t.notes.push('В PUD та же запись. Сверьте смысл «' + extra + '».');
      if (w === 'вэну') t.notes.push('Архивное значение PUD «возраст» снято.');
      // @end
      // @core else t.error = 'Этого слова нет в словаре. Проверьте написание и границы слов.';
      const peers = (profiles.get(reduce(w)) || []).filter(x => x !== w);
      if (peers.length) {
        const hint = clear.get(w);
        t.notes.push('При потере долготы совпадает с ' + peers.join(', ') + '.' +
          (hint ? ' При помехах можно сказать «' + hint + '».' : ''));
      }
      return t;
    }

    function check(text, speech = false) {
      if (text.length > maxInput) throw Error('Проверяйте фрагменты до 4096 знаков. Текст сохранён в поле.');
      const tokens = [];
      const stack = [];
      const quotes = [];
      let prev, before;
      function finish() {
        if (prev?.word === 'тэ') prev.error = 'После «тэ» нет содержания.';
        if (stack.length) stack[0].notes.push('К концу фразы открыто рамок — ' + stack.length +
          '. Последние «эт» можно опустить в завершённом сообщении с рамками содержания. Для ясности верните их перед внешним вопросом.');
        stack.length = 0;
        prev = before = undefined;
      }
      const pattern = /\s+|[‹›«».,!?…:;—–()]|[^\s‹›«».,!?…:;—–()]+/gu;
      for (const hit of text.matchAll(pattern)) {
        const [raw] = hit;
        if (/^\s/u.test(raw)) continue;
        const t = {raw, start:hit.index, end:hit.index+raw.length, notes:[]};
        tokens.push(t);
        if (quotes.length && quotes.at(-1).opaque) {
          const open = quotes.at(-1);
          if (raw === open.close) {
            quotes.pop();
            if (!text.slice(open.end,t.start).trim()) open.error = 'Пустая вставка.';
            if (/\p{L}/u.test(text[t.end] || '')) t.error = 'Отделите вставку от следующего слова.';
          } else if (unsafe.test(raw)) t.error = 'Внутри вставки есть невидимый управляющий знак.';
          else if (raw === '‹' && open.raw === '‹') t.error = 'Вложенная вставка. Проверьте границы ‹…›.';
          continue;
        }
        if (raw === '‹' || raw === '«') {
          if (/\p{L}/u.test(text[t.start-1] || '')) t.error = 'Перед вставкой нужен пробел.';
          t.close = raw === '‹' ? '›' : '»';
          t.opaque = raw === '‹' || !speech;
          if (t.opaque) t.notes.push('Содержимое вставки пропущено.');
          quotes.push(t);
          prev = before = undefined;
        } else if (raw === '»' || raw === '›') {
          if (quotes.at(-1)?.close === raw) quotes.pop();
          else t.error = 'Нет соответствующей открывающей кавычки.';
          prev = before = undefined;
        } else if (/^[.!?…]$/u.test(raw)) finish();
        else if (/^[,:;—–()]$/u.test(raw)) prev = before = undefined;
        else {
          t.word = raw.toLowerCase();
          if (unsafe.test(raw)) t.error = 'Проверьте невидимый управляющий знак.';
          else inspect(t);
          const w = t.word;
          if (prev?.source && t.source && prev.word.at(-1) === w[0]) {
            t.notes.push(/[аиоуэ]/u.test(w[0])
              ? 'Стык с «' + prev.raw + '». Начните вторую гласную заново.'
              : 'Стык с «' + prev.raw + '». Две одинаковые согласные могут слиться.');
          }
          if (w === 'тэ') {
            stack.push(t);
            // @study
            const verb = ['ло','лэ','лу'].includes(prev?.word) ? before?.word : prev?.word;
            if (['мэло','рис'].includes(verb))
              t.notes.push('Проба EXPR, если содержание мысли служит дополнением к «' + verb + '».');
            const first = tokens.at(-4)?.word;
            if (before?.word === 'на' && joint.has(first) && joint.has(prev?.word) && first !== prev.word) {
              const marker = tokens.at(-5)?.word;
              t.notes.push(['лэ', 'лэлэ'].includes(marker)
                ? 'Проба EXPR. Раннее «' + marker + '» связывает две одновременные позиции с одним содержанием.'
                : 'Союз «на» сам по себе не задаёт одновременность и общее содержание.');
            }
            // @end
          } else if (w === 'эт') {
            if (!stack.pop()) t.error = 'Для «эт» нет открытой рамки «тэ».';
            else if (prev?.word === 'тэ') t.error = 'Между «тэ» и «эт» нет содержания.';
          } else if (['эм','лам','лим'].includes(w)) {
            t.notes.push(stack.length
              ? 'Вопрос внутри рамки. Глубина — ' + stack.length + '. Для внешнего вопроса сначала закройте рамки.'
              : 'Вопрос вне рамок «тэ … эт».');
          }
          before = prev;
          prev = t;
        }
      }
      finish();
      for (const t of quotes) t.error = 'Не хватает закрывающей кавычки «' + t.close + '».';
      // @study
      // Only a complete reading can disambiguate this token from the OWN trial.
      // @end
      // Leave both the dictionary and the original spelling untouched.
      const last = tokens.at(tokens.at(-1)?.raw === '.' ? -2 : -1);
      if (last?.word === 'сул' && window.inputSyntax?.readBoundOwner?.(stock, tokens)) {
        // @study
        if (last.source === 'PUD') last.notes.push('В PUD та же запись. Сверьте смысл «' + last.gloss + '».');
        // @end
        delete last.error;
        last.source = 'Грамматика';
        last.gloss = 'свой · владелец совпадает с подлежащим';
      }
      return tokens;
    }
    return check;
  }
  // @study
  return {alphabet, nickname, prepare, readTerms, maxFile, refusal};
  // @end
  // @core return {alphabet, nickname, prepare, refusal};
})();
