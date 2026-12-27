// Звуковые ограничения кратких форм Laiu. Подключать до разбора сокращений.
// const s = window.shortSeams.prepare(window.LAIU.words) — исходный Атлас без проб.
// s.phase(a,b), s.inside(код, ориентир), s.degree(a,b), s.goal(a,b) и s.owner(a,b)
// получают целые слова в нижнем регистре. s.safe(слова) проверяет всю речевую группу.
// s.afterEli(слово) проверяет стык при пропуске участника в следствии после «эли».
// s.phases и s.groups — словари для чтения. Границу фразы и грамматику проверяет парсер.
window.shortSeams = (() => {
  'use strict';
  const cache = new WeakMap();
  const consonants = new Set('пбтквсмнрл');
  const hard = new Set('пткбсв');
  const reduced = w => w.replace(/(.)\1+/gu, '$1');

  // Phonology.unwantedResemblance снимает только долготу гласных.
  const avoided = new Set(['каки','кака','сука','писун','пута','путо','мэко','мэку',
    'паки','пэки','какка','куло','попо','поппо','бака','кусо']);
  function safe(words) {
    for (let i = 0; i < words.length; i++) {
      let run = '';
      for (let j = i; j < Math.min(i + 4, words.length); j++) {
        run += words[j];
        if (avoided.has(run.replace(/([аиоуэ])\1+/gu, '$1'))) return false;
      }
    }
    return true;
  }

  function syllables(w) {
    const runs = w.split(/[аиоуэ]/u);
    return /^[аиоуэпбтквсмнрл]+$/u.test(w) && runs.length > 1 &&
      runs[0].length <= 1 && runs.at(-1).length <= 1 && runs.every(r => r.length <= 2);
  }

  // DialogueTrial.canSplit(..., true). Соседние слова могут разделять один звук,
  // но каждый шаг обязан продвинуться. Целое слово не считается разбиением.
  function split(pool, word, omitA, omitB) {
    const reached = [true];
    for (let stop = 1; stop <= word.length; stop++) {
      reached[stop] = false;
      for (let start = 0; start < stop; start++) {
        if (start === 0 && stop === word.length) continue;
        if (!reached[start] && !(start + 1 < stop && reached[start + 1])) continue;
        const part = word.slice(start, stop);
        if (part !== omitA && part !== omitB && pool.has(part)) {
          reached[stop] = true;
          break;
        }
      }
    }
    return reached.at(-1);
  }

  // ActionPair.seam для двух записей без долготы. Ищем второе разбиение
  // на два слова, в том числе со слиянием звука на границе.
  function actionSeam(pool, x, y, joined = x + y) {
    if (x.at(-1) === y[0]) return false;
    if (pool.has(joined)) return false;
    for (let i = 1; i < joined.length; i++) {
      if (!pool.has(joined.slice(0, i))) continue;
      if (i !== x.length && pool.has(joined.slice(i))) return false;
      if (i > 1 && pool.has(joined.slice(i - 1))) return false;
    }
    return true;
  }

  function clear(pool, a, b, blockHard = true) {
    const x = reduced(a), y = reduced(b);
    if (blockHard && hard.has(x.at(-1)) && hard.has(y[0])) return false;
    const joined = x + y;
    if (!actionSeam(pool, x, y, joined)) return false;
    // Для более длинных цепочек исключаем обе проверяемые составляющие.
    return !split(pool, joined, x, y);
  }

  function prepare(stock) {
    if (cache.has(stock)) return cache.get(stock);
    const entries = Object.entries(stock);
    const profiles = [...new Set(entries.map(([w]) => reduced(w)))];
    const occupied = new Set(profiles);
    const absent = w => !profiles.some(old => old.includes(w));
    const candidate = w => reduced(w) === w && syllables(w) && safe([w]) &&
      absent(w) && !split(occupied, w);

    // PhaseJoin.eligible повторяет проверку с одновременным добавлением
    // всех предварительных кандидатов. У отклонённых нет места в итоговом пуле.
    const proposals = [];
    for (const [op, prefix] of [['ролу', 'рун'], ['нэо', 'нон']]) {
      for (const [verb, entry] of entries) {
        if (entry.group !== 'Глаголы' || verb.startsWith('н')) continue;
        const form = prefix + verb;
        if (candidate(form)) proposals.push([form, [op, verb]]);
      }
    }
    const joint = new Set([...profiles, ...proposals.map(([w]) => w)]);
    const phases = new Map(proposals.filter(([w]) => !split(joint, w)));
    const phasePool = new Set([...profiles, ...phases.keys()]);
    const ownerPool = new Set([...phasePool, 'ран', 'нат']);

    // У всех Morphology.nouns есть обращение на -ун независимо от регистра.
    // Окончание PluralInside: перевёрнутое «ам» и конечная «н» из «ин».
    const groups = new Map();
    for (const [, entry] of entries) {
      if (entry.op !== '-ун' || !consonants.has(entry.base.at(-1))) continue;
      const code = entry.base + 'ман';
      if (candidate(code)) groups.set(code, entry.base);
    }
    const groupPool = new Set([...profiles, ...groups.keys()]);
    const heads = new Set([...groups.keys()].filter(w => !split(groupPool, w, w)));
    const degreePool = new Set([...profiles, 'мав']);
    const result = {
      reduced, safe, phases, groups,
      nounLink: (a, b) => actionSeam(occupied, reduced(a), reduced(b)) && safe([a, b]),
      degreeEligible: absent('мав') && !split(occupied, 'мав'),
      afterEli: w => !!w && actionSeam(occupied, 'эли', reduced(w)) && safe(['эли', w]),
      phase: (a, b) => clear(phasePool, a, b),
      owner: (a, b) => clear(ownerPool, a, b),
      degree: (a, b) => clear(degreePool, a, b),
      inside: (w, n) => heads.has(w) && consonants.has(n[0]) &&
        clear(groupPool, w, n, false) && safe([w, n]),
      goal: (a, b) => !(a.at(-1) === b[0] && /[аиоуэ]/u.test(b[0])) &&
        !occupied.has(reduced(a + b)) && safe([a, b])
    };
    cache.set(stock, result);
    return result;
  }

  return {prepare};
})();
