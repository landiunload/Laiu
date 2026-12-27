window.exprGallery = {"limit": 256, "actions": ["роки", "ки", "ру", "но", "вэри"], "attitudes": ["мэу", "нэм", "та", "ро", "тим", "ра", "мэло", "ми", "рис", "тэпо", "мэти", "мит"], "clocks": ["ло", "лэ", "лу"], "joint": ["мэу", "нэм", "та", "ро", "тим", "ра"], "people": ["и", "а", "у", "о", "э", "ии", "ила", "инэ", "аа", "ааа", "уу", "оо", "ээ"], "strength": ["ааму", "ооу"]};
// Read a graph and recover the full and shared forms from its ordered rows.
(() => {
  const {limit, actions, attitudes, people, joint, strength, clocks} = window.exprGallery;
  const pair = n => ['joint', 'на', 'эна'].includes(n.kind);
  const statement = n => !['trace', 'event'].includes(n.kind);
  const words = (...parts) => parts.filter(Boolean).join(' ');

  function valid({kind, fields:f, kids:k}) {
    const shape = (a,b) => f.length === a && k.length === b;
    const [who, neg, verb, time, still, degree, view] = f;
    const header = people.includes(who) && (!neg || neg === 'ли') && (!time || clocks.includes(time));
    switch (kind) {
      case 'joint': return shape(0,2) && k.every(n => n.kind === 'stance' && n.fields[3] === 'лэ');
      case 'на':
      case 'эна': return shape(0,2) && k.every(statement);
      case 'action': return shape(4,0) && header && actions.includes(verb);
      case 'like': return shape(1,2) && ['тэпу','сиу'].includes(f[0]) && k.every(n => n.kind === 'action');
      case 'source': return shape(1,1) && people.includes(who) && statement(k[0]);
      case 'ongoing': return shape(1,0) && clocks.includes(f[0]);
      case 'profile': return shape(3,0) && people.includes(who) && clocks.includes(f[1]) && people.includes(f[2]);
      case 'danger':
      case 'event': return shape(0,0);
      case 'not': return shape(0,1) && k[0].kind === 'danger';
      case 'trace': return shape(0,1) && k[0].kind === 'event';
      case 'edit': return shape(4,1) && header && ['рувэ','лэром'].includes(verb) && !statement(k[0]);
      case 'stance': return shape(7,1) && header && attitudes.includes(verb) && statement(k[0])
        && (!still || still === verb) && (!degree || strength.includes(degree))
        && (!view || (verb === 'мэти' && clocks.includes(view)));
      default: return false;
    }
  }

  function read(rows) {
    if (!Array.isArray(rows) || !rows.length || rows.length > limit) throw Error('Нужен массив из 1–256 вершин.');
    const nodes = [], keys = new Set();
    for (const row of rows) {
      const id = nodes.length;
      const fail = () => { throw Error('Проверьте поля и номера связей вершины № ' + id + '.'); };
      if (!Array.isArray(row) || row.length !== 3) fail();
      const [kind, fields, links] = row;
      if (typeof kind !== 'string' || !Array.isArray(fields) || fields.length > 7 ||
          !fields.every(w => typeof w === 'string' && w.length <= 16) ||
          !Array.isArray(links) || links.length > 2 ||
          !links.every(i => Number.isInteger(i) && i >= 0 && i < id)) fail();
      const kids = links.map(i => nodes[i]);
      const size = 1 + kids.reduce((s,n) => s + n.size, 0);
      const depth = 1 + Math.max(0, ...kids.map(n => n.depth));
      const node = {id, kind, fields, kids, size, depth};
      const key = JSON.stringify(row);
      if (size > limit || depth > 40 || !valid(node) || keys.has(key)) fail();
      keys.add(key);
      nodes.push(node);
    }
    const root = nodes.at(-1);
    // Canonical first encounter in postorder, as in expression.graph.
    const visited = new Set();
    function visit(node) {
      if (visited.has(node)) return;
      node.kids.forEach(visit);
      if (node.id !== visited.size) throw Error('Лишняя вершина или нарушен порядок обхода ветвей.');
      visited.add(node);
    }
    visit(root);
    if (!statement(root)) throw Error('Нужна законченная мысль.');
    const full = speak(root, false);
    const tokens = full.split(' ');
    let nesting = 0;
    for (const word of tokens) {
      nesting += (word === 'тэ') - (word === 'эт');
      if (nesting > 16) throw Error('Вложено больше 16 рамок.');
    }
    if (tokens.length > limit || full.length > 2048) throw Error('Развёртка слишком длинная.');
    return root;
  }

  function common(kind, a, b) {
    if (a.kind !== 'stance' || b.kind !== 'stance' || a.kids[0] !== b.kids[0]) return '';
    const [p, neg, x, t, still, m, view] = a.fields;
    const [q, neg2, y, u, still2, n, view2] = b.fields;
    if (p !== q || neg || neg2 || still || still2 || view || view2) return '';
    if (kind === 'joint' && x !== y && joint.includes(x) && joint.includes(y) && !m && !n)
      return words(p, 'лэ', x, 'на', y);
    if (kind === 'на' && x === y && ['мэу','нэм'].includes(x) && t && u && t !== u && m && n && m !== n)
      return words(p, x, t, m, 'на', u, n);
    return '';
  }

  function label({kind, fields:f}) {
    switch (kind) {
      case 'joint': return 'лэлэ … на';
      case 'source': return words('мэн', ...f);
      case 'ongoing': return words('то лури ри', ...f, 'ри');
      case 'profile': return words('тэсу', f[0], f[1], 'лэмэ', f[2]);
      case 'not': return 'ли';
      case 'danger': return 'нэпо';
      case 'like': return words('нал', ...f, 'эн');
      case 'event': return 'то тэвин';
      case 'trace': return 'роум си';
      case 'stance': return words(...f.slice(0,6), f[6] && 'эн', f[6]);
      case 'на':
      case 'эна': return kind;
      default: return words(...f);
    }
  }

  function speak(node, compact, visible = () => true) {
    const {kind, kids:[a,b]} = node;
    const say = n => speak(n, compact, visible);
    const frame = n => words('тэ', say(n), 'эт');
    const branch = n => pair(n) ? frame(n) : say(n);
    if (!visible(node)) return '…';
    if (pair(node)) {
      const shared = compact && visible(a) && visible(b) && common(kind, a, b);
      if (shared) return words(shared, frame(a.kids[0]));
      return kind === 'joint' ? words('лэлэ', branch(a), 'на', branch(b))
        : words(branch(a), kind, branch(b));
    }
    if (!a) return label(node);
    if (kind === 'like') return words(say(a), label(node), frame(b));
    return words(label(node), kind === 'source' || kind === 'stance' ? frame(a) : say(a));
  }
  window.exprReader = {read, speak, label};
})();
// Build a thought graph from words. The map reader checks its edges and
// recovers both wordings. The five fields of a dated claim are independent.
window.inputMeaning = (() => {
  'use strict';
  const labels = {
    "Участник": "Participant",
    "Отрицание": "Negation",
    "Действие": "Action",
    "Время действия": "Time of action",
    "Начало рамки": "Frame start",
    "Конец рамки": "Frame end",
    "Одновременность": "Simultaneity",
    "Общее настоящее": "Shared present",
    "Союз": "Conjunction",
    "Противопоставление": "Contrast",
    "Отношение к содержанию": "Stance towards the content",
    "Время отношения": "Time of the stance",
    "Продолжение отношения": "Continuing stance",
    "Сила": "Intensity",
    "Точка наблюдения": "Viewpoint",
    "Время наблюдения": "Time of observation",
    "Источник сведений": "Information source",
    "Чьи слова": "Whose account",
    "Указанный момент": "Indicated moment",
    "Время момента": "Time of the moment",
    "Момент продолжается": "Moment still in progress",
    "Состояние человека": "Person’s state",
    "Чьё состояние": "Whose state",
    "Время состояния": "Time of the state",
    "Рядом с кем": "In whose company",
    "Опасность": "Danger",
    "Сходство": "Similarity",
    "Способ действия": "Manner of action",
    "Скорость": "Speed",
    "Образец сравнения": "Basis of comparison",
    "Изменить": "Change",
    "Сохранить": "Preserve",
    "Воспоминание о событии": "Memory of the event",
    "Событие": "Event",
    "Условие": "Condition",
    "Конец условия": "End of condition",
    "Предварительная оценка": "Preliminary assessment",
    "Возможность": "Possibility",
    "Модальный глагол": "Modal verb",
    "Время модального глагола": "Time of the modal verb",
    "Продолжение модальности": "Continuing modality",
    "Продолжение действия": "Continuing action",
    "Указание на год": "Year reference",
    "Порядковый номер года": "Ordinal year number",
    "Год": "Year",
    "Год · {0}": "Year · {0}",
    "Полная запись — {0}": "Full form · {0}",
    "Краткая запись — {0}": "Short form · {0}",
    "Оба отношения относятся к одному моменту.": "Both attitudes hold at the same time.",
    "У двух отношений одно содержание.": "The two attitudes share the same content.",
    "Меняются время и сила одного чувства.": "The same feeling changes in intensity over time.",
    "Сравнивается только скорость.": "Only speed is compared.",
    "Сравнивается только способ действия.": "Only the manner of action is compared.",
    "Время наблюдения задано отдельно.": "The time of observation is specified separately.",
    "Уточни, о каком событии идёт речь.": "Check which event is meant.",
    "Уточни, какой момент имеется в виду.": "Check which moment is meant.",
    "Указан источник сообщения.": "The source of the report is given.",
    "Повтор продлевает отношение к тому же содержанию.": "Repetition continues the stance towards the same content.",
    "Второе желание входит в содержание первого.": "The second wish is the content of the first.",
    "Главное действие прямо не утверждается.": "The main action is not directly asserted.",
    "Чтобы назвать год числом, нужна однозначная опора в разговоре.": "A unique reference in the conversation is needed to recover the year number."
  };
  const invalid = Symbol();
  const requireForm = condition => { if (!condition) throw invalid; };

  // Keep the original token positions even when a clear pronoun is normalised.
  function scan(words, parse) {
    const parts = [], notes = new Set();
    let i = 0;
    const peek = () => words[i];
    function take(choices, label, optional=false) {
      if (Array.isArray(choices) ? choices.includes(peek()) : choices === peek()) {
        parts.push([label,i,i]);
        return words[i++];
      }
      requireForm(optional);
      return '';
    }
    try {
      const result = parse({peek,take,notes});
      if (i !== words.length) return null;
      return {kind:'statement',parts,notes:[...notes],...result};
    } catch (error) {
      if (error !== invalid) throw error;
      return null;
    }
  }

  function prepare(stock) {
    const {actions,attitudes,people,joint,strength,clocks,limit} = window.exprGallery;
    const {read,speak} = window.exprReader;
    const ranks = new Map();
    for (const [word,entry] of Object.entries(stock)) {
      const match = /^число ([1-9]0{0,3})$/.exec(entry.d);
      if (match) ranks.set(word,Number(match[1]));
    }

    function thought({peek,take,notes}) {
      const graph = [], ids = new Map();
      // Intern the ordered children first. Equal leaves alone do not make
      // two attitudes equal if polarity, time or the person differs.
      function node(kind, fields=[], ...children) {
        const row = [kind,fields,children];
        const key = JSON.stringify(row);
        if (!ids.has(key)) {
          ids.set(key,graph.length);
          graph.push(row);
        }
        return ids.get(key);
      }
      function frame(depth) {
        requireForm(depth < 16);
        take('тэ','Начало рамки');
        const inner = sentence(depth+1);
        take('эт','Конец рамки');
        return inner;
      }
      function sentence(depth) {
        const simultaneous = take('лэлэ','Одновременность',true);
        const first = unit(depth);
        const join = take('на','Союз',true) || take('эна','Противопоставление',true);
        if (simultaneous) {
          requireForm(join === 'на');
          notes.add('Оба отношения относятся к одному моменту.');
        }
        if (!join) return first;
        const second = unit(depth);
        return node(simultaneous ? 'joint' : join,[],first,second);
      }
      function unit(depth) {
        if (peek() === 'тэ') return frame(depth);
        if (take('мэн','Источник сведений',true)) {
          notes.add('Указан источник сообщения.');
          return node('source',[take(people,'Чьи слова')],frame(depth));
        }
        if (take('то','Указанный момент',true)) {
          take('лури','Указанный момент');
          take('ри','Момент продолжается');
          const time = take(clocks,'Время момента');
          take('ри','Момент продолжается');
          notes.add('Уточни, какой момент имеется в виду.');
          return node('ongoing',[time]);
        }
        if (take('тэсу','Состояние человека',true)) {
          const who = take(people,'Чьё состояние'), time = take(clocks,'Время состояния');
          take('лэмэ','Рядом с кем');
          return node('profile',[who,time,take(people,'Рядом с кем')]);
        }
        if (take('ли','Отрицание',true)) {
          take('нэпо','Опасность');
          return node('not',[],node('danger'));
        }
        if (take('нэпо','Опасность',true)) return node('danger');
        const who = take(people,'Участник');
        if (take(['лэ','лэлэ'],'Общее настоящее',true)) {
          const first = take(joint,'Отношение к содержанию');
          take('на','Союз');
          const second = take(joint,'Отношение к содержанию');
          requireForm(first !== second);
          const content = frame(depth);
          const stance = verb => node('stance',[who,'',verb,'лэ','','',''],content);
          notes.add('Оба отношения относятся к одному моменту.');
          notes.add('У двух отношений одно содержание.');
          return node('joint',[],stance(first),stance(second));
        }
        const negative = take('ли','Отрицание',true);
        if (actions.includes(peek())) {
          const action = node('action',[who,negative,take(actions,'Действие'),take(clocks,'Время действия',true)]);
          if (!take('нал','Сходство',true)) return action;
          const aspect = take('сиу','Скорость',true) || take('тэпу','Способ действия');
          take('эн','Образец сравнения');
          notes.add(aspect === 'сиу' ? 'Сравнивается только скорость.' : 'Сравнивается только способ действия.');
          return node('like',[aspect],action,frame(depth));
        }
        const edit = take('рувэ','Изменить',true) || take('лэром','Сохранить',true);
        if (edit) {
          const tense = take(clocks,'Время действия',true);
          const memory = take('роум','Воспоминание о событии',true);
          if (memory) take('си','Воспоминание о событии');
          take('то','Событие');
          take('тэвин','Событие');
          const event = node('event');
          notes.add('Уточни, о каком событии идёт речь.');
          return node('edit',[who,negative,edit,tense],memory ? node('trace',[],event) : event);
        }
        const verb = take(attitudes,'Отношение к содержанию');
        const tense = take(clocks,'Время отношения',true);
        const still = take(verb,'Продолжение отношения',true);
        const degree = take(strength,'Сила',true);
        if (still) notes.add('Повтор продлевает отношение к тому же содержанию.');
        if (take('на','Союз',true)) {
          const next = take(clocks,'Время отношения'), level = take(strength,'Сила');
          requireForm(['мэу','нэм'].includes(verb) && !negative && !still &&
                      tense && tense !== next && degree && degree !== level);
          const content = frame(depth);
          const stance = (time,amount) => node('stance',[who,'',verb,time,'',amount,''],content);
          notes.add('Меняются время и сила одного чувства.');
          return node('на',[],stance(tense,degree),stance(next,level));
        }
        let view = '';
        if (verb === 'мэти' && take('эн','Точка наблюдения',true)) {
          view = take(clocks,'Время наблюдения');
          notes.add('Время наблюдения задано отдельно.');
        }
        const content = frame(depth);
        if (verb === 'ми' && graph[content][0] === 'stance' && graph[content][1][2] === 'ми')
          notes.add('Второе желание входит в содержание первого.');
        return node('stance',[who,negative,verb,tense,still,degree,view],content);
      }
      sentence(0);
      // The graph reader checks child types, present tense in a joint
      // statement, and the size and depth of the expanded representation.
      let root;
      try { root = read(graph); } catch { throw invalid; }
      const full = speak(root,false), short = speak(root,true);
      if (full !== short) {
        notes.add('Полная запись — '+full);
        notes.add('Краткая запись — '+short);
      }
      return {graph,full,short};
    }

    function precision({peek,take,notes}) {
      function clause() {
        const who = take(people,'Участник');
        const mode = take(['ми','лип','тал','тил','мэру'],'Модальный глагол',true);
        const tense = mode ? take(clocks,'Время модального глагола',true) : '';
        const modal = mode && take(mode,'Продолжение модальности',true);
        const verb = take(['ки','мит','киран'],'Действие');
        const continuation = modal ? 'modal' :
          mode && take(verb,'Продолжение действия',true) ? 'action' : 'plain';
        return {who,verb,tense:mode ? tense : take(clocks,'Время действия',true),mode,continuation};
      }
      let condition = null;
      if (take('им','Условие',true)) {
        condition = clause();
        take(',','Конец условия');
      }
      const estimate = !!take('мэн','Предварительная оценка',true);
      if (estimate) {
        take('тэпоум','Предварительная оценка');
        take(',','Предварительная оценка');
      }
      const possible = !!take('эли','Возможность',true);
      const claim = clause();
      if (condition || estimate || possible || claim.mode)
        notes.add('Главное действие прямо не утверждается.');
      let year = null;
      if (take('ин','Указание на год',true)) {
        if (take('ит','Порядковый номер года',true)) {
          let previous = 10000;
          year = 0;
          while (ranks.has(peek())) {
            const value = ranks.get(take(peek(),'Порядковый номер года'));
            const place = 10 ** (String(value).length-1);
            requireForm(place < previous);
            previous = place;
            year += value;
          }
          requireForm(year > 0);
          notes.add('Год · '+year);
        } else {
          year = take(['то','во'],'Указание на год');
          notes.add('Чтобы назвать год числом, нужна однозначная опора в разговоре.');
        }
        take('тумо','Год');
      }
      return {precision:{claim,condition,estimate,possible,year}};
    }

    return tokens => {
      const body = tokens.at(-1)?.raw === '.' ? tokens.slice(0,-1) : tokens;
      if (!body.length || body.length > limit || tokens.some(t=>t.error)) return null;
      if (body.some(t=>t.raw !== ',' && (t.source !== 'Атлас' || !Object.hasOwn(stock,t.word)))) return null;
      const words = body.map(t=>t.raw === ',' ? ',' : stock[t.word].alias || t.word);
      const full = words.join(' ').replaceAll(' ,',',');
      if (full.length > 2048) return null;
      const result = scan(words,thought);
      const dated = scan(words,precision);
      // A simple walking clause belongs to both grammars with the same roles.
      if (result && dated) result.precision = dated.precision;
      return result || (dated && {...dated,full,short:full});
    };
  }
  return {prepare,labels};
})();
