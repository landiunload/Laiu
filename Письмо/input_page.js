(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const api = window.inputCheck;
  const stock = window.LAIU?.words;
  // @study
  const trials = window.inputTrials;
  // @end
  const phrase = $('phrase');
  let example = phrase.value === phrase.defaultValue ? phrase.defaultValue : undefined;
  const display = text => window.laiuLocal?.(text) ?? text;
  // Only the parser receives Cyrillic. One input character maps to one character,
  // so its UTF-16 offsets also select the exact original spelling and spacing.
  function forParser(text, speech) {
    if (!window.laiuInput) return text;
    if (speech) return window.laiuInput(text);
    return text.replace(/‹[^›]*(?:›|$)|«[^»]*(?:»|$)|[^‹«]+/gu,
      part => /^[‹«]/u.test(part) ? part : window.laiuInput(part));
  }
  // @study
  let check, syntax, dialogue, compact, backup, fileRequest = 0;
  // @end
  // @core let check, syntax, dialogue, compact, backup;
  let readers = [];
  let complete;
  // @core let conversation;
  const node = (tag, text, cls = '') => {
    const n = document.createElement(tag);
    n.textContent = text;
    n.className = cls;
    return n;
  };
  // Keep the messages separate so changing languages preserves each reading.
  function messages(...lines) {
    return lines.map((line, i) => document.createTextNode((i ? ' ' : '') + line));
  }
  function reveal(start, end) {
    phrase.focus();
    phrase.setSelectionRange(start, end);
  }
  function item(t) {
    const li = node('li', '', t.error ? 'problem' : '');
    const head = node('div', '', 'row');
    const select = node('button', phrase.value.slice(t.start, t.end));
    select.translate = false;
    select.onclick = () => reveal(t.start, t.end);
    head.append(select);
    if (t.source === 'Атлас') {
      const link = node('a', 'Атлас ↗');
      link.href = '../Атлас/index.html#' + encodeURIComponent(t.word);
      link.target = '_blank';
      link.rel = 'noopener';
      link.setAttribute('aria-label', 'Атлас · ' + t.word);
      head.append(link);
    } else if (t.source === 'Грамматика') head.append(node('span', t.source));
    // @study
    else if (t.source) head.append(node('span', 'Проба · ' + t.source, 'trial'));
    // @end
    li.append(head);
    if (t.gloss) li.append(node('p', t.gloss));
    if (t.parts) li.append(node('small', t.parts.join(' + ')));
    if (t.error) li.append(node('p', t.error, 'error'));
    for (const note of t.notes) li.append(node('p', note, 'note'));
    return li;
  }
  function showSyntax(tokens, single = false, expanded) {
    const title = $('syntaxTitle');
    const box = $('syntax');
    function part(row, label, first, last = first, hint) {
      if (!first) return;
      const button = node('button', '');
      const source = node('span', phrase.value.slice(first.start, last.end));
      source.translate = false;
      button.append(node('small', label), source);
      button.title = hint || last.gloss;
      button.onclick = () => reveal(first.start, last.end);
      row.append(button);
    }
    if (expanded) {
      const {kind,family,index,full} = expanded;
      const labels = {statement:'Сообщение',question:'Вопрос',request:'Побуждение',group:'Именная группа'};
      title.textContent = labels[kind] + ' · краткая запись';
      title.dataset.state = kind === 'group' ? 'group' : 'ok';
      const row = node('div', '', 'roles');
      part(row, {inside:'Кто внутри', degree:'Степень', phase:'Действие', goal:'Цель'}[family], tokens[index]);
      const ending = ['.','?'].includes(tokens.at(-1).raw) ? tokens.at(-1).raw : '';
      box.append(row, node('p', 'Полная запись — ' + full.join(' ') + ending));
      const explanation = {
        inside:'В одном окончании выражены множественное число и положение внутри.',
        degree:'Слово «мав» идёт за признаком. В полной записи «ааму» стоит перед ним.',
        phase:full.includes('ролу') ? '«Рун-» указывает на новый случай действия.' : '«Нон-» указывает на прекращение действия.',
        goal:'Последнее место обозначает цель движения. Перед ним можно вернуть «куа».'
      };
      box.append(node('p', explanation[family]));
      if (kind === 'group') box.append(node('p', 'Это группа слов. Для её роли в разговоре нужен контекст.'));
      return;
    }
    function quantityMeaning({object, coverage}, scope = coverage) {
      const people = ['ир', 'ор', 'ур', 'иру'].includes(object.word) || stock[object.word].op === '-ур';
      return {
        all: 'все без исключения',
        notAll: (people ? 'не всех' : 'не все') + ' (есть хотя бы одно исключение)',
        some: 'хотя бы один',
        none: people ? 'никого (ни одного из группы)' : 'ни одного',
      }[scope];
    }
    function describe(parent, clause, sharedNote, ask, gap) {
      const {who, holder, negative, verb, time, mark, object, role, question, focus, quantity, objectNegative} = clause;
      const row = node('div', '', 'roles');
      const gaps = {
        actor:'Кто действует', subject:'Что находится', pair:'Кто действует', identity:'Кто это',
        object:'Что', choice:'Что выбрать', selection:'Что из группы', owner:'Чей предмет',
        countSubject:'Сколько участников', countObject:'Сколько объектов', when:'Когда',
        place:'Где', goal:'Куда', source:'Откуда',
      };
      part(row, gaps[gap], ask, clause.counted || ask);
      if (clause.restrictor) {
        const {words} = clause.restrictor;
        part(row, 'Из чего выбрать', words[0], words.at(-1));
      }
      part(row, 'Где', clause.ask);
      part(row, 'День', clause.day);
      part(row, 'Когда', clause.moment);
      if (!who?.supplied && !clause.shared && !clause.restored)
        part(row, clause.relative ? 'Кто из названных' : 'Кто или что', who);
      part(row, 'Чей', holder);
      part(row, 'Побуждение', clause.directive);
      part(row, 'Отрицание', negative);
      part(row, 'Повтор', clause.again);
      part(row, clause.phase?.word === 'тиа' ? 'Начало' : 'Прекращение', clause.phase);
      const modalLabel = {ми:'Желание', лип:'Способность', тал:'Разрешение', тил:'Обязанность', мэру:'Попытка'};
      part(row, clause.modal ? modalLabel[verb.word] : 'Глагол', verb);
      if (time) part(row, time.gloss[0].toUpperCase()+time.gloss.slice(1), time);
      part(row, 'Продолжение', clause.continuing);
      part(row, 'Результат', clause.result);
      part(row, 'Признак', clause.property);
      if (quantity) {
        part(row, 'Знак объекта', mark);
        part(row, 'Количество', objectNegative || quantity, quantity, 'Количество с учётом отрицаний · ' + quantityMeaning(clause));
        part(row, 'Объект', object);
      } else if (object) part(row, !verb ? 'Что желают' : gap === 'pair' ? 'Кого' : verb.word === 'ри' ? 'Кто или что это' : 'Объект',
        mark || clause.quality || object, object);
      part(row, 'Чей', clause.owner);
      if (clause.link)
        part(row, clause.link.word === 'сии' ? 'Себя' : 'Друг друга', mark || clause.link, clause.link);
      for (const link of [role, clause.extra].filter(Boolean)) {
        const label = {source:'Откуда', goal:'Куда', place:'Где', location:'Где', recipient:'Кому', giver:'От кого',
          reference:'Ориентир сравнения', companion:'С кем', topic:'О чём', until:'До какого момента',
          beside:'Рядом с чем', behind:'За чем'};
        part(row, label[link.kind], link.marker || link.value, link.value);
        part(row, 'Чей ориентир', link.owner);
      }
      part(row, 'Темп', clause.pace);
      if (focus) {
        const targets = {actor:'участник', action:'действие', item:'предмет', giver:'источник', recipient:'получатель'};
        part(row, 'Только · ' + targets[focus.target], focus.token);
      }
      part(row, 'Вопрос', question);
      parent.append(row);
      const notes = [];
      if (quantity) {
        if (negative) notes.push('«Ли» перед глаголом отрицает действие вместе с указанием количества.');
        if (objectNegative) notes.push('«Ли» перед «' + quantity.word + '» отрицает сам квантор.');
        notes.push((question ? 'Охват в вопросе — ' : 'Охват группы — ') + quantityMeaning(clause) + '.');
      } else if (negative) notes.push('«Ли» отрицает «' + verb.word + '».');
      if (clause.localOwner) notes.push('«Сул» значит «свой». Владелец — «' + who.word + '».');
      else if (clause.owner && ['о','у','э'].includes(who?.word) && stock[clause.owner.word]?.base === who.word)
        notes.push('По форме местоимения нельзя узнать, совпадает ли владелец с подлежащим.');
      if (verb?.word === 'ми' && clause.continuing)
        notes.push('Желание продолжается. Участник всё ещё хочет. Предмет желания не назван.');
      if (clause.shared) {
        notes.push('Действует тот же участник.');
        if (!time) notes.push('Время берётся у модального глагола.');
      } else if (verb && !time && !sharedNote && !clause.moment) notes.push('Время без частицы.');
      if (question && question.word !== 'эм')
        notes.push('Ожидается «' + (question.word === 'лам' ? 'ла' : 'ли') + '».');
      if (notes.length) {
        const detail = node('p', '');
        detail.append(...messages(...notes));
        parent.append(detail);
      }
    }
    if (!tokens.length) return;
    try {
      if (!syntax) throw Error();
      function read(one) {
        if (dialogue) {
          // @study
          try { return dialogue(tokens,one,$('dialogue').checked); }
          // @end
          // @core try { return dialogue(tokens,one); }
          catch {
            dialogue = undefined;
            // @study
            $('dialogueMode').hidden = true;
            $('dialogue').checked = false;
            // @end
          }
        }
        return syntax(tokens,one);
      }
      const result = read(single);
      title.dataset.state = result.status;
      function switchMode(label, enabled) {
        const button = node('button', label, 'where');
        button.dataset.context = enabled ? 'single' : 'explicit';
        button.onclick = () => {
          box.replaceChildren();
          showSyntax(tokens, enabled);
        };
        box.append(button);
      }
      if (result.fragment) {
        title.dataset.state = 'group';
        title.textContent = 'Группа без контекста';
        const row = node('div', '', 'roles');
        const label = {person:'Местоимение', location:'Наречие места', moment:'Наречие времени',
          count:'Количество', place:'Место', noun:'Именная группа', pointing:'Указание'};
        if (result.preface) part(row, 'Ответ', result.preface);
        if (result.address) part(row, 'Обращение или этикет', result.address);
        part(row, label[result.fragment], result.words[0], result.words.at(-1));
        box.append(row, node('p', result.text));
        return;
      }
      if (result.status !== 'ok') {
        title.textContent = result.status === 'check' ? 'Проверьте форму' : 'За границей разбора';
        box.append(node('p', result.text));
        if (result.status === 'outside' && read(true).status === 'ok') {
          box.append(node('p', 'Если говорите одному человеку на «ты», укажите это для текущей реплики.'));
          switchMode('Обращаюсь на «ты»', true);
        // @study
        } else if (!$('dialogue').checked && !$('dialogueMode').hidden &&
            tokens.some((t,i) => t.source === 'TALK' || t.word === 'эна' || (t.raw === '.' && i+1 < tokens.length))) {
          box.append(node('p', 'Для проб TALK, сочетания фраз и союза «эна» можно подключить экспериментальный режим выше.'));
        // @end
        } else if (result.token) {
          const {start, end} = result.token;
          const spot = node('button', 'Показать место', 'where');
          spot.onclick = () => reveal(start, end);
          box.append(spot);
        }
        return;
      }
      const {kind, main, child, complete, answer, courtesy, preface, address} = result;
      title.textContent = {question:answer ? 'Вопрос и ответ' : 'Вопрос', statement:'Сообщение',
        pair:'Сообщение и вопрос', contrast:'Противопоставление', wish:'Пожелание',
        directive:'Побуждение', open:'Открытый вопрос',
        answer:'Короткий ответ', courtesy:courtesy?.word === 'мали' ? 'Приветствие' : 'Благодарность'}[kind];
      // @study
      // These constructions use only Atlas words. Their status belongs to
      // the parsed question, independently of the optional dialogue module.
      // @end
      const questionHint = kind === 'open' && {
        choice:'Выберите один из двух признаков. Какой предмет имеется в виду, должно быть ясно из разговора.',
        selection:'Назовите один предмет из названной группы. Для ответа «во» собеседники должны понимать, на что указывают.',
        pair:'Открыты две роли. Сначала назовите того, кто действует, затем того, на кого направлено действие. Вопрос не предполагает взаимности.',
      }[result.gap];
      // @study
      if (result.trial || questionHint) {
        title.dataset.state = 'trial';
        box.append(node('p', 'Эксперимент · ' + (result.trial || 'TALK'), 'trial'),
          node('p', result.note || questionHint));
      }
      // @end
      // @core if (result.note || questionHint) box.append(node('p', result.note || questionHint));
      if (result.polite) {
        const row = node('div', '', 'roles');
        part(row, 'Вежливость', result.polite);
        box.append(row);
      }
      const noTimes = child && !child.shared && !main.time && !child.time;
      if (main?.who?.supplied || child?.who?.supplied) {
        box.append(node('p', 'Вы указали одного собеседника на «ты». Подразумевается «а». В тексте этого слова нет.'));
        switchMode('Убрать подсказку', false);
      }
      if (preface) {
        const row = node('div', '', 'roles');
        part(row, preface.word === 'ла' ? 'Подтверждение' : 'Опровержение', preface);
        box.append(row, node('p', 'Это отдельный ответ. Предыдущий вопрос неизвестен.'));
      }
      if (address) {
        const row = node('div', '', 'roles');
        part(row, address.word === 'мали' ? 'Приветствие' : address.word === 'малу' ? 'Благодарность' : 'Обращение', address);
        box.append(row);
      }
      if (main) describe(box, main, noTimes, result.ask, result.gap);
      if (child) {
        const frame = node('div', '', 'nested');
        const label = kind === 'pair' ? 'Отдельный вопрос' : kind === 'contrast' ? 'Вторая часть'
          : child.question || child.ask ? 'Вопрос внутри мысли' : child.relative ? 'Какой человек'
          : main.modal ? 'Зависимое действие' : 'Содержание мысли';
        frame.append(node('b', label));
        if (result.frame) {
          part(frame, 'Начало рамки', result.frame.open);
          frame.append(node('p', 'Участник хочет хотеть. Второе «ми» называет то, чего он хочет.'));
        }
        if (result.joint) part(frame, 'Союз', result.joint);
        describe(frame, child, noTimes);
        if (result.frame) part(frame, 'Конец рамки', result.frame.close);
        if (complete) frame.append(node('p', 'Считаем реплику законченной. Последнее «эт» опущено.'));
        box.append(frame);
        if (noTimes) box.append(node('p', 'В обеих частях время без частицы.'));
      }
      if (answer) {
        const label = answer.word === 'ла' ? 'Подтверждение' : 'Опровержение';
        const row = node('div', '', 'roles');
        part(row, label, answer);
        let explanation = 'Без вопроса нельзя восстановить, к чему относится ответ.';
        if (main) {
          const first = main.moment || (main.who.supplied ? (main.negative || main.verb) : main.who);
          const subject = phrase.value.slice(first.start, main.question.start).trimEnd();
          explanation = (answer.word === 'ла' ? '«Ла» подтверждает' : '«Ли» отвергает') +
            ' «' + subject + '» целиком' + (main.negative || main.objectNegative ? ', включая отрицание.' : '.');
        }
        const detail = node('p', explanation);
        if (main?.replyCoverage)
          detail.append(' Охват в ответе — ' + quantityMeaning(main, main.replyCoverage) + '.');
        box.append(row, detail);
      }
    } catch {
      title.dataset.state = 'outside';
      title.textContent = 'Разбор фразы недоступен. Проверка слов работает.';
      box.replaceChildren();
    }
  }
  function roleRow(tokens, parts) {
    const row = node('div', '', 'roles');
    for (const [label,i,j] of parts) {
      const {start} = tokens[i], {end} = tokens[j];
      const button = node('button', '');
      const source = node('span', phrase.value.slice(start,end));
      source.translate = false;
      button.append(node('small', label), source);
      button.onclick = () => reveal(start,end);
      row.append(button);
    }
    return row;
  }
  function showExtra(tokens) {
    const title = $('syntaxTitle'), box = $('syntax');
    if (!['outside','group'].includes(title.dataset.state) || !tokens.length) return;
    const matches = [];
    // @study
    for (const {read, trial} of readers) {
    // @end
    // @core for (const read of readers) {
      try {
        const found = read(tokens);
        // @study
        if (found) matches.push({...found,trial});
        // @end
        // @core if (found) matches.push(found);
      } catch {
        // An optional reader must not interrupt typing or hide the dictionary.
      }
    }
    if (!matches.length) return;
    if (matches.length > 1) {
      box.append(node('p', 'Есть несколько разборов. Уточните фразу или добавьте контекст.'));
      return;
    }
    // @study
    const {parts,notes,kind,trial} = matches[0];
    if (trial && !$('experiments').checked) {
      box.append(node('p', 'Для этой записи есть пробное правило. Включите эксперименты справочника.'));
      return;
    }
    // @end
    // @core const {parts,notes,kind} = matches[0];
    const group = kind === 'group';
    const existing = group && title.dataset.state === 'group';
    const row = roleRow(tokens, parts);
    if (!existing) {
      const choice = box.querySelector('[data-context="single"]');
      box.replaceChildren(row);
      if (group && choice) box.append(choice);
    } else {
      // The first reader already identifies the fragment and its missing context.
      const old = box.querySelector('.roles');
      if (old) old.replaceWith(row);
      else box.prepend(row);
    }
    // @study
    title.dataset.state = trial ? 'trial' : group ? 'group' : 'ok';
      title.textContent = trial ? (kind === 'question' ? 'Эксперимент · вопрос' : 'Эксперимент · сообщение')
        : group ? 'Группа без контекста' : 'Сообщение';
    // @end
    // @core title.dataset.state = group ? 'group' : 'ok';
    // @core title.textContent = {group:'Группа без контекста', open:'Открытый вопрос', answer:'Короткий ответ',
    // @core   pair:'Сообщение и вопрос', sequence:'Две фразы'}[kind] || 'Сообщение';
    for (const note of notes) box.append(node('p',note));
    if (group && !existing) box.append(node('p','Чтобы понять роль этой группы в разговоре, нужен контекст.'));
  }
  // @core function extend(tokens, recognised) {
  // @core   const title = $('syntaxTitle'), box = $('syntax');
  // @core   const prior = title.dataset.state;
  // @core   const context = box.querySelector('[data-context="single"]');
  // @core   const map = window.inputTurns?.mapLink?.(tokens);
  // @core   const found = recognised ? {result:recognised} : context || prior==='group' && !map?.exact ? null : complete.parse(tokens,prior);
  // @core   if (found?.result) {
  // @core     const {parts, kind, notes} = found.result;
  // @core     title.dataset.state = kind==='group' ? 'group' : 'ok';
  // @core     title.textContent = {group:'Группа без контекста',open:'Открытый вопрос',answer:'Короткий ответ',
  // @core       sequence:'Несколько предложений',question:'Вопрос',directive:'Побуждение',
  // @core       interjection:'Бранное междометие',greeting:'Обращение'}[kind] || 'Сообщение';
  // @core     box.replaceChildren(roleRow(tokens,parts));
  // @core     for (const note of notes) box.append(node('p',note));
  // @core     if (recognised?.restored || found.result.expanded)
  // @core       box.append(node('p','Развёртка написанной фразы'),node('b',recognised?.restored || found.result.expanded));
  // @core     if (found.result.reply?.full)
  // @core       box.append(node('p','Полный ответ'),node('b',found.result.reply.full));
  // @core   }
  // @core   if (map && title.dataset.state!=='group') {
  // @core     const link = node('a','Открыть карту мысли ↗');
  // @core     link.href = map.href;
  // @core     link.target = '_blank';
  // @core     link.rel = 'noopener';
  // @core     if (title.dataset.state !== 'ok') {
  // @core       title.dataset.state = 'outside';
  // @core       title.textContent = 'За границей разбора';
  // @core       box.replaceChildren(node('p', map.exact
  // @core         ? 'Эта фраза есть на карте мысли. Здесь проверены только слова и границы рамок.'
  // @core         : 'Здесь проверены только слова и границы рамок. На карте мысли есть пример с таким словом.'));
  // @core     }
  // @core     box.append(link);
  // @core   }
  // @core   const option=found?.suggestion;
  // @core   if (!option || title.dataset.state!=='ok') return;
  // @core   if (option.short) {
  // @core     const beats=s=>s.match(/[аэиоу]/gu).length;
  // @core     box.append(node('p','Краткая форма для речи'),node('b',option.short),node('p','Гласные доли'),
  // @core       node('b',beats(option.text)+' → '+beats(option.short)));
  // @core   }
  // @core   box.append(node('p','Развёртка написанной фразы'),node('b',option.full || option.expanded));
  // @core   const lesson = node('a','Проверить краткость ↗');
  // @core   lesson.href = '../Краткость.html#speech';
  // @core   box.append(node('p',''),lesson);
  // @core }
  function render() {
    const text = phrase.value;
    $('items').replaceChildren();
    $('writing').replaceChildren();
    $('syntax').replaceChildren();
    $('syntaxTitle').textContent = '';
    delete $('syntaxTitle').dataset.state;
    $('status').textContent = '';
    $('totals').textContent = '';
    $('fatal').textContent = '';
    let tokens;
    // @core let scene;
    try {
      const speech = $('speech').checked;
      const source = forParser(text, speech);
      // @core if (conversation && source.length<=4096) {
      // @core   try { scene=conversation.read(text,speech); }
      // @core   catch { scene={error:'Этот отрывок пока не разбирается целиком.'}; }
      // @core   tokens=scene?.tokens;
      // @core }
      tokens ||= check(source, speech);
      for (const token of tokens) {
        if (token.error === 'Вне вставки нужна кириллица. Для имени используйте ‹…›.')
          token.error = 'Для каждого слова используйте латиницу или кириллицу Laiu. Для имени используйте ‹…›.';
      }
    } catch (e) {
      $('fatal').textContent = e.message;
      return;
    }
    let expanded;
    try {
      // @core if (!scene)
      expanded = compact?.(tokens);
    }
    catch { compact = undefined; }
    if (expanded && expanded.family !== 'goal') {
      const t = tokens[expanded.index];
      if (t.source && t.source !== 'Грамматика')
        t.notes.push('В подключённом наборе есть и другое чтение. Сверьте значение «' + t.gloss + '».');
      t.source = 'Грамматика';
      t.gloss = {inside:'Множественное число и «внутри»',degree:'Очень',phase:'Показатель и глагол'}[expanded.family];
      delete t.error;
    }
    // @core const recognised = !scene && !expanded && complete?.recognise(tokens);
    const preview = document.createDocumentFragment();
    const rows = document.createDocumentFragment();
    // @study
    let end = 0, beats = 0, known = 0, grammar = 0, samples = 0, errors = 0;
    // @end
    // @core let end = 0, beats = 0, known = 0, grammar = 0, errors = 0;
    for (const t of tokens) {
      if (t.source || t.error || t.notes.length) rows.append(item(t));
      if (t.error) errors++;
      if (!t.source) continue;
      if (t.source === 'Атлас') known++;
      else if (t.source === 'Грамматика') grammar++;
      // @study
      else samples++;
      // @end
      beats += ((/^[0-9]+$/.test(t.word) && t.gloss || t.word).match(/[аиоуэ]/gu) || []).length;
      const span = node('span', t.raw, 'glyph');
      span.translate = false;
      preview.append(text.slice(end, t.start), span);
      end = t.end;
    }
    preview.append(text.slice(end));
    $('writing').append(preview);
    $('items').append(rows);
    $('totals').textContent = !text.trim() ? 'Начните писать или выберите пример.'
      : 'Слов из Атласа ' + known + (grammar ? ' · По правилу ' + grammar : '') +
        // @study
        ' · Проб ' + samples + ' · Отказов ' + errors + ' · Долей ' + beats;
        // @end
        // @core ' · Без разбора ' + errors + ' · Долей ' + beats;
    // @core if (scene) {conversation.show(scene);return;}
    if (tokens.some(t => stock[t.word]?.lexicalOnly)) {
      $('syntaxTitle').dataset.state = 'outside';
      $('syntaxTitle').textContent = 'За границей разбора';
      $('syntax').append(node('p', 'Здесь доступны словарные значения. Для всей фразы пока нет проверенной схемы.'));
    } else {
      showSyntax(tokens, false, expanded);
      if (!expanded) showExtra(tokens);
    }
    // @core if (!expanded && complete) {
    // @core   extend(tokens,recognised);
    // @core   if (!recognised && $('syntaxTitle').dataset.state==='outside' &&
    // @core       !$('syntax').querySelector('[data-context]') && complete.withListener(tokens)) {
    // @core     const choice = node('button','Обращаюсь на «ты»','where');
    // @core     choice.dataset.context='single';
    // @core     choice.onclick=()=>extend(tokens,complete.recognise(tokens,true));
    // @core     $('syntax').append(choice);
    // @core   }
    // @core }
    if (!expanded && compact) {
      let options;
      try { options = compact.suggestions(tokens); }
      catch { return; }
      // @core if (complete?.brief?.suggestions) options.push(...complete.brief.suggestions(tokens));
      if (!options.length) return;
      const title = $('syntaxTitle'), box = $('syntax');
      if (title.dataset.state !== 'ok') {
        const {kind,family} = options[0];
        box.replaceChildren();
        title.textContent = kind === 'group' ? 'Именная группа' : 'Полная запись';
        title.dataset.state = kind === 'group' ? 'group' : 'ok';
        if (family === 'inside')
          box.append(roleRow(tokens, [['Кто или что внутри',0,0],['Где',1,2]]));
        if (family === 'degree')
          box.append(roleRow(tokens, kind === 'group'
            ? [['Степень',0,0],['Признак',1,1],['Имя',2,2]]
            : [['Кто или что',0,0],['Связка',1,1],['Степень',2,2],['Признак',3,3]]));
        if (kind === 'group')
          box.append(node('p', 'Для роли этой группы в разговоре нужен контекст.'));
      }
      const last = tokens.at(-1).raw;
      const ending = ['.', '?', '!'].includes(last) ? last : '';
      box.append(node('p', options.length === 1 ? 'Можно короче' : 'Выберите одно сокращение'));
      for (const {short,saved} of options) {
        const note = node('p', '');
        note.append(node('b', short.join(' ').replace(' ,', ',') + ending),
          ' · на ' + saved + (saved === 1 ? ' долю' : ' доли') + ' короче');
        box.append(note);
      }
    }
  }
  function replace(value, edit=false) {
    if (phrase.value && (edit || backup === undefined))
      backup = {text:phrase.value, example, previous:backup};
    $('restore').hidden = backup === undefined;
    example = edit ? undefined : value;
    phrase.value = edit ? value : display(value);
    render();
    reveal(phrase.value.length, phrase.value.length);
  }
  // @study
  function configure(pud) {
    check = api.prepare(stock, trials, pud);
  // @end
  // @core function configure() {
  // @core   check = api.prepare(stock);
    try { compact = window.inputShort?.prepare(stock); }
    catch { compact = undefined; }
    try { syntax = window.inputSyntax?.prepare(stock); }
    catch { syntax = undefined; }
    // @study
    try { dialogue = syntax && trials && window.inputDialogue?.prepare(stock,syntax); }
    // @end
    // @core try { dialogue = syntax && window.inputDialogue?.prepare(stock,syntax); }
    catch { dialogue = undefined; }
    // @study
    $('dialogueMode').hidden = !dialogue;
    if (!dialogue) $('dialogue').checked = false;
    // @end
    readers = [];
    // @core try { complete = window.inputComplete?.prepare(stock); }
    // @core catch { complete = undefined; }
    // @study
    for (const [name,trial,method = 'prepare'] of [
        ['Numbers'],['Relations'],['Roles'],['Links'],['Restrict',true],['Feelings',true],['Links',true,'prepareMay'],
        ['Syntax',true,'prepareNominalDegree']
    ]) {
      try {
        const read = window['input' + name]?.[method]?.(stock);
        if (read) readers.push({read,trial});
    // @end
    // @core for (const name of ['Numbers','Relations','Roles','Links','Turns']) {
    // @core   try {
    // @core     const read = window['input' + name]?.prepare?.(stock);
    // @core     if (read) readers.push(read);
      } catch { /* Other independent constructions are still available. */ }
    }
    // @study
    $('experimentMode').hidden = !readers.some(r => r.trial);
    if ($('experimentMode').hidden) $('experiments').checked = false;
    // @end
    // @core try {
    // @core   conversation=window.inputTalk?.view({stock,check,syntax:dialogue||syntax,readers,complete,compact,render,replace,roleRow,node,forParser});
    // @core } catch { conversation=undefined; $('talkControls').hidden=true; }
    // @core $('count').textContent = 'Форм в Атласе · ' + Object.keys(stock).length;
    // @study
    $('count').textContent = Object.keys(stock).length + ' форм Атласа';
    $('detach').hidden = !pud;
    // @end
    render();
  }
  async function font() {
    const name = $('font').value;
    document.documentElement.style.setProperty('--writing-font', name);
    $('fontState').textContent = '';
    try {
      if (!(await document.fonts.load('36px ' + name, 'киив')).length) throw Error();
    } catch {
      if ($('font').value === name)
        $('fontState').textContent = 'Шрифт не открылся. Сверяйте текст в поле ввода.';
    }
  }

  $('copy').onclick = async () => {
    const text = phrase.value;
    if (!text) return;
    try {
      await navigator.clipboard.writeText(text);
      if (phrase.value === text) $('status').textContent = 'Скопирован исходный текст.';
    } catch {
      if (phrase.value !== text) return;
      reveal(0, text.length);
      $('status').textContent = 'Текст выделен. Выберите «Копировать» или нажмите Ctrl+C.';
    }
  };
  $('clear').onclick = () => replace('');
  $('sample').onchange = e => {
    if (e.target.value) replace(e.target.value);
    e.target.selectedIndex = 0;
  };
  $('restore').onclick = () => {
    example = backup.example;
    phrase.value = example === undefined ? backup.text : display(example);
    backup = backup.previous;
    $('restore').hidden = backup === undefined;
    render();
    reveal(phrase.value.length, phrase.value.length);
  };
  if (!api || !stock) {
    $('fatal').textContent = 'Проверка недоступна. Откройте страницу из полной папки проекта вместе с Атласом.';
    return;
  }
  for (const key of api.alphabet + ' ‹›?') {
    const button = node('button', key === ' ' ? 'Пробел' : key);
    if (api.alphabet.includes(key)) {
      const glyph = node('span', key, 'glyph');
      glyph.setAttribute('aria-hidden', 'true');
      button.replaceChildren(glyph);
      button.translate = false;
      button.setAttribute('aria-label', key);
    }
    button.onclick = () => {
      phrase.setRangeText(display(key), phrase.selectionStart, phrase.selectionEnd, 'end');
      phrase.focus();
      phrase.dispatchEvent(new Event('input'));
    };
    $('keys').append(button);
  }
  function updateLanguage() {
    for (const key of $('keys').querySelectorAll('button[aria-label]'))
      key.setAttribute('aria-label', display(key.textContent));
    if (example === undefined || phrase.value === display(example)) return;
    const {selectionStart, selectionEnd, selectionDirection} = phrase;
    phrase.value = display(example);
    phrase.setSelectionRange(selectionStart, selectionEnd, selectionDirection);
    if (check) render();
  }
  window.addEventListener('laiu-language', updateLanguage);
  // @study
  $('terms').onchange = async e => {
    const file = e.target.files[0];
    if (!file) return;
    const id = ++fileRequest;
    e.target.value = '';
    $('loadState').textContent = 'Читаем файл…';
    try {
      if (file.size > api.maxFile) throw Error('Размер файла превышает 1 МиБ.');
      const text = new TextDecoder('utf-8', {fatal:true}).decode(await file.arrayBuffer());
      if (id !== fileRequest) return;
      const {words, archived} = api.readTerms(text);
      configure(words);
      $('loadState').textContent = 'Проб PUD подключено — ' + words.size +
        '. Значения Атласа сохранены.' + (archived ? ' Снятое «вэну» пропущено.' : '');
    } catch (error) {
      if (id === fileRequest) $('loadState').replaceChildren(
        ...messages('Файл не подключён. Предыдущий набор сохранён.', error.message));
    }
  };
  $('detach').onclick = () => {
    fileRequest++;
    configure();
    $('loadState').textContent = 'PUD отключён.';
  };
  // @end
  $('speech').onchange = render;
  // @study
  $('dialogue').onchange = render;
  $('experiments').onchange = render;
  // @end
  $('font').onchange = font;
  phrase.oninput = () => {
    example = undefined;
    backup = undefined;
    $('restore').hidden = true;
    render();
  };
  // @study
  if (!trials) $('loadState').textContent = 'Проверка проб недоступна. Подключён только Атлас.';
  // @end
  // Only prefill an untouched editor on opening a link. Never react to
  // hash changes while editing or switch modes from a URL.
  if (phrase.value === phrase.defaultValue && location.hash.startsWith('#example=') && location.hash.length <= 2048) {
    try {
      const text = forParser(decodeURIComponent(location.hash.slice('#example='.length)), false);
      const breaks = new URLSearchParams(location.search).get('conversation')==='1' ? '\n' : '';
      if (text.trim() && text.length <= 256 && [...text].every(c => (api.alphabet + ' ,.?!' + breaks).includes(c)))
        example = phrase.value = text;
    } catch { /* An incomplete link leaves the default example in place. */ }
  }
  updateLanguage();
  configure();
  font();
})();
