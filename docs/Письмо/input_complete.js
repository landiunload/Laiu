// Compare independent clauses with a distributive list of direct objects.
window.speechCodec = function speechCodec({clear, verbs, nouns, times}) {
  const forms = new Map(Object.entries(clear));
  const ordinary = new Map([...forms].map(([key, value]) => [value, key]));
  const normalize = word => ordinary.get(word) ?? word;
  const spell = word => forms.get(word) ?? word;
  const persons = [...new Set([...forms.keys(), ...forms.values()])];
  const objects = new Set([...forms.keys(), ...nouns]);
  const limit = 4;
  const beats = text => text.replace(/[^аэиоу]/g, '').length;
  const collapse = text => text.replace(/(.)\1+/gu, '$1');

  function same(a, b) {
    return a.length === b.length && a.every((c, i) => c.who === b[i].who &&
      c.verb === b[i].verb && c.time === b[i].time && c.obj === b[i].obj && !c.negative);
  }

  // Read each predicate afresh. Only the subject can survive the conjunction.
  function readClauses(words) {
    const row = [];
    let who;
    for (const part of words.split(' на ')) {
      const group = part.split(' ').map(normalize);
      if (forms.has(group[0])) who = group.shift();
      if (!who || row.length >= limit || group.length < 2 || group.length > 3) return null;
      const obj = group.pop();
      const [verb, time = ''] = group;
      if (!verbs.includes(verb) || !times.includes(time) || !objects.has(obj)) return null;
      row.push({who, verb, time, obj});
    }
    return row.length >= 2 ? row : null;
  }

  // Parse the proposed string without access to the original clauses.
  function readList(words) {
    const [who, verb, ...parts] = words.map(normalize);
    if (!forms.has(who) || !verbs.includes(verb)) return null;
    const time = times.includes(parts[0]) ? parts.shift() : '';
    if (parts.length < 3 || parts.length > 2 * limit - 1 || parts.length % 2 === 0) return null;
    const row = [];
    const seen = new Set([who]);
    for (let i = 0; i < parts.length; i += 2) {
      const obj = parts[i];
      if ((i && parts[i-1] !== 'на') || !objects.has(obj) || seen.has(obj)) return null;
      seen.add(obj);
      row.push({who, verb, time, obj});
    }
    return row;
  }

  function render(row, shared) {
    return row.map(({who, verb, time, obj}, i) =>
      [shared && i ? '' : spell(who), verb, time, spell(obj)].filter(Boolean).join(' ')
    ).join(' на ');
  }

  function readActions(words) {
    const [who, start, ...body] = words.map(normalize);
    if (!forms.has(who) || start !== 'тэ' || body.pop() !== 'эт') return null;
    const seen = new Set([who]);
    const row = [];
    let verb, time = '', heads = 0;
    for (let i = 0; i < body.length;) {
      if (row.length && body[i++] !== 'на') return null;
      if (verbs.includes(body[i])) {
        if (verb === body[i]) return null;
        verb = body[i++];
        heads++;
        if (!row.length && times.includes(body[i])) time = body[i++];
      }
      const obj = body[i++];
      if (!verb || !objects.has(obj) || seen.has(obj)) return null;
      seen.add(obj);
      row.push({who, verb, time, obj});
    }
    return heads >= 2 && heads < row.length && row.length <= limit ? row : null;
  }

  // Compile lexical choices, never complete answers. Blank subject and missing
  // time are separate transitions. No word boundaries reach this decoder.
  const lexicon = words => words.map(word => [normalize(word), collapse(word)]);
  const subjects = lexicon(persons);
  const optionalSubjects = lexicon([...persons, '']);
  const polarity = lexicon(['', 'ли']);
  const predicates = lexicon(verbs);
  const tenses = lexicon(times);
  const targets = lexicon([...persons, ...nouns]);
  const conjunction = lexicon(['на']);
  const opening = lexicon(['тэ']);
  const closing = lexicon(['эт']);

  function* readings(signal) {
    function* take(pos, choices) {
      for (const [word, sound] of choices) {
        // A whole one-vowel word can merge with the previous sound.
        const key = pos && sound[0] === signal[pos-1] ? sound.slice(1) : sound;
        if (signal.startsWith(key, pos)) yield [word, pos + key.length];
      }
    }

    function* actions(pos, who, priorTime = '') {
      for (const [negative, b] of take(pos, polarity))
        for (const [verb, c] of take(b, predicates))
          for (const [time, d] of take(c, tenses))
            for (const [obj, end] of take(d, targets)) {
              if (obj === who && (who === 'и' || who === 'а')) continue;
              yield [{who, verb, time: time || priorTime, obj, negative}, end];
            }
    }

    function* clauses(pos, previous) {
      for (const [actor, a] of take(pos, previous ? optionalSubjects : subjects))
        yield* actions(a, actor || previous);
    }

    function* framed(row, pos) {
      if (row.length >= 2) {
        for (const [, end] of take(pos, closing)) if (end === signal.length) yield row;
      }
      if (row.length === limit) return;
      const prior = row[row.length-1];
      for (const [, start] of take(pos, conjunction)) {
        for (const [clause, end] of actions(start, prior.who, prior.time))
          yield* framed([...row, clause], end);
        if (!prior.negative) {
          for (const [obj, end] of take(start, targets))
            if (obj !== prior.who && obj !== prior.obj)
              yield* framed([...row, {...prior, obj}], end);
        }
      }
    }

    function* more(row, pos, list) {
      if (pos === signal.length && row.length >= 2) yield row;
      if (row.length === limit) return;
      for (const [, start] of take(pos, conjunction)) {
        if (list) {
          for (const [obj, end] of take(start, targets)) {
            if (obj !== row[0].who && !row.some(c => c.obj === obj))
              yield* more([...row, {...row[0], obj}], end, true);
          }
        } else {
          for (const [clause, end] of clauses(start, row[row.length-1].who))
            yield* more([...row, clause], end, false);
        }
      }
    }

    for (const [first, pos] of clauses(0)) {
      yield* more([first], pos, false);
      if (!first.negative && first.who !== first.obj) yield* more([first], pos, true);
    }
    for (const [who, pos] of take(0, subjects))
      for (const [, start] of take(pos, opening))
        for (const [first, end] of actions(start, who)) yield* framed([first], end);
  }

  function sentence(input) {
    if (typeof input !== 'string' || input.length > 160) return null;
    const text = input.toLowerCase().replace(/[\p{White_Space}\u001c-\u001f]+/gu, ' ').replace(/^ | $/g, '');
    return {text: text.replace(/ ?\.$/, ''), period: text.endsWith('.') ? '.' : ''};
  }

  function convert(full, framed) {
    const source = sentence(full);
    if (!source) return null;
    const {text, period} = source;
    const original = readClauses(text);
    if (!original) return null;
    const {who, verb, time} = original[0];
    const words = [spell(who), framed && 'тэ', verb, time, spell(original[0].obj)].filter(Boolean);
    for (let i = 1; i < original.length; i++) {
      words.push('на');
      if (framed && original[i].verb !== original[i-1].verb) words.push(original[i].verb);
      words.push(spell(original[i].obj));
    }
    if (framed) words.push('эт');
    const row = framed ? readActions(words) : readList(words);
    if (!row || !same(original, row)) return null;
    if (words.some((w, i) => i && words[i-1].endsWith(w[0]))) return null;
    const short = words.join(' ');
    if (beats(short) >= Math.min(beats(text), beats(render(original, true)))) return null;
    let found = false;
    for (const alternative of readings(collapse(words.join('')))) {
      if (!same(alternative, row)) return null;
      found = true;
    }
    return found ? {short: short + period, expanded: render(row, false) + period} : null;
  }
  const shorten = full => convert(full, false);
  shorten.actions = full => convert(full, true);
  // Written interpretation only. Returning a reading is not a recommendation
  // to say it aloud. The forward conversions also test the lossy channel.
  shorten.expand = input => {
    const source = sentence(input);
    if (!source) return null;
    const words = source.text.split(' ');
    const row = readList(words) ?? readActions(words);
    return row ? render(row, false) + source.period : null;
  };
  return shorten;
};
// Optional written display. Never convert a whole multi-block number to a JS Number.
window.numberCodec = function numberCodec(places) {
  const invalid = message => { throw new RangeError(message); };
  const decimal = Object.create(null);
  const word = Object.create(null);
  for (const [label, value] of Object.entries(places)) {
    if (!/^[аэиоупбтквсмнрл]+$/.test(label) || label === 'па' ||
        !Number.isInteger(value) || !/^(?:0|[1-9]0{0,6})$/.test(String(value)) || word[value]) {
      invalid('Invalid place vocabulary');
    }
    decimal[label] = String(value);
    word[value] = label;
  }
  if (Object.keys(word).length !== 64) invalid('Incomplete place vocabulary');

  function spell(digits) {
    if (!/^(?:0|[1-9][0-9]{0,6})$/.test(digits)) invalid('Invalid decimal block');
    if (digits === '0') return word[0];
    const terms = [];
    for (let i = 0; i < digits.length; i++) {
      if (digits[i] !== '0') terms.push(word[digits[i].padEnd(digits.length - i, '0')]);
    }
    return terms.join(' ');
  }

  function block(terms, encode) {
    if (!terms.length || terms.length > 7) invalid('Invalid number of places');
    if (!encode && terms.length === 1 && /^[0-9]/.test(terms[0])) return spell(terms[0]);
    // Fill each place once, leaving the skipped digits at zero.
    const digits = Array(7).fill('0');
    let previous = -1;
    for (const label of terms) {
      const place = decimal[label];
      if (!place || (place === '0' && terms.length !== 1)) invalid('Expected place words');
      const index = 7 - place.length;
      if (index <= previous) invalid('Places must descend');
      digits[index] = place[0];
      previous = index;
    }
    const short = digits.join('').replace(/^0+(?=[0-9])/, '');
    return encode && short.length < terms.join('').length ? short : terms.join(' ');
  }

  function convert(text, encode) {
    if (typeof text !== 'string' || !text.trim() || text.includes('  ')) invalid('Invalid Laiu text');
    const tokens = text.match(/‹[A-Z][A-Za-z0-9]*(?:[-' ][A-Za-z0-9]+)*›|[аэиоупбтквсмнрл]+|[0-9]+|[ «».,()!?—]/g);
    if (!tokens || tokens.join('') !== text) invalid('Unsupported character or malformed name');
    const output = [];
    let terms = [];
    let afterSeparator = false;
    let previous = '';
    const lexical = t => /^[аэиоупбтквсмнрл0-9‹]/.test(t);
    function finish() {
      output.push(block(terms, encode));
      terms = [];
    }
    // Defer spaces inside numbers so a block may shrink to one token.
    for (const token of tokens) {
      if (lexical(previous) && lexical(token)) invalid('Missing space between tokens');
      if (token === 'па') {
        if (!afterSeparator && (terms[0] === '0' || terms[0] === word[0])) invalid('Zero leading block');
        finish();
        output.push(' па ');
        afterSeparator = true;
      } else if (decimal[token] || /^[0-9]/.test(token)) {
        terms.push(token);
      } else if (token !== ' ' || !(terms.length || afterSeparator)) {
        if (terms.length || afterSeparator) {
          finish();
          if (previous === ' ') output.push(' ');
          afterSeparator = false;
        }
        output.push(token);
      }
      previous = token;
    }
    if (terms.length || afterSeparator) {
      finish();
      if (previous === ' ') output.push(' ');
    }
    const result = output.join('');
    if (/[0-9][.,][0-9]/.test(encode ? result : text)) invalid('Ambiguous numeric punctuation');
    return result;
  }
  return {compact: text => convert(text, true), expand: text => convert(text, false)};
};
// Independent readers are optional. A failed component must never disable
// dictionary lookup or the other grammars. Links are added after parsing.
window.inputComplete = (() => {
  const labels = {
    "Бранное междометие":"Expletive",
    "Пожелание":"Wish",
    "Полный ответ":"Full reply",
    "Развёртка написанной фразы":"Expansion of the written phrase",
    "Краткая форма для речи":"Spoken alternative",
    "Гласные доли":"Vowel beats",
    "Правило охватывает несколько действий с общим временем.":"Several actions share one tense here.",
    "Одинаковое отношение относится к каждому предмету по отдельности.":"The same claim holds for each object separately.",
    "Значение зависит от контекста.":"Meaning depends on context.",
    "Слово":"Word",
    "Проверить краткость ↗":"Check spoken length ↗",
    "Несколько предложений":"Several sentences",
    "Ввести свой пример":"Try your own example",
    "Открыть упражнение":"Open exercise"
  };
  function prepare(stock) {
    const optional = init => {
      try { return init(); } catch { return undefined; }
    };
    const scope = optional(() => window.inputScope.prepare(stock));
    const meaning = optional(() => window.inputMeaning.prepare(stock));
    const nominal = optional(() => window.inputNominal.prepare(stock));
    const condition = optional(() => window.inputCondition.prepare(stock));
    const composition = optional(() => window.inputComposition.prepare(stock));
    const speech = optional(() => window.speechCodec({"clear": {"и": "и", "а": "а", "у": "у", "о": "о", "э": "э", "ии": "имэ", "ила": "ила", "инэ": "инэ", "аа": "амэ", "ааа": "авэ", "уу": "умэ", "оо": "омэ", "ээ": "эмэ"}, "verbs": ["мил", "рэл", "мэло", "тим", "ро", "нэм", "пи"], "nouns": ["там", "тив", "ти", "ар", "ну", "мон", "ир", "ари"], "times": ["", "ло", "лэ", "лу"]}));
    const codec = optional(() => window.numberCodec({"нэ": 0, "кати": 1, "кити": 2, "коти": 3, "оти": 4, "ото": 5, "уки": 6, "ики": 7, "оки": 8, "ати": 9, "катим": 10, "китим": 20, "котим": 30, "отим": 40, "отом": 50, "уким": 60, "иким": 70, "оким": 80, "атим": 90, "катими": 100, "китими": 200, "котими": 300, "отими": 400, "отоми": 500, "укими": 600, "икими": 700, "окими": 800, "атими": 900, "катик": 1000, "китик": 2000, "котик": 3000, "отик": 4000, "оток": 5000, "укик": 6000, "икик": 7000, "окик": 8000, "атик": 9000, "катики": 10000, "китики": 20000, "котики": 30000, "отики": 40000, "отоки": 50000, "укики": 60000, "икики": 70000, "окики": 80000, "атики": 90000, "катил": 100000, "китил": 200000, "котил": 300000, "отил": 400000, "отол": 500000, "укил": 600000, "икил": 700000, "окил": 800000, "атил": 900000, "катили": 1000000, "китили": 2000000, "котили": 3000000, "отили": 4000000, "отоли": 5000000, "укили": 6000000, "икили": 7000000, "окили": 8000000, "атили": 9000000}));
    function alternatives(tokens) {
      if (!speech || tokens.some(t => t.error || (!t.word && t.raw!=='.'))) return;
      const text = tokens.map(t=>t.word || t.raw).join(' ').replace(/ \.$/,'.');
      const full = speech.expand(text);
      if (full) return {full};
      const pair = speech(text) || speech.actions(text);
      if (pair) return {text, ...pair};
    }
    function parse(tokens, prior) {
      if (!tokens.length || tokens.some(t=>t.error)) return;
      const suggestion = optional(() => alternatives(tokens));
      if (prior === 'ok') {
        const response = tokens.some(t=>t.raw==='?') && optional(()=>scope?.(tokens));
        return response?.reply?.full ? {result:response,suggestion} : {suggestion};
      }
      const readers = [scope,meaning,condition,nominal?.read,composition];
      for (const read of readers) {
        if (!read) continue;
        const result = optional(()=>read(tokens));
        if (result) return {result,suggestion};
      }
      if (suggestion) {
        const words = tokens.filter(t => t.word).map(t=>t.word);
        const parts = words.map((w,i) => [({на:'Соединение',тэ:'Действия одного участника',эт:'Рамка закончена',
          лу:'Время сказуемого',лэ:'Время сказуемого',ло:'Время сказуемого'})[w] ||
          (stock[w].group==='Глаголы' ? 'Сказуемое' :
           i===0 || stock[words[i+1]]?.group==='Глаголы' ? 'Действующее лицо' : 'Прямое дополнение'),i,i]);
        const actions = (suggestion.short || words.join(' ')).includes(' тэ ');
        return {result:{parts,kind:'statement',notes:[actions
          ? 'Правило охватывает несколько действий с общим временем.'
          : 'Одинаковое отношение относится к каждому предмету по отдельности.']},suggestion};
      }
    }
    function numbers(tokens) {
      // Retain original positions even for several rank words written as one
      // block. Validate the entire input before changing a single token.
      if (!codec || !tokens.some(t=>/^[0-9]+$/.test(t.word || ''))) return;
      const text = tokens.map((t,i) => (i && t.start>tokens[i-1].end ? ' ' : '') +
        (t.word || t.raw)).join('');
      if (!optional(()=>codec.expand(text))) return;
      const source=[], spans=[];
      for (const [i,t] of tokens.entries()) {
        if (!/^[0-9]+$/.test(t.word || '')) {
          source.push(t);
          spans.push(i);
          continue;
        }
        const spoken = codec.expand(t.word);
        for (const word of spoken.split(' ')) {
          source.push({word,raw:word,source:'Атлас',start:t.start,end:t.end,notes:[]});
          spans.push(i);
        }
      }
      const result = window.inputNumbers.prepare(stock)(source) || parse(source)?.result;
      if (!result) return;
      for (const t of tokens) if (/^[0-9]+$/.test(t.word || '')) {
        delete t.error;
        t.source='Грамматика';
        t.gloss=codec.expand(t.word);
      }
      return {...result,parts:result.parts.map(([label,i,j])=>[label,spans[i],spans[j]])};
    }
    const brief = optional(()=>window.inputBrief.prepare(stock));
    function listener(tokens) {
      const phrase=tokens.map(t=>t.word || t.raw);
      const vocative=nominal?.address(phrase);
      const previous=phrase.slice(0,-1).indexOf('?');
      const start=vocative || previous+1;
      const first=phrase[start], command=first==='мо';
      const end=phrase.at(-1)==='?' ? phrase.at(-2) : phrase.at(-1);
      const open=['эмкуа','эмэн','эмбо'].includes(first) && phrase.at(-1)==='?';
      if (!command && !open && (!['эм','лам','лим'].includes(end) ||
        !(stock[first]?.group==='Глаголы' || first==='ли'))) return;
      if (previous>=0 && (!open || vocative || phrase[1]!=='а')) return;
      if (phrase.slice(start).includes(',') || phrase.slice(start,-1).some(w=>['!','?','.'].includes(w))) return;
      const at=start+(open ? (phrase[start+1]==='бу'?2:1) : 0);
      if (open && !['ролу','ли','ри','ки','ру','роки','пунат','кэ','му'].includes(phrase[at])) return;
      const filled=tokens.slice();
      filled.splice(at,0,{word:'а',raw:'а',source:'Атлас'});
      const parsed=composition?.(filled);
      if (!parsed || parsed.kind!==(previous>=0?'sequence':command?'directive':open?'open':'question')) return;
      const shift=i=>i>at ? i-1 : i;
      const parts=parsed.parts.filter(([,a])=>a!==at).map(([label,a,b])=>[label,shift(a),shift(b)]);
      phrase.splice(at,0,'а');
      return {...parsed,parts,restored:phrase.join(' ').replace(/ ([,.?!])/g,'$1')};
    }
    function withListener(tokens) {
      return optional(()=>brief?.(tokens,true)) || optional(()=>listener(tokens));
    }
    function interjection(tokens) {
      const word=tokens[0]?.word;
      const act=stock[word]?.act || (word==='кэс'?'startle':word==='вэкта'?'disaster':null);
      if (!act || tokens.length>4 || tokens[0].source!=='Атлас' || tokens.some(t=>t.error)) return;
      const marks=tokens.slice(1);
      if (marks.some((t,i)=>i && marks[i-1].end!==t.start)) return;
      const tail=marks.map(t=>t.raw).join('');
      // A rhetorical protest may look like a question but does not open a question slot.
      if (tail && !/^(?:!{1,3}|[.…])$/u.test(tail) && !(act==='protest' && /^\?!{0,2}$/u.test(tail))) return;
      return {kind:'interjection',act,register:stock[word].register || 'taboo',
        parts:[['Бранное междометие',0,0]],notes:[]};
    }
    function recognise(tokens,single=false) {
      const reaction=interjection(tokens);
      if (reaction) return reaction;
      if ((tokens.length===1 || tokens.length===2 && ['.','!'].includes(tokens[1].raw)) &&
          !tokens.some(t=>t.error) && window.inputCheck.nickname(stock,tokens[0].word))
        return {kind:'greeting',parts:[['Обращение',0,0]],notes:[]};
      const decimal=optional(()=>numbers(tokens));
      if (decimal) return decimal;
      const result=single ? withListener(tokens) : optional(()=>brief?.(tokens));
      if (!result) return;
      for (const i of result.grammar || []) {
        const t=tokens[i];
        delete t.error;
        t.source='Грамматика';
        t.gloss=result.restored;
      }
      return result;
    }
    return {parse,recognise,brief,withListener,interjection,address:nominal?.address};
  }
  return {prepare,labels};
})();
