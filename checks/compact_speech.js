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
