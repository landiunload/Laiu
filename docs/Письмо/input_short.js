// Undo one optional contraction in a complete phrase. No inferred addressee.
// The ordinary syntax reader handles explicit forms. This one returns the
// restored words, the input span to highlight and the kind of construction.
window.inputShort = (() => {
  'use strict';
  const motion = new Set(['ки','ру','роки']);
  const question = new Set(['эм','лам','лим']);
  const time = new Set(['ло','лэ','лу']);
  const nominal = new Set(['-ур','-ас','-ив','-ум','-ри','-эвэ','-ал','-ам']);
  function prepare(stock) {
    const s = window.shortSeams.prepare(stock);
    const roots = new Set(Object.values(stock).filter(d => d.op === '-ун').map(d => d.base));
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w]?.group);
    const clear = w => person(w) && w === s.reduced(w);
    // HighDegree uses precisely the roots with a recorded length degree.
    const graded = new Set(Object.values(stock).filter(d => d.op === 'долгота').map(d => d.base));
    const adjective = w => graded.has(w) && stock[w]?.group === 'Прилагательные';
    const noun = w => roots.has(w) || nominal.has(stock[w]?.op);
    const baseNoun = w => roots.has(w) || (stock[w]?.op === '-ам' && roots.has(stock[w].base));

    function groupOrDegree(ws) {
      const [x,y,z] = ws;
      if (ws.length === 2 && s.groups.has(x) && baseNoun(y) && s.inside(x,y))
        return {family:'inside',kind:'group',full:[s.groups.get(x)+'ам','ин',y],index:0};
      if (ws.length !== 3 || !ws.includes('мав') || !s.degreeEligible ||
          !s.degree(x,y) || !s.degree(y,z)) return;
      if (z === 'мав' && clear(x) && adjective(y))
        return {family:'degree',kind:'statement',full:[x,'ри','ааму',y],index:2};
      if (y === 'мав' && adjective(x) && noun(z))
        return {family:'degree',kind:'group',full:['ааму',x,z],index:1};
    }

    function movement(ws, marker) {
      const who = ws[0];
      if (!person(who)) return;
      let i = 1;
      const take = word => ws[i] === word ? ws[i++] : undefined;
      const request = take('мо');
      take('ли');
      const index = i;
      const joined = s.phases.get(ws[i]);
      if (joined) {
        const [operator,verb] = joined;
        if (request || !clear(who) || !motion.has(verb) || (marker && marker !== 'эм') ||
            !s.phase(ws[i-1],ws[i]) || (ws[i+1] && !s.phase(ws[i],ws[i+1]))) return;
        ++i;
        if (time.has(ws[i])) ++i;
        take('ка');
        if (['куа','ин','эн'].includes(ws[i]) && ['ти','тив','там'].includes(ws[i+1])) i += 2;
        if (i !== ws.length - Number(!!marker)) return;
        const full = ws.slice();
        full.splice(index,1,operator,verb);
        return {family:'phase',kind:marker ? 'question' : 'statement',full,index};
      }
      if (stock[who].alias || (request && (marker || !['а','аа','ааа','ила'].includes(who)))) return;
      take('тиа') || take('нэо');
      if (!motion.has(ws[i++])) return;
      if (time.has(ws[i])) {
        if (request && ws[i] === 'ло') return;
        ++i;
      }
      take('ка');
      const place = ws[i];
      if (i + 1 + Number(!!marker) !== ws.length ||
          !(['ти','тив','там'].includes(place) || (request && ['сок','или'].includes(place))) ||
          !s.goal(ws[i-1],place) || (marker && !s.goal(place,marker))) return;
      const full = ws.slice();
      full.splice(i,0,'куа');
      return {family:'goal',kind:marker ? 'question' : request ? 'request' : 'statement',full,index:i};
    }

    function parse(tokens) {
      if (tokens.length < 2 || tokens.length > 10) return;
      const punctuation = ['.','?'].includes(tokens.at(-1).raw) ? tokens.at(-1).raw : '';
      const body = punctuation ? tokens.slice(0,-1) : tokens;
      if (body.some(t => !t.word || stock[t.word]?.lexicalOnly)) return;
      const ws = body.map(t => t.word);
      const marker = question.has(ws.at(-1)) ? ws.at(-1) : null;
      if ((punctuation && !!marker !== (punctuation === '?')) || !s.safe(ws)) return;
      const result = groupOrDegree(ws) || movement(ws,marker);
      if (!result || body.some((t,i) => (t.error || t.source !== 'Атлас') && i !== result.index)) return;
      return result;
    }

    // Generate one local edit at a time. Display it only when the independent
    // short reader restores the exact source. Never guess a shared possessor.
    parse.suggestions = tokens => {
      if (tokens.length < 3 || tokens.length > 11) return [];
      const end = ['.','?'].includes(tokens.at(-1).raw) ? [tokens.at(-1)] : [];
      const body = tokens.slice(0,tokens.length-end.length);
      if (body.some(t => t.error || t.source !== 'Атлас')) return [];
      const words = body.map(t => t.word);
      const choices = [];
      function tryWords(short) {
        const candidate = short.map(word => ({word, raw:word, source:stock[word] ? 'Атлас' : undefined}));
        const restored = parse(candidate.concat(end));
        if (restored && restored.full.join(' ') === words.join(' ')) {
          const beats = ws => ws.join('').match(/[аиоуэ]/gu).length;
          const saved = beats(words) - beats(short);
          if (saved > 0) choices.push({short,kind:restored.kind,family:restored.family,saved});
        }
      }
      const [x,y,z,t] = words;
      if (words.length === 3 && y === 'ин' && x.endsWith('ам'))
        tryWords([x.slice(0,-2)+'ман',z]);
      if (words.length === 4 && y === 'ри' && z === 'ааму') tryWords([x,t,'мав']);
      if (words.length === 3 && x === 'ааму') tryWords([y,'мав',z]);
      const i = y === 'ли' ? 2 : 1;
      if (['нэо','ролу'].includes(words[i]) && motion.has(words[i+1])) {
        const prefix = words[i] === 'нэо' ? 'нон' : 'рун';
        tryWords([...words.slice(0,i),prefix+words[i+1],...words.slice(i+2)]);
      }
      const goal = words.indexOf('куа');
      if (goal > 1) tryWords([...words.slice(0,goal),...words.slice(goal+1)]);
      return choices;
    };
    return parse;
  }
  return {prepare};
})();
