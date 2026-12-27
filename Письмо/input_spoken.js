// Spoken suggestions for a single sentence. The address and its pause are
// outside the sound comparison. Reading a written form does not certify speech.
window.inputSpoken = (() => {
  'use strict';
  const labels = {
    "Обращение к одному собеседнику":"Address to one listener",
    "Приветствие":"Greeting",
    "При обращении к одному собеседнику перед глагольной группой восстанавливается «а».":"When addressing one listener, restore a before the verb phrase.",
    "Действует собеседник. Начальное слово по-прежнему спрашивает о месте или участнике.":"The listener acts. The opening word still asks about a place or a participant.",
    "В обращении к одному собеседнику перед «мо» можно вернуть «а».":"When addressing one listener, a can be restored before mo.",
    "Наречие уже задаёт время движения. В развёртке оно повторено частицей после глагола.":"The adverb already specifies when the movement occurs. The expansion repeats that tense after the verb.",
    "Для речи сохраните чёткие границы и долготу. Однозначность слитного звучания здесь не подтверждена.":"Keep word boundaries and length clear in speech. A unique reading in connected speech has not been verified here."
  };
  const yesNo = new Set(['эм','лам','лим']);
  const open = new Set(['эмбо','эмкуа','эмэн']);
  const moves = new Set(['ки','ру','роки','пунат']);
  const times = new Set(['ло','лэ','лу']);
  const near = {лоло:'ло', лэлэ:'лэ', лулу:'лу'};
  const initialTime = new Set([...Object.keys(near),'аруу','нуу','луви']);
  const token = w => /^[.?!]$/u.test(w) ? {raw:w} : {word:w,raw:w,source:'Атлас'};
  const changed = (ws,at,...added) => [...ws.slice(0,at),...added,...ws.slice(at)];
  const purpose = {
    directive:'В обращении к одному собеседнику перед «мо» можно вернуть «а».',
    open:'Действует собеседник. Начальное слово по-прежнему спрашивает о месте или участнике.',
    question:'При обращении к одному собеседнику перед глагольной группой восстанавливается «а».'
  };

  function prepare(stock) {
    const compose = window.inputComposition.prepare(stock);
    const seams = window.shortSeams.prepare(stock);
    const profiles = new Map();
    for (const [word,entry] of Object.entries(stock)) {
      if (entry.lexicalOnly) continue;
      const key = seams.reduced(word);
      if (!profiles.has(key)) profiles.set(key,[]);
      profiles.get(key).push(word);
    }
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w]?.group);
    const verb = w => stock[w]?.group === 'Глаголы';
    const analyze = (ws,end) => compose((end ? [...ws,end] : ws).map(token));

    function input(tokens) {
      if (!Array.isArray(tokens) || tokens.length < 2 || tokens.length > 36 ||
          tokens.some(t => !t || t.error || typeof t.raw !== 'string' ||
            (t.word ? t.word !== t.raw.toLowerCase() || t.source !== 'Атлас' ||
              !Object.hasOwn(stock,t.word) || stock[t.word].lexicalOnly : !/^[,.?!]$/u.test(t.raw))))
        return null;
      const end = tokens.at(-1).word ? '' : tokens.at(-1).raw;
      if (end === ',') return null;
      const body = end ? tokens.slice(0,-1) : tokens;
      const intro = body[1]?.raw === ',' && (body[0].word === 'мали' ||
        stock[body[0].word]?.op === '-ун') ? [body[0].word,','] : [];
      const ws = body.slice(intro.length).map(t => t.word);
      if (ws.length < 2 || ws.some(w => !w)) return null;
      return {ws,end,intro};
    }

    // Only the grammatical subject position is removable. In particular
    // эмкуа бу а ... and эмкуа а бу ... have different focus.
    function listener(ws,end,full) {
      const first = ws[0];
      const isOpen = open.has(first);
      const marked = yesNo.has(ws.at(-1));
      const at = isOpen ? 1 + Number(ws[1] === 'бу') : Number(marked && initialTime.has(first));
      if (full && ws[at] !== 'а') return null;
      const start = at + Number(full);
      const command = ws[start] === 'мо';
      if (command ? (isOpen || marked || end === '?') :
          isOpen ? (marked || end !== '?') : (!marked || (end && end !== '?'))) return null;
      let i = start + Number(command);
      while (ws[i] === 'ли') ++i;
      if (ws[i] === 'ролу') ++i;
      if (['тиа','нэо'].includes(ws[i])) ++i;
      if (!verb(ws[i])) return null;
      if (isOpen) {
        const v = ws[i];
        if (v === 'ри') {
          if (first !== 'эмбо' || at !== 1 || ws.length !== i+1+Number(times.has(ws[i+1]))) return null;
        } else if (moves.has(v)) {
          if (at !== 1 || ws.slice(i+1).some(w => !times.has(w) && w !== 'ка')) return null;
        } else if (['му','кэ'].includes(v) && first !== 'эмбо') {
          if (ws.includes(first === 'эмкуа' ? 'куа' : 'эн')) return null;
        } else return null;
      }
      return {at,word:'а',family:'listener',kind:command ? 'directive' : isOpen ? 'open' : 'question'};
    }

    // TemporalAdverbs: only the same motion and the same adverb position.
    // Time of day (аруу, нуу) alone never licenses removing a tense.
    function nearTime(ws,end,full) {
      const marked = yesNo.has(ws.at(-1));
      if (end && end !== (marked ? '?' : '.')) return null;
      const last = ws.length-1-Number(marked);
      const front = Object.hasOwn(near,ws[0]);
      const adverb = front ? ws[0] : ws[last];
      if (!Object.hasOwn(near,adverb)) return null;
      let i = Number(front);
      if (!person(ws[i++])) return null;
      if (ws[i] === 'ли') ++i;
      if (['тиа','нэо'].includes(ws[i])) ++i;
      if (!moves.has(ws[i++])) return null;
      const at = i, word = near[adverb];
      if (full && ws[i++] !== word) return null;
      if (ws[i] === 'ка') ++i;
      if (['ин','эн','куа'].includes(ws[i]) && ['ти','тив','там'].includes(ws[i+1])) i += 2;
      if (i !== last+Number(front)) return null;
      return {at,word,family:'nearTime',kind:marked ? 'question' : 'statement'};
    }

    function parse(ws,end,single,full) {
      const slot = (single === true && listener(ws,end,full)) || nearTime(ws,end,full);
      if (!slot) return null;
      if (!full && slot.family === 'listener' && analyze(ws,end)) return null;
      const explicit = full ? ws : changed(ws,slot.at,slot.word);
      const parsed = analyze(explicit,end);
      if (parsed?.kind !== slot.kind) return null;
      const role = slot.family === 'listener' ? 'Действующее лицо' : 'Время сказуемого';
      if (!parsed.parts.some(([tag,i,j]) => tag === role && i === slot.at && j === i)) return null;
      return {...slot,explicit,parsed};
    }

    // Enumerate all paths through the reduced stock, including words sharing
    // one sound with their predecessor. Every edge must advance. Exhausting
    // the budget with paths still open is a refusal, never evidence of safety.
    function unique(ws,end,single) {
      const sound = seams.reduced(ws.join(''));
      if (sound.length > 64) return false;
      const n = sound.length, edges = Array.from({length:n},()=>[]);
      const budget = 12000, visits = Array(n+1).fill(1);
      for (let i=n-1; i>=0; --i) {
        for (let j=i+1; j<=n; ++j) {
          if (j<n && !edges[j].length) continue;
          for (let k=Math.max(0,i-1); k<=i; ++k)
            for (const w of profiles.get(sound.slice(k,j)) || []) {
              edges[i].push([w,j]);
              visits[i] = Math.min(budget+1,visits[i]+visits[j]);
            }
        }
      }
      // Count nodes including shared suffixes before running any grammar.
      if (!edges[0].length || visits[0] > budget) return false;
      const path = [];
      function visit(i) {
        if (i === n) {
          if (path.length === ws.length && path.every((w,j) => w === ws[j])) return true;
          if (end === '?' && !yesNo.has(path.at(-1)) && stock[path[0]]?.group !== 'Вопросительные слова')
            return true;
          const other = analyze(path,end);
          if (other && !['group','answer'].includes(other.kind)) return false;
          return single !== true || !parse(path,end,true,false);
        }
        for (const [w,j] of edges[i]) {
          path.push(w);
          if (!visit(j)) return false;
          path.pop();
        }
        return true;
      }
      return visit(0);
    }

    function clear(ws,end,single,at) {
      if (!seams.safe(ws)) return false;
      if (at && at < ws.length && !seams.owner(ws[at-1],ws[at])) return false;
      return unique(ws,end,single);
    }

    function read(tokens,single=false) {
      const source = input(tokens);
      if (!source) return null;
      const {ws,end,intro} = source;
      const result = parse(ws,end,single,false);
      if (!result) return null;
      const {at,kind,parsed,explicit,family} = result;
      const shift = i => i + intro.length - Number(i>at);
      const parts = parsed.parts.filter(([,a,b]) => a !== at || b !== at)
        .map(([label,a,b]) => [label,shift(a),shift(b)]);
      const notes = [family === 'listener' ? purpose[kind] :
        'Наречие уже задаёт время движения. В развёртке оно повторено частицей после глагола.'];
      if (intro.length) {
        if (intro[0] === 'мали') {
          if (kind !== 'open' && kind !== 'question') return null;
          parts.unshift(['Приветствие',0,1]);
        } else parts.unshift(['Обращение к одному собеседнику',0,1]);
      }
      if (!clear(ws,end,single,at))
        notes.push('Для речи сохраните чёткие границы и долготу. Однозначность слитного звучания здесь не подтверждена.');
      return {kind,parts,notes,restored:[...intro,...explicit].join(' ').replace(' ,',',')+end};
    }

    function suggestions(tokens,single=false) {
      const source = input(tokens);
      if (!source) return [];
      const {ws,end,intro} = source;
      const parsed = parse(ws,end,single,true);
      if (!parsed) return [];
      const {at,kind,family} = parsed;
      if (intro[0] === 'мали' && !['open','question'].includes(kind)) return [];
      const short = ws.filter((_,i) => i !== at);
      const back = parse(short,end,single,false);
      if (!back || back.kind !== kind || back.family !== family || back.explicit.join(' ') !== ws.join(' ') ||
          !clear(short,end,single,at)) return [];
      return [{family,kind,short:[...intro,...short],saved:1}];
    }
    return {read,suggestions};
  }
  return {prepare,labels};
})();
