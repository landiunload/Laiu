// Standalone short constructions. Never clear a lexical error before the
// complete phrase, its roles and the newly formed seam have been verified.
window.inputBrief = (() => {
  'use strict';
  const labels = {
    "Участник":"Participant",
    "Свойство":"Property",
    "Движение":"Movement",
    "Способ движения":"Manner of movement",
    "Между участником и свойством можно восстановить «ри».":"Restore ri between the subject and the property.",
    "В конце фразы к основе наречия возвращается «-у».":"Restore the final adverb suffix -u.",
    "Главное имя":"Head noun",
    "Внутри названного места":"Inside the named place",
    "Второе имя указывает, где находится первое.":"The second noun locates the first.",
    "Основное сообщение":"Main statement",
    "Причина с тем же участником":"Reason with the same subject",
    "Противопоставление":"Contrast",
    "После «ран» действует тот же участник. У каждой части своё время и отрицание.":"After ran the subject stays the same. Each clause keeps its own time and negation.",
    "После «нат» подлежащее названо заново.":"The subject is stated again after nat.",
    "Первое движение":"First movement",
    "Второе движение":"Second movement",
    "Действие с предметом":"Action on an object",
    "Следующее действие":"Following action",
    "Обращение":"Address",
    "Участники":"Participants",
    "Первое действие":"First action",
    "Второе действие":"Second action",
    "Общее дополнение":"Shared object",
    "Оба действия относятся к одному предмету вместе со всеми его признаками.":"Both actions apply to the same object, including its description.",
    "Друг друга":"Each other",
    "«Наа» относится к обоим действиям. Время каждого действия читается отдельно.":"Both actions are reciprocal. Each keeps its own tense.",
    "Участник один. Время каждого действия читается отдельно.":"One person acts. Each action has its own time.",
    "Движение собеседника":"The listener’s movement",
    "Цель движения":"Destination",
    "Показатель вопроса":"Question marker",
    "Вопрос обращён к одному собеседнику. Перед целью можно восстановить «куа».":"The question addresses one listener. The destination can be introduced with kua."
  };
  const places = new Map([['нонив','ноив'],['вунив','вуив'],['конив','коив']]);
  const travel = new Set(['ки','ру','роки']);
  const time = new Set(['ло','лэ','лу']);
  const physical = new Set(['кэ','ко','ву','нум']);
  const reciprocal = new Set(['пи','би','бис','мил']);
  const paired = new Set([...reciprocal,'ро','мэло']);
  const transitive = new Set([...physical,'пи','би','бис','сум','мил','тим','ро','мэло','рэл','нэм','та']);
  const landmarks = new Set(['ти','тив','там']);
  const question = new Set(['эм','лам','лим']);
  const text = words => words.join(' ').replace(' ,', ',');

  function prepare(stock) {
    const seams = window.shortSeams.prepare(stock);
    // InsidePlace.stock also contains the contracted locations themselves.
    // E.g. ти вунив competes with тив вунив when the two в sounds merge.
    const extended = {...stock};
    for (const word of places.keys()) extended[word] = {};
    const inside = window.shortSeams.prepare(extended);
    const roots = new Set(Object.values(stock).filter(d => d.op === '-ун').map(d => d.base));
    const noun = w => roots.has(w) || (stock[w]?.op === '-ам' && roots.has(stock[w].base));
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w].group);
    const clear = w => person(w) && seams.reduced(w) === w;

    const forms = Object.keys(stock);
    const pool = new Set(forms.map(seams.reduced));
    const manner = new Set(forms.filter(w => stock[w].op==='-у' &&
      w===stock[w].base+'у').map(w=>stock[w].base));
    // FinalManner.hiddenPlace. Losing length can hide a preposition as
    // well as the first consonant of the place name.
    function hiddenPlace(left,a) {
      const heard=seams.reduced(left+a);
      return ['куа','ин','эн'].some(p=>{
        const prefix=seams.reduced(left+p);
        if (!heard.startsWith(prefix)) return false;
        const overlap=heard.slice(prefix.length-1);
        return pool.has(heard.slice(prefix.length)) || (overlap!==a && pool.has(overlap));
      });
    }
    function finalForm(ws) {
      const [who,verb,tense]=ws, a=ws.at(-1);
      if (!clear(who) || stock[a]?.group!=='Прилагательные' || stock[a].op) return;
      if (ws.length===2 && seams.goal(who,a))
        return {family:'state',kind:'statement',full:[who,'ри',a],
          parts:[['Участник',0,0],['Свойство',1,1]],
          note:'Между участником и свойством можно восстановить «ри».'};
      if (!travel.has(verb) || !(ws.length===3 || ws.length===4 && time.has(tense)) ||
          !manner.has(a) || manner.has(a.slice(0,-1)) && a.endsWith('у') ||
          !seams.nounLink(ws.at(-2),a) || hiddenPlace(ws.at(-2),a)) return;
      return {family:'manner',kind:'statement',full:[...ws.slice(0,-1),a+'у'],
        parts:[['Участник',0,0],['Движение',1,ws.length-2],['Способ движения',ws.length-1,ws.length-1]],
        note:'В конце фразы к основе наречия возвращается «-у».'};
    }

    // Closed subset of Modality.SimpleAction. All arguments must be consumed.
    function action(ws) {
      let i = 0;
      const take = word => ws[i] === word && !!ws[i++];
      const negative = take('ли');
      take('тиа') || take('нэо');
      const verb = ws[i++];
      if (time.has(ws[i])) ++i;
      take('ка');
      const motion = travel.has(verb);
      let nominal = false;
      if (motion) {
        if (['куа','ин','эн'].includes(ws[i]) && landmarks.has(ws[i+1])) i += 2;
      } else if (transitive.has(verb)) {
        take('ас');
        if (!noun(ws[i++])) return null;
        nominal = true;
      } else if (verb !== 'но') return null;
      return i === ws.length ? {verb, negative, motion, nominal} : null;
    }

    function link(ws) {
      const comma = ws.indexOf(',');
      if (comma < 2 || comma !== ws.lastIndexOf(',') || !clear(ws[0])) return null;
      const marker = ws[comma+1], next = ws[comma+2];
      const cause = marker === 'ран';
      if ((!cause && marker !== 'нат') || !next || !seams.owner(marker,next) ||
          !seams.safe(ws.slice(comma+1)) || (!cause && !clear(next))) return null;
      const second = comma + (cause ? 2 : 3);
      if (!action(ws.slice(1,comma)) || !action(ws.slice(second))) return null;
      const full = ws.slice();
      full.splice(comma+1, 1, ...(cause ? ['риа',ws[0]] : ['эна']));
      return {
        family:cause ? 'cause' : 'contrast', full, index:comma+1,
        parts:[['Основное сообщение',0,comma-1],
               [cause ? 'Причина с тем же участником' : 'Противопоставление',comma+1,ws.length-1]],
        note:cause ? 'После «ран» действует тот же участник. У каждой части своё время и отрицание.'
                   : 'После «нат» подлежащее названо заново.'
      };
    }

    function serial(ws) {
      if (!person(ws[0]) || ws.includes('на') || !seams.safe(ws) || action(ws.slice(1))) return null;
      const options = [];
      for (let split = 2; split < ws.length; ++split) {
        const a = action(ws.slice(1,split)), b = action(ws.slice(split));
        if (!a || !b || a.negative || b.negative || a.verb === b.verb) continue;
        const motion = a.motion && b.motion && !stock[ws[0]].alias;
        if (motion || (clear(ws[0]) && physical.has(a.verb) && a.nominal))
          options.push({motion,split});
      }
      if (options.length !== 1) return null;
      const [{motion, split}] = options;
      const allowed = motion ? seams.nounLink : seams.owner;
      if (!allowed(ws[split-1],ws[split])) return null;
      const full = ws.slice();
      full.splice(split,0,...(motion ? ['на'] : ['на',ws[0]]));
      return {
        family:motion ? 'motion' : 'serial', full,
        parts:[[motion ? 'Первое движение' : 'Действие с предметом',0,split-1],
               [motion ? 'Второе движение' : 'Следующее действие',split,ws.length-1]],
        note:'Участник один. Время каждого действия читается отдельно.'
      };
    }

    // Both predicates point to «наа». A pause before an address or a
    // sentence ending is required, since a final short «на» means “and”.
    function mutual(ws) {
      const start = ws[1] === ',' && window.inputCheck.nickname(stock,ws[0]) ? 2 : 0;
      const end = !start && ws.at(-2) === ',' && window.inputCheck.nickname(stock,ws.at(-1)) ?
        ws.length - 2 : ws.length;
      if (ws[start] !== 'ила' || ws[end-1] !== 'наа') return null;
      const first = start + 1, second = first + 1 + Number(time.has(ws[first+1]));
      if (!reciprocal.has(ws[first]) || !reciprocal.has(ws[second]) || ws[first] === ws[second] ||
          second + 1 + Number(time.has(ws[second+1])) !== end - 1) return null;
      if (!seams.safe(ws.slice(start,end))) return null;
      for (let i=start+1; i<end; ++i) {
        const x=ws[i-1], y=ws[i];
        // The small standalone dictionary predates «лэм» in «лэм ил».
        if (x === 'лэ' && y === 'мил' || !seams.nounLink(x,y)) return null;
      }
      const parts = [['Участники',start,start],['Первое действие',first,second-1],
        ['Второе действие',second,end-2],['Друг друга',end-1,end-1]];
      if (start) parts.unshift(['Обращение',0,0]);
      if (end < ws.length) parts.push(['Обращение',end+1,end+1]);
      return {family:'mutual',full:[...ws.slice(0,second),'наа','на',...ws.slice(second)],parts,
        note:'«Наа» относится к обоим действиям. Время каждого действия читается отдельно.'};
    }

    // Only an explicit «тэ V на V эт» frame can license a shared object.
    // Repeated nouns alone do not tell us whether the speaker means one thing.
    function oneObject(ws, punctuation) {
      if (!['.','!'].includes(punctuation) || (ws.length!==4 && ws.length!==5)) return;
      const [who,first,second]=ws;
      if (!person(who) || !paired.has(first) || !paired.has(second) || first===second ||
          ws.at(-1)==='ир' || stock[ws.at(-1)]?.group!=='Существительные' ||
          (ws.length===5 && stock[ws[3]]?.group!=='Прилагательные')) return;
      if (!seams.safe(ws) || ws.slice(1).some((w,i)=>!seams.nounLink(ws[i],w))) return;
      return {family:'oneObject',full:[who,'тэ',first,'на',second,'эт',...ws.slice(3)],
        parts:[['Участник',0,0],['Первое действие',1,1],['Второе действие',2,2],
          ['Общее дополнение',3,ws.length-1]],
        note:'Оба действия относятся к одному предмету вместе со всеми его признаками.'};
    }
    function unframe(ws) {
      if (ws[1]==='тэ' && ws[3]==='на' && ws[5]==='эт')
        return [ws[0],ws[2],ws[4],...ws.slice(6)];
    }
    function decode(ws, single, punctuation) {
      const pairOfVerbs = oneObject(ws,punctuation);
      if (pairOfVerbs) return pairOfVerbs;
      if (punctuation === '!' || punctuation === '.' && ws.includes('наа')) {
        const pair = mutual(ws);
        if (pair || punctuation === '!') return pair;
      }
      if (question.has(ws.at(-1))) {
        const i = ws.length-2;
        if (single !== true || punctuation === '.' || !landmarks.has(ws[i]) ||
            !action(ws.slice(0,i))?.motion || ['куа','ин','эн'].some(w => ws.includes(w)) ||
            !seams.goal(ws[i-1],ws[i]) || !seams.goal(ws[i],ws[i+1]) || !seams.safe(ws)) return null;
        return {
          kind:'question', full:['а',...ws.slice(0,i),'куа',...ws.slice(i)],
          parts:[['Движение собеседника',0,i-1],['Цель движения',i,i],['Показатель вопроса',i+1,i+1]],
          note:'Вопрос обращён к одному собеседнику. Перед целью можно восстановить «куа».'
        };
      }
      if (punctuation === '?') return null;
      const [head, where] = ws;
      if (ws.length === 2 && noun(head) && places.has(where) && stock[places.get(where)] &&
          inside.owner(head,where) && inside.safe(ws)) return {
        family:'place', kind:'group', full:[head,'ин',places.get(where)], index:1,
        parts:[['Главное имя',0,0],['Внутри названного места',1,1]],
        note:'Второе имя указывает, где находится первое.'
      };
      return ws.includes(',') ? link(ws) : finalForm(ws) || serial(ws);
    }

    function input(tokens) {
      if (!Array.isArray(tokens) || tokens.length < 2 || tokens.length > 21 ||
          tokens.some(t => !t || typeof t.raw !== 'string')) return null;
      const punctuation = ['.','?','!'].includes(tokens.at(-1).raw) ? tokens.at(-1).raw : '';
      if (punctuation && tokens.at(-1).error) return null;
      const body = punctuation ? tokens.slice(0,-1) : tokens;
      const ws = body.map(t => t.word || t.raw);
      if (body.some((t,i) => t.raw.toLowerCase() !== ws[i] || (!t.word && t.raw !== ','))) return null;
      // The extended vocabulary is licensed only in the checked object slot.
      if (ws.some(w=>stock[w]?.lexicalOnly) && !oneObject(unframe(ws) || ws,punctuation)) return null;
      return {body, ws, punctuation};
    }

    const known = t => !t.error && (t.word ? t.source === 'Атлас' && Object.hasOwn(stock,t.word) : t.raw === ',');
    function read(tokens, single = false) {
      const source = input(tokens);
      if (!source) return null;
      const {ws, body, punctuation} = source;
      const parsed = decode(ws,single,punctuation);
      if (!parsed) return null;
      const grammar = [];
      for (const [i,t] of body.entries()) {
        if (known(t)) continue;
        if (i !== parsed.index || t.source || Object.hasOwn(stock,t.word)) return null;
        grammar.push(i);
      }
      return {kind:parsed.kind || 'statement', parts:parsed.parts, notes:[parsed.note],
              restored:text(parsed.full)+punctuation, grammar};
    }

    // Only the writer can vouch for coreference of two explicit pronouns.
    // Every suggestion must independently recover every original word.
    read.suggestions = (tokens, same = false) => {
      const source = input(tokens);
      if (!source || !source.body.every(known) || source.punctuation === '?') return [];
      const {ws} = source;
      const candidates = [];
      const shared = unframe(ws);
      if (shared) candidates.push(shared);
      if (ws.length===3 && ws[1]==='ри') candidates.push([ws[0],ws[2]]);
      if (stock[ws.at(-1)]?.op==='-у') candidates.push([...ws.slice(0,-1),stock[ws.at(-1)].base]);
      const at = ws.indexOf('на');
      if (at > 1) {
        if (ws[at-1] === 'наа') candidates.push([...ws.slice(0,at-1),...ws.slice(at+1)]);
        candidates.push([...ws.slice(0,at),...ws.slice(at+1)]);
        if (same === true && ws[at+1] === ws[0])
          candidates.push([...ws.slice(0,at),...ws.slice(at+2)]);
      }
      const comma = ws.indexOf(',');
      if (comma > 1) {
        if (ws[comma+1] === 'риа' && same === true && ws[comma+2] === ws[0])
          candidates.push([...ws.slice(0,comma+1),'ран',...ws.slice(comma+3)]);
        if (ws[comma+1] === 'эна')
          candidates.push([...ws.slice(0,comma+1),'нат',...ws.slice(comma+2)]);
      }
      if (ws.length === 3 && ws[1] === 'ин')
        for (const [word,place] of places) if (ws[2] === place) candidates.push([ws[0],word]);
      const choices = [];
      for (const short of candidates) {
        const parsed = decode(short,false,source.punctuation);
        if (!parsed || text(parsed.full) !== text(ws)) continue;
        const beats = words => words.join('').replace(/[^аиоуэ]/gu,'').length;
        const saved = beats(ws)-beats(short);
        if (saved > 0) choices.push({short,kind:parsed.kind || 'statement',family:parsed.family,saved});
      }
      return choices;
    };
    return read;
  }
  return {prepare,labels};
})();
