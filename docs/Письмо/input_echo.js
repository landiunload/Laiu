// Two adjacent turns, spoken by different people at the same reference time.
window.inputEcho = (() => {
  'use strict';
  const labels = {
    "Действие и его время сохраняются. Меняется только названный участник.": "The action and its time stay the same. Only the named participant changes.",
    "В ответе добавлен другой получатель.": "The reply adds a different recipient.",
    "В ответе добавлен другой источник.": "The reply adds a different source.",
    "«Бу» по-прежнему ограничивает ту же часть фразы.": "«Бу» still restricts the same part of the clause.",
    "Когда собеседники меняются ролями, «и» и «а» указывают на разных людей.": "When speakers take turns, «и» and «а» refer to different people.",
    "Разговорная форма для двоих. Ответное чувство обращено к первому говорящему. Время сохраняется.": "A conversational form for two people. The feeling is returned to the first speaker. The tense stays the same.",
    "У обоих одно чувство. Если назван предмет, оба говорят об одном и том же.": "Both share the feeling. If an object is named, both refer to the same one.",
    "«Имэ» не уточняет состав группы.": "«Имэ» leaves group membership unspecified.",
    "«Инэ» исключает собеседника из группы.": "«Инэ» excludes the listener from the group.",
    "Встречный вопрос обращён к первому говорящему. Его время сохраняется.": "The question is now directed back to the first speaker. Its time stays the same.",
    "«Ли» отвечает на первый вопрос. Во встречный вопрос отрицание не переходит.": "«Ли» answers the first question. The question in return stays positive.",
    "Обращение сохраняется в своей реплике. Отделите его паузой.": "The term of endearment stays in its own turn. Separate it with a pause."
  };
  const set = text => new Set(text.split(' '));
  const people = set('и а у о э ии ила инэ аа ааа уу оо ээ');
  const unclear = set('ии инэ аа ааа');
  const speakerGroup = set('и ии ила инэ');
  const listenerGroup = set('а аа ааа ила');
  const motion = set('ки роки ру');
  const transfer = set('му кэ');
  const transitive = set('пи би бис ко мил та');
  const feeling = set('тим ро мэло рэл нэм мэу');
  const modal = set('ми лип тал тил мэру');
  const times = set('ло лэ лу');
  const phases = set('тиа нэо');
  const places = set('тив там ти');
  const roles = set('ин куа эн');
  const derived = set('-ур -ас -ив -ум -ри -эвэ -ал');
  const beats = s => (s.match(/[аиоуэ]/giu) || []).length;
  const profile = s => s.replace(/(.)\1+/gu,'$1');
  const change = w => w==='и' ? 'а' : w==='а' ? 'и' : w;
  const distinct = (a,b) => a!==b && ![speakerGroup,listenerGroup].some(g=>g.has(a) && g.has(b));
  const different = list => new Set(list).size===list.length;
  const spatial = tail => !tail.length || (tail.length===2 && roles.has(tail[0]) && places.has(tail[1]));
  const say = (line, words=line.words) => line.prefix + words.join(' ') + line.suffix + line.end;
  // Only fold after validating each position, so stray trailing «ли» can
  // never turn a malformed clause into an acceptable context.
  function foldNegations(words) {
    const out = [];
    for (const word of words) {
      if (word==='ли' && out.at(-1)==='ли') out.pop();
      else out.push(word);
    }
    return out;
  }

  // A term of endearment must have its own boundary. Never transfer one
  // from the previous sentence, or silently drop one on the current turn.
  function lines(tokens, stock) {
    if (!Array.isArray(tokens) || !tokens.length || tokens.some(t=>!t || t.error)) return null;
    const nickname = t => window.inputCheck.nickname(stock,t.word);
    const out = [];
    let start = 0;
    for (let i=0;i<tokens.length;i++) {
      const t = tokens[i], end = ['.','?','!'].includes(t.raw);
      if (!end && t.raw!==',' && !(t.source==='Грамматика' && nickname(t)) &&
          (t.source!=='Атлас' || !Object.hasOwn(stock,t.word))) return null;
      if (!end && i+1<tokens.length) continue;
      const body = tokens.slice(start,end ? i : i+1);
      start = i+1;
      let prefix='', suffix='';
      if (body[1]?.raw===',' && nickname(body[0])) {
        prefix = body[0].raw+', ';
        body.splice(0,2);
      } else if (body.at(-2)?.raw===',' && nickname(body.at(-1))) {
        suffix = ', '+body.at(-1).raw;
        body.splice(-2);
      }
      if (!body.length || body.some(w=>!w.word)) return null;
      const words = body.map(w=>w.word);
      const question = words.at(-1)==='эм';
      if (end && (t.raw==='?')!==question) return null;
      out.push({prefix,suffix,words,question,end:end ? t.raw : question ? '?' : '.'});
    }
    return out;
  }

  function head(words, start) {
    let i=start;
    while (words[i]==='ли') i++;
    const negative = (i-start)%2===1;
    const phase = phases.has(words[i]) ? words[i++] : '';
    const verb = words[i++];
    const time = times.has(words[i]) ? words[i++] : '';
    const result = words[i]==='ка' ? words[i++] : '';
    const predicate = [negative && 'ли',phase,verb,time,result].filter(Boolean);
    return {verb,time,result,predicate,tail:words.slice(i),plain:i-start===1+Number(!!time)};
  }

  // Voice.render can insert «ас» for a weak one-vowel object or to avoid
  // identical sounds on the two sides of a word boundary.
  function voiced(h, object, rest) {
    const before = h.predicate.at(-1).at(-1), after = rest[0]?.[0];
    const sound = profile(object);
    let mark = before===object[0] && before!=='а' && object[0]!=='с';
    if (sound.length===1 && beats(sound)) {
      if (beats(before) && after && beats(after) && before!==after && [before,after].includes(sound)) mark=true;
      if (h.verb==='мил' && !h.result) {
        if (!h.time && (['о','у'].includes(sound) || (sound==='э' && after && beats(after) && after!=='э'))) mark=true;
        if (h.time==='ло' && (sound==='о' || sound===after)) mark=true;
        if (h.time==='лу' && (sound==='у' || sound===after)) mark=true;
      }
    }
    return [...h.predicate,...(mark ? ['ас'] : []),object,...rest];
  }

  function prepare(stock) {
    const forms = Object.keys(stock);
    const profiles = new Set(forms.map(profile));
    const clear = new Map(), nouns = new Set();
    for (const w of forms) {
      const d = stock[w];
      if (d.alias && people.has(d.alias)) clear.set(d.alias,w);
      if (d.op==='-ун') nouns.add(d.base);
      if (derived.has(d.op) || d.op==='-ам') nouns.add(w);
    }
    const normal = w => stock[w]?.alias || w;
    const audible = w => clear.get(w) || w;
    const clearInSpeech = words => !profiles.has(profile(words.join(''))) &&
      !words.some((w,i)=>i && words[i-1].at(-1)===w[0]);

    function complement(verb, words) {
      if (words.some(w=>people.has(w) && (change(w)!==w || unclear.has(w) || w==='ила'))) return false;
      // An explicitly named third party can control another modal action.
      // The outside speaker changes, while this inner controller stays put.
      while (words[0]==='тэ' && people.has(words[1]) && words.at(-1)==='эт') {
        const inner = head(words.slice(0,-1),2);
        if (!modal.has(inner.verb)) break;
        verb = inner.verb;
        words = inner.tail;
      }
      if (verb==='ми' && words.length===1 && nouns.has(words[0])) return true;
      function action(part) {
        const h = head(part,0);
        const {verb:v,tail} = h;
        if (motion.has(v) || v==='но') return spatial(tail);
        if (v==='ву' || v==='нум') return !tail.length || (tail.length===1 && nouns.has(tail[0]));
        if (v==='сум') return tail.length===1 && nouns.has(tail[0]);
        if (feeling.has(v) || transitive.has(v)) {
          if (!tail.length) return ['нэм','мэу'].includes(v);
          return v!=='мэу' && tail.length===1 && nouns.has(tail[0]);
        }
        return false;
      }
      if (words[0]!=='тэ') return action(words);
      if (words.at(-1)!=='эт') return false;
      let start = people.has(words[1]) ? 2 : 1;
      for (let i=start;i<words.length;i++) {
        if (i===words.length-1 || words[i]==='на') {
          if (start===i || !action(words.slice(start,i))) return false;
          start=i+1;
        }
      }
      return start===words.length;
    }

    function parse(old) {
      const w = old.words.map(normal);
      if (old.question) {
        w.pop();
        if (!people.has(w[0])) w.unshift('а');
        if (w[0]!=='а') return null;
      }
      const actor = w[0];
      if (!people.has(actor) || unclear.has(actor)) return null;
      const onlyActor = w[1]==='бу';
      const h = head(w,onlyActor ? 2 : 1);
      const {verb,predicate,tail} = h;
      if (onlyActor && !transfer.has(verb)) return null;
      if (old.question && (!(transitive.has(verb) || feeling.has(verb)) ||
          predicate.length!==1+Number(!!h.time))) return null;
      if (motion.has(verb) && spatial(tail)) return {kind:'motion',actor,predicate,tail};
      if (transfer.has(verb)) {
        const slots = {actor}, positions = {actor:0}, focus = onlyActor ? ['actor'] : [];
        let i=0;
        function restrict(slot) {
          if (tail[i]==='бу') {focus.push(slot); i++;}
        }
        restrict('action');
        if (!['ил','вус'].includes(tail[i++])) return null;
        restrict('item');
        for (const [prep,role] of [['эн','source'],['куа','recipient']]) {
          if (tail[i]!==prep) continue;
          i++;
          const who = tail[i];
          if (!people.has(who) || unclear.has(who)) return null;
          slots[role]=who;
          positions[role]=w.length-tail.length+i++;
          restrict(role);
        }
        if (i!==tail.length || focus.length>1 || !different(Object.values(slots))) return null;
        return {kind:'transfer',slots,positions,focus:focus[0],words:w};
      }
      if ((modal.has(verb) && complement(verb,tail)) || (verb==='сум' && tail.length===1 && nouns.has(tail[0])))
        return {kind:'shared',actor,body:[...predicate,...foldNegations(tail)]};
      const marked = tail[0]==='ас';
      const [object,...rest] = marked ? tail.slice(1) : tail;
      if (feeling.has(verb)) {
        if (!h.plain || rest.length || (actor!=='и' && !old.question)) return null;
        if (!tail.length) {
          if (!['нэм','мэу'].includes(verb)) return null;
        } else if (verb==='мэу' || !(nouns.has(object) || object===(old.question ? 'и' : 'а'))) return null;
        return {kind:'feeling',actor,verb,object,marked,body:[...predicate,...tail]};
      }
      if (!transitive.has(verb) || !spatial(rest) || unclear.has(object) || object===actor) return null;
      if (old.question && (rest.length || !(object==='и' || nouns.has(object)))) return null;
      if (object==='сии') return {kind:'shared',actor,body:[...predicate,object,...rest]};
      if (!(people.has(object) || nouns.has(object))) return null;
      return {kind:'verb',actor,verb,object,marked,h,rest,body:voiced(h,object,rest)};
    }

    function expand(old, frame, reply, notes) {
      const words = reply.words;
      if (words[0]!=='на' || !clearInSpeech(words)) return null;
      if (old.question) {
        if (!reply.question || words.length!==2) return null;
        notes.push('Встречный вопрос обращён к первому говорящему. Его время сохраняется.');
        return ['а',...frame.body,'эм'];
      }
      if (reply.question || (words.length!==2 && words.length!==3)) return null;
      const {kind,actor,verb,object} = frame;
      if (words.length===2 && words[1]===verb) {
        if (actor!=='и' || object!=='а' || frame.marked ||
            !(kind==='feeling' || (verb==='мил' && frame.h.plain && !frame.rest.length))) return null;
        notes.push('Разговорная форма для двоих. Ответное чувство обращено к первому говорящему. Время сохраняется.');
        return old.words;
      }
      const role = words.length===2 ? 'actor' : ({куа:'recipient',эн:'source'})[words[1]];
      const target = normal(words.at(-1));
      if (!role || !people.has(target) || audible(target)!==words.at(-1)) return null;
      if (kind==='transfer') {
        if (!frame.slots[role] || role===frame.focus || !distinct(change(frame.slots[role]),target)) return null;
        const body = [...frame.words];
        const assigned = [];
        for (const [slot,who] of Object.entries(frame.slots)) {
          const person = role===slot ? target : change(who);
          body[frame.positions[slot]]=audible(person);
          assigned.push(person);
        }
        if (!different(assigned)) return null;
        if (role==='recipient') notes.push('В ответе добавлен другой получатель.');
        if (role==='source') notes.push('В ответе добавлен другой источник.');
        if (frame.focus) notes.push('«Бу» по-прежнему ограничивает ту же часть фразы.');
        notes.push('Действие и его время сохраняются. Меняется только названный участник.');
        return ['на',...foldNegations(body)];
      }
      if (role!=='actor' || !distinct(change(actor),target)) return null;
      if (kind==='feeling') {
        if (object==='а' || !['и','ии','инэ'].includes(target)) return null;
        notes.push('У обоих одно чувство. Если назван предмет, оба говорят об одном и том же.');
        if (target==='ии') notes.push('«Имэ» не уточняет состав группы.');
        if (target==='инэ') notes.push('«Инэ» исключает собеседника из группы.');
        return ['на',audible(target),...frame.body];
      }
      notes.push('Действие и его время сохраняются. Меняется только названный участник.');
      if (kind==='motion') return ['на',target,...frame.predicate,...frame.tail];
      if (target!=='и') return null;
      if (kind==='verb') {
        const patient = change(object);
        if (patient===target) return null;
        return ['на',target,...voiced(frame.h,patient,frame.rest)];
      }
      return ['на',target,...frame.body];
    }

    function interpret(previous,current,shorten) {
      const prior = lines(previous,stock), now = lines(current,stock);
      if (prior?.length!==1 || !now) return null;
      const [old] = prior;
      if (now.length!==(old.question ? 2 : 1)) return null;
      const frame = parse(old);
      if (!frame) return null;
      const notes = [];
      const last = now.at(-1);
      let first = '';
      if (old.question) {
        const answer = now[0];
        if (answer.words.length!==1 || !['ла','ли'].includes(answer.words[0]) ||
            answer.end!=='.' || !last.question) return null;
        if (answer.words[0]==='ли') notes.push('«Ли» отвечает на первый вопрос. Во встречный вопрос отрицание не переходит.');
        first=say(answer)+' ';
      }
      if (now.some(line=>line.prefix || line.suffix)) notes.push('Обращение сохраняется в своей реплике. Отделите его паузой.');
      if (old.words.includes('и') || old.words.includes('а'))
        notes.push('Когда собеседники меняются ролями, «и» и «а» указывают на разных людей.');
      if (!shorten) {
        const full = expand(old,frame,last,notes);
        return full ? {restored:first+say(last,full),notes} : null;
      }
      // Only offer a shorter turn if its unique reading is the exact target.
      const forms = [], words = last.words;
      if (old.question) {
        if (beats(frame.body.join(' '))<=1) return null;
        forms.push(['на','эм']);
      } else if (words[0]==='и') forms.push(['на',words[1]]);
      else if (words[0]==='на') {
        forms.push(['на',audible(normal(words[1]))]);
        for (let i=2;i+1<words.length;i++) {
          if (['куа','эн'].includes(words[i])) forms.push(['на',words[i],audible(normal(words[i+1]))]);
        }
      }
      const full = first+say(last);
      let choice=null;
      for (const form of forms) {
        if (!form.every(w=>w && Object.hasOwn(stock,w))) continue;
        const expanded = expand(old,frame,{...last,words:form},[]);
        if (!expanded || first+say(last,expanded)!==full) continue;
        const short = first+say(last,form);
        const saved = beats(full)-beats(short);
        if (saved<=0) continue;
        if (choice && choice.short!==short) return null;
        choice={short,saved};
      }
      return choice;
    }
    return {read:(previous,current)=>interpret(previous,current,false),
            suggest:(previous,current)=>interpret(previous,current,true)};
  }
  return {prepare,labels};
})();
