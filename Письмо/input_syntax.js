// One clause, optionally one content frame or modal action.
// Input tokens belong to input_check; keep original offsets and stock glosses.
window.inputSyntax = (() => {
  'use strict';
  const questions = new Set(['эм', 'лам', 'лим']);
  const answers = new Set(['ла', 'ли']);
  const times = new Set(['ло', 'лэ', 'лу']);
  const phases = new Set(['тиа', 'нэо']);
  const modals = new Set(['ми', 'лип', 'тал', 'тил', 'мэру']);
  const voice = new Set(['пи', 'би', 'бис', 'ко', 'мил', 'та']);
  // Quantifiers.parseAfterArgument excludes мэви in the patient position.
  const objectQuantifiers = new Set(['ам', 'иам', 'нэ']);
  // Morphology.nouns also contains three nouns grouped by register in the Atlas.
  const registerNouns = new Set(['савак', 'тусар', 'пэкат']);
  const plural = new Set(['ии','ила','инэ','аа','уу','оо','ээ']);
  const nominalSuffixes = new Set(['-ур','-ас','-ив','-ум','-ри','-эвэ','-ал','-ам']);
  const moments = new Set(['лэлэ','лоло','лулу','нуу','аруу']);
  const deictics = new Set(['то','во','том','вом']);
  const openWords = new Set(['эмас','эмир','эмкуа','эмэн','эмбо','эмлу','эмки','эмси']);
  const motion = new Set(['ки', 'ру', 'роки']);
  const withoutObject = new Set([...motion, 'но', 'мэу']);
  const transfer = new Set(['му', 'кэ']);
  const needsObject = new Set([...transfer, 'сум']);
  const nominalOnly = new Set([...needsObject, 'нум', 'ву', 'ко']);
  const content = new Set(['та', 'мит', 'ра', 'тим', 'ро', 'нэм', 'мэу']);
  // Voice.readVerb and Modality.emotionalVerbs in this fragment.
  const emotions = new Set(['тим','ро','мэло','рэл','нэм','мэу']);
  const independent = new Set([...voice, ...emotions]);
  const verbs = new Set([...withoutObject, ...nominalOnly, ...content, ...independent, 'ри']);
  const places = new Set(['там', 'тив', 'ти']);
  const landmarks = new Set([...places, 'сок','или']);
  const locations = new Set(['боу', 'ниу', 'ину', 'эну', 'тоу', 'воу']);

  class Stop {
    constructor(status, text, token) { Object.assign(this, {status, text, token}); }
  }
  function outside(text, token) { throw new Stop('outside', text, token); }
  function check(text, token) { throw new Stop('check', text, token); }

  // Only for an active clause with a named subject. A negative answer
  // denies the complete proposition without changing either participant.
  function coverage(main, reject = false) {
    const denied = (Boolean(main.negative) !== Boolean(main.objectNegative)) !== reject;
    if (main.quantity.word === 'ам') return denied ? 'notAll' : 'all';
    return (main.quantity.word === 'иам') !== denied ? 'some' : 'none';
  }

  function isPerson(stock, t) {
    return t && stock[t.word]?.theme === 'Местоимения' &&
      ['Местоимения', 'Ясные формы'].includes(stock[t.word].group);
  }
  function isNoun(stock, t) {
    return t && (stock[t.word]?.group === 'Существительные' ||
      nominalSuffixes.has(stock[t.word]?.op));
  }

  // Read only a final, already written сул. Never infer identity from суло.
  // The compact rendering has no ас, no repeated negation and no noun subject.
  function readBoundOwner(stock, tokens) {
    const end = tokens.length - Number(tokens.at(-1)?.raw === '.');
    const owner = tokens[end-1];
    if (owner?.word !== 'сул' || end < 4 || end > 8) return;
    if (tokens.slice(0,end-1).some(t => t.error || t.source !== 'Атлас' || stock[t.word]?.lexicalOnly)) return;
    let i = 0;
    const take = word => tokens[i]?.word === word ? tokens[i++] : null;
    const who = tokens[i++];
    if (!isPerson(stock, who)) return;
    const negative = take('ли');
    const phase = phases.has(tokens[i]?.word) ? tokens[i++] : null;
    const verb = tokens[i++];
    if (!voice.has(verb?.word)) return;
    const time = times.has(tokens[i]?.word) ? tokens[i++] : null;
    const result = take('ка');
    if (i !== end-2) return;
    const object = tokens[i];
    if (!isNoun(stock, object) && !registerNouns.has(object.word)) return;
    // @study
    // Both seams are required by BoundOwner.read. Without the optional sound
    // checker the lexical trial remains visible, never promoted by shape alone.
    // @end
    try {
      const sound = window.shortSeams?.prepare(stock);
      if (!sound || sound.reduced(object.word) !== object.word ||
          !sound.owner(tokens[i-1].word, object.word) || !sound.owner(object.word, owner.word) ||
          !sound.safe(tokens.slice(0,end).map(t => t.word))) return;
    } catch { return; }
    return {who, negative, phase, verb, time, result, object, owner, localOwner:true};
  }

  function prepare(stock) {
    const person = t => isPerson(stock, t);
    const noun = t => isNoun(stock, t);
    const simpleAdjective = t => t && stock[t.word]?.group === 'Прилагательные';
    const superlative = t => t && stock[t.word]?.op === 'долгота' &&
      stock[stock[t.word].base]?.group === 'Прилагательные';
    const adjective = t => simpleAdjective(t) || superlative(t);
    const owner = t => t && stock[t.word]?.op === 'сул-';
    const canonical = t => stock[t.word]?.alias ?? t.word;
    const listener = {word:'а', supplied:true};

    // The operator and its dependent action own separate negatives and times.
    // Limit this fragment to one edge. Never borrow a subject inside content.
    function clause(tokens, hasFrame, dependent = false) {
      let i = 0;
      const take = word => tokens[i]?.word === word ? tokens[i++] : null;
      const who = tokens[i++];
      if (!person(who))
        outside('Здесь нужен явный участник в начале. Краткие реплики без местоимения требуют контекста.', who);
      const directive = !dependent && take('мо');
      if (directive && (hasFrame || !['а','аа','ааа','ила'].includes(canonical(who))))
        outside('Здесь для побуждения нужны адресат или «ила» и одно простое действие.', directive);
      const negative = take('ли');
      const again = take('ролу');
      const phase = phases.has(tokens[i]?.word) ? tokens[i++] : null;
      const verb = tokens[i++];
      if (!verb) outside('Здесь для разбора нужен глагол. Краткий ответ одним местоимением требует контекста.', negative || who);
      const v = verb.word;
      // @study
      if (times.has(v)) outside('В этом образце время стоит сразу после глагола. Раннее «лэ» в EXPR разбирается отдельно.', verb);
      // @end
      // @core if (times.has(v)) outside('В этом образце время стоит сразу после глагола.', verb);
      const modal = modals.has(v);
      if (!verbs.has(v) && (!modal || dependent || directive))
        outside('Здесь проверяются бытовые действия и чувства с одним уровнем вложения.', verb);
      const time = times.has(tokens[i]?.word) ? tokens[i++] : null;
      const continuing = !modal && !hasFrame && take(v);
      const result = !continuing && take('ка');
      const part = {who, directive, negative, again, phase, verb, time, continuing, result};
      if (directive && time?.word === 'ло') outside('Для побуждения здесь не проверяется прошлое.', time);
      if ((modal || hasFrame) && again) outside('Здесь «ролу» относится к самому действию.', again);
      if (modal) {
        part.modal = true;
        if (hasFrame) {
          if (tokens[i]) outside('Перед «тэ» уже началось дополнение.', tokens[i]);
        } else if (v === 'ми' && (noun(tokens[i]) || adjective(tokens[i]))) {
          if (adjective(tokens[i])) part.quality = tokens[i++];
          if (!noun(tokens[i]) || i+1 !== tokens.length)
            outside('У «ми» здесь возможна одна именная группа.', tokens[i] || part.quality);
          part.object = tokens[i];
        } else {
          if (!tokens[i]) outside('Назовите действие. Для «ми» можно назвать желаемый предмет.', verb);
          part.action = clause([who, ...tokens.slice(i)], false, true);
          part.action.shared = true;
        }
        return part;
      }
      if (hasFrame && !content.has(v))
        outside('Рамка содержания проверяется только после «та», «мит», «ра», «тим», «ро», «нэм» и «мэу».', verb);
      if (v === 'ри') {
        const t = tokens[i];
        if (locations.has(t?.word)) part.role = {kind:'location', value:tokens[i++]};
        else if (adjective(t) && !noun(tokens[i+1])) part.property = tokens[i++];
        else if (noun(t) || (adjective(t) && noun(tokens[i+1]))) {
          if (adjective(t)) part.quality = tokens[i++];
          part.object = tokens[i++];
        } else if (t?.word !== 'ин')
          outside('После «ри» здесь проверяются признак, предмет или место, например «сим», «там» или «ин тив».', t || verb);
      } else if (!hasFrame && !withoutObject.has(v)) {
        part.mark = take('ас');
        // Keep the two scopes separate, even when both contain «ли».
        // Only accept a complete patient at the end of a plain main clause.
        if (voice.has(v)) {
          let q = i;
          while (tokens[q]?.word === 'ли') q++;
          if (objectQuantifiers.has(tokens[q]?.word)) {
            const head = tokens[q+1];
            const complete = tokens.length === q+2;
            const spatial = tokens.length === q+4 && ['ин','эн','куа'].includes(tokens[q+2].word) &&
              places.has(tokens[q+3].word);
            if ((noun(head) || registerNouns.has(head?.word)) && stock[head.word].op !== '-ам' && (complete || spatial)) {
              if (!complete || q-i > 1 || dependent ||
                  who.supplied || directive || phase || again || continuing || result)
                outside('Квантор объекта здесь проверяется только в простом действии с явным участником и одним существительным в единственном числе.', tokens[i]);
              return {...part, objectNegative:q === i ? null : tokens[i], quantity:tokens[q], object:head};
            }
          }
        }
        if (adjective(tokens[i]) && noun(tokens[i+1])) part.quality = tokens[i++];
        const obj = tokens[i];
        if (person(obj) || noun(obj)) {
          if (person(obj) && nominalOnly.has(v))
            outside('С этим глаголом здесь проверяется одно существительное в роли объекта.', obj);
          if (independent.has(v) && obj.word === who.word && ['и','а'].includes(who.word))
            check('Повтор того же «и» или «а» не обозначает самостоятельный объект. Самоссылки проверяются отдельно.', obj);
          part.object = tokens[i++];
        } else if (voice.has(v) && (obj?.word === 'сии' || obj?.word === 'наа')) {
          if (obj.word === 'наа' && !plural.has(canonical(who)))
            outside('«Наа» требует нескольких участников.', obj);
          part.link = tokens[i++];
        } else if (part.mark) check('После «ас» ожидается одно местоимение или существительное.', part.mark);
        else if (needsObject.has(v) && (!obj || ['куа','эн','ин'].includes(obj.word)))
          check('Для «' + v + '» сначала назовите объект, например «ил».', verb);
      }
      if (!dependent && !hasFrame && !directive && !again && !continuing &&
          (['ро','мэло'].includes(v) || (voice.has(v) && !who.supplied)) &&
          !negative && !phase && !time && !result && !part.mark &&
          !part.quality && noun(part.object) && owner(tokens[i])) part.owner = tokens[i++];
      const marker = tokens[i];
      if (!hasFrame && !part.owner && !part.role && ['куа','эн','ин'].includes(marker?.word)) {
        const value = tokens[i+1];
        if (!value) check('После «' + marker.word + '» ожидается участник или место.', marker);
        // As in Modality.readArguments, the first ин after a superlative
        // belongs to the property. It cannot also denote a place.
        if (marker.word === 'ин' && superlative(part.property)) {
          if (!noun(value) && !person(value))
            outside('Для сравнения здесь нужен один ориентир после «ин».', value);
          part.role = {kind:'reference', marker, value};
        } else if (marker.word === 'ин' && places.has(value.word)) {
          part.role = {kind:'place', marker, value};
        } else if (motion.has(v) && (noun(value) || person(value))) {
          part.role = {kind: {куа:'goal', эн:'source', ин:'place'}[marker.word], marker, value};
        } else if (transfer.has(v) && marker.word !== 'ин' && person(value)) {
          part.role = {kind: marker.word === 'куа' ? 'recipient' : 'giver', marker, value};
        } else if (v === 'мит' && noun(part.object) && !part.mark && marker.word === 'куа' && person(value)) {
          part.role = {kind:'recipient', marker, value};
        } else outside('После движения нужен ориентир. При передаче нужны предмет и явное местоимение.', marker);
        i += 2;
        if (part.role.kind !== 'reference' && noun(value) && owner(tokens[i])) part.role.owner = tokens[i++];
      }
      if (!dependent && !hasFrame && !again && !continuing &&
          (motion.has(v) || (v === 'мит' && !part.object && !part.role)) &&
          ['сиу','носу'].includes(tokens[i]?.word) &&
          (!part.role || (!part.role.owner && places.has(part.role.value.word)))) part.pace = tokens[i++];
      const extra = tokens[i];
      if (extra) {
        if (extra.word === 'ли') check('Отрицание «ли» ставят перед глаголом своего уровня.', extra);
        if (times.has(extra.word)) check('На этом уровне проверяется одна частица времени сразу после глагола.', extra);
        if (questions.has(extra.word)) check('Частица вопроса завершает свой уровень.', extra);
        if (motion.has(v) && landmarks.has(extra.word))
          outside('Возможна краткая цель движения. Для проверки назовите её с «куа».', extra);
        if (!hasFrame && withoutObject.has(v) && (noun(extra) || person(extra) || extra.word === 'ас'))
          check('У «' + v + '» здесь нет прямого объекта. Для цели движения есть «куа», для содержания надежды — «тэ».', extra);
        outside('В этой части осталось слово. Здесь поддерживаются один объект и не более одной дополнительной роли.', extra);
      }
      return part;
    }

    // A noun or demonstrative is never evidence for a missing pronoun.
    function copula(tokens) {
      let i = 0;
      const who = tokens[i++];
      const holder = noun(who) && owner(tokens[i]) ? tokens[i++] : null;
      const verb = tokens[i++];
      const part = {who, holder, verb};
      const t = tokens[i];
      if (verb?.word !== 'ри' || !t)
        outside('Здесь для именного подлежащего проверяется сказуемое с «ри».', verb || who);
      if (locations.has(t.word)) part.role = {kind:'location', value:tokens[i++]};
      else if (t.word === 'ин' && places.has(tokens[i+1]?.word))
        part.role = {kind:'place', marker:tokens[i++], value:tokens[i++]};
      else if (adjective(t) && !noun(tokens[i+1])) part.property = tokens[i++];
      else if (person(t)) part.object = tokens[i++];
      else if (noun(t) || (adjective(t) && noun(tokens[i+1]))) {
        if (adjective(t)) part.quality = tokens[i++];
        part.object = tokens[i++];
        if (owner(tokens[i])) part.owner = tokens[i++];
      }
      if (tokens[i]) outside('Здесь после «ри» проверяется одна группа.', tokens[i]);
      return part;
    }

    // Keep an open role in the tree. In particular эмир as an actor differs
    // from asking for a named person's identity, and эмки moves with its noun.
    function openQuestion(tokens) {
      const [ask, a, b, c, d] = tokens;
      const role = (gap, main) => ({kind:'open', gap, ask, main, child:main.action});
      const size = tokens.length;
      const time = t => times.has(t?.word);
      if (ask.word === 'эмси' && deictics.has(a?.word) && b?.word === 'ри' && noun(c) && size === 4)
        return role('owner', {who:a, verb:b, object:c});
      if (ask.word === 'эмбо' && (person(a) || noun(a))) {
        const holder = noun(a) && owner(b) ? b : null;
        const verb = holder ? c : b;
        if (verb?.word === 'ри' && size === (holder ? 4 : 3))
          return role('place', {who:a, holder, verb});
      }
      if (ask.word === 'эмлу' && person(a) && !tokens.some(t => t.word === 'мо'))
        return role('when', clause(tokens.slice(1), false, true));
      if (['эмкуа','эмэн','эмбо'].includes(ask.word) && person(a) && motion.has(b?.word)) {
        const main = clause(tokens.slice(1), false, true);
        if (!main.role && !main.continuing)
          return role({эмкуа:'goal', эмэн:'source', эмбо:'place'}[ask.word], main);
      }
      if (ask.word === 'эмир') {
        if (person(a) && b?.word === 'ри' && (size === 3 || (size === 4 && time(c))))
          return role('identity', {who:a, verb:b, time:c});
        if (voice.has(a?.word) && b?.word === 'эмир' && size === 3)
          return role('pair', {verb:a, object:b});
        if (voice.has(a?.word) && noun(tokens.at(-1))) {
          if (size === 3) return role('actor', {verb:a, object:b});
          if (size === 5 && time(b) && c.word === 'ка')
            return role('actor', {verb:a, time:b, result:c, object:d});
        }
        if (a?.word === 'мит' && size === 2) return role('actor', {verb:a});
        if (a?.word === 'ми' && ['ву','но','нум'].includes(b?.word) && size === 3)
          return role('actor', {verb:a, modal:true, action:{verb:b, shared:true}});
        if (a?.word === 'ри' && b?.word === 'ин' && places.has(c?.word) && size === 4)
          return role('actor', {verb:a, role:{kind:'place', marker:b, value:c}});
      }
      if (ask.word === 'эмас') {
        if (person(a) && (voice.has(b?.word) || ['нум','ву','мэло','нэм','ро','рэл','тим','ми'].includes(b?.word)) &&
            (size === 3 || (size === 4 && time(c))))
          return role('object', {who:a, verb:b, time:c, modal:b.word === 'ми'});
        if (person(a) && modals.has(b?.word) && (voice.has(c?.word) || ['нум','ву'].includes(c?.word)) && size === 4)
          return role('object', {who:a, verb:b, modal:true, action:{who:a, shared:true, verb:c}});
        if (a?.word === 'эн' && stock[b?.word]?.op === '-ам' && person(c) && voice.has(d?.word) && size === 5)
          return role('selection', {who:c, verb:d, restrictor:{words:[a,b]}});
        if (a?.word === 'эн' && simpleAdjective(b) && c?.word === 'эла' && simpleAdjective(d) && b.word !== d.word && size === 5)
          return role('choice', {restrictor:{words:[a,b,c,d]}});
        if (a?.word === 'ри' && ['ин','ба','ни','бо'].includes(b?.word) && noun(c) && size === 4)
          return role('subject', {verb:a, role:{kind:'place', marker:b, value:c}});
      }
      if (ask.word === 'эмки' && noun(a) && stock[a.word].op !== '-ам') {
        if (person(b) && voice.has(c?.word) && size === 4)
          return role('countObject', {counted:a, who:b, verb:c});
        if (b?.word === 'ри' && c?.word === 'ин' && places.has(d?.word) && size === 5)
          return role('countSubject', {counted:a, verb:b, role:{kind:'place', marker:c, value:d}});
      }
      outside('Эта форма открытого вопроса пока за границей разбора.', ask);
    }

    // Narrower than the explicit grammar. Each family has its own recovery
    // conditions in YesNoQuestions, DialogueDetails or Conversation.
    function mayRestore(main, child) {
      const {verb:{word:v}, role} = main;
      if (main.directive) return true;
      if (!main.question || role?.owner || main.again || (main.pace && !motion.has(v))) return false;
      if (child) return main.modal || child.ask || child.relative;
      if (main.owner) return v === 'ро';
      if (emotions.has(v) || main.modal) return true;
      if (['но','ву','нум','бис'].includes(v) && !main.object && !main.link && !role) return true;
      if (main.continuing) return false;
      if (motion.has(v)) return !role || places.has(role.value.word);
      if (v === 'ри') return !main.negative && !main.phase && !main.time && !main.result &&
        ((role?.kind === 'place' && !main.property && !main.object) || (main.property && !role));
      if (voice.has(v)) return (main.object || main.link) && !main.quality;
      if (v === 'сум') return !main.mark && !role;
      return transfer.has(v) && ['ил','вус'].includes(main.object?.word) &&
        !main.quality && !main.mark && role?.kind !== 'place';
    }

    // The operator is also the dependent verb. Dropping the frame changes
    // the meaning, so never supply an omitted close here.
    function desireContrast(tokens) {
      const [who, verb, next, inner, close] = tokens;
      if (!person(who) || verb?.word !== 'ми') return;
      if (tokens.length === 3 && next.word === verb.word)
        return {kind:'statement', main:{who, verb, continuing:next}};
      if (tokens.length === 5 && next.word === 'тэ' && inner.word === verb.word && close.word === 'эт')
        return {kind:'statement', main:{who, verb, modal:true},
          child:{who, verb:inner, shared:true}, frame:{open:next, close}, complete:false};
    }

    function utterance(tokens, ending, single) {
      const first = tokens[0];
      if (tokens.length === 1 && (answers.has(first.word) || ['мали','малу'].includes(first.word))) {
        if (ending?.raw === '?') outside('Переспрос одним словом требует контекста.', first);
        return answers.has(first.word) ? {kind:'answer', answer:first} : {kind:'courtesy', courtesy:first};
      }
      if (openWords.has(first.word)) {
        if (single && ['эмбо','эмкуа','эмэн'].includes(first.word) &&
            (motion.has(tokens[1]?.word) || tokens[1]?.word === 'ри'))
          tokens = [first, listener, ...tokens.slice(1)];
        return openQuestion(tokens);
      }
      let moment = moments.has(first.word) ? tokens.shift() : null;
      if (!tokens.length) outside('Указано время без действия.', moment);
      const hasQuestion = questions.has(tokens.at(-1)?.word);
      const head = tokens[0];
      if (single && (head.word === 'мо' || (hasQuestion &&
          (verbs.has(head.word) || modals.has(head.word) || head.word === 'ли'))))
        tokens = [listener, ...tokens];
      const open = tokens.findIndex(t => t.word === 'тэ');
      const close = tokens.findIndex(t => t.word === 'эт');
      const complete = open >= 0 && close < 0;
      if (open >= 0 && tokens.slice(open+1).some(t => t.word === 'тэ'))
        outside('Здесь разбирается одна вложенная мысль. Границы остальных рамок видны ниже.', tokens[open]);
      const question = !complete && questions.has(tokens.at(-1)?.word) ? tokens.at(-1) : null;
      const end = tokens.length - Number(!!question);
      if (close >= 0 && close !== end-1)
        outside('После целой рамки здесь возможна только частица внешнего вопроса.', tokens[close+1]);
      const body = tokens.slice(0, open < 0 ? end : open);
      // TemporalAdverbs.splitAdverb accepts either edge of the clause,
      // before a possible outer question. Never lift a nested adverb.
      if (open < 0 && moments.has(body.at(-1)?.word)) {
        if (moment) outside('Здесь разбирается одно наречие времени.', body.at(-1));
        moment = body.pop();
        if (!body.length) outside('Указано время без действия.', moment);
      }
      const relative = open === 3 && body[2].word === 'ир' && voice.has(body[1].word) &&
        tokens[open+1]?.word === 'тэр' && voice.has(tokens[open+2]?.word) &&
        stock[tokens[open+3]?.word]?.group === 'Существительные' && close === open+4 && question;
      const focus = body.find(t => t.word === 'бу');
      if (focus) body.splice(body.indexOf(focus), 1);
      const main = open < 0 && (noun(body[0]) || deictics.has(body[0]?.word))
        ? copula(body) : clause(body, open >= 0 && !relative);
      if (focus) {
        const tail = tokens[tokens.indexOf(focus)-1];
        const target = tail && (tail === main.who ? 'actor' : tail === (main.result || main.time || main.verb) ? 'action'
          : tail === main.object ? 'item' : tail === main.role?.value ? main.role.kind : null);
        const simpleObject = target === 'item' && voice.has(main.verb.word) && noun(main.object) && !main.role && !main.quantity && !relative;
        const transferObject = transfer.has(main.verb.word) && ['ил','вус'].includes(main.object?.word);
        if (!(simpleObject || transferObject) || main.mark ||
            main.directive || main.again || main.continuing || main.quality || main.role?.kind === 'place' ||
            !target || main.who.supplied)
          outside('Здесь «бу» ограничивает предмет или одну роль при передаче воды или еды.', focus);
        main.focus = {token:focus, target};
      }
      if (moment) {
        if (!motion.has(main.verb.word) || main.continuing || main.pace || main.again || main.directive || main.role?.owner ||
            (main.role && !places.has(main.role.value.word))) outside('Здесь проверяется время движения.', moment);
        const fixed = {лэлэ:'лэ', лоло:'ло', лулу:'лу'}[moment.word];
        if (main.time && fixed && fixed !== main.time.word)
          check('Наречие и частица указывают на разное время.', main.time);
        main.moment = moment;
      }
      if (main.directive && question) outside('Вопрос о побуждении требует отдельного разбора.', question);
      main.question = question;
      const result = {kind:question ? 'question' : main.directive ? 'directive' : 'statement', main, complete};
      if (main.action) result.child = main.action;
      if (relative) {
        result.child = {relative:true, who:tokens[open+1], verb:tokens[open+2], object:tokens[open+3]};
      } else if (open >= 0) {
        const until = complete ? end : close;
        const q = questions.has(tokens[until-1]?.word) ? tokens[until-1] : null;
        if (q && main.verb.word !== 'та')
          outside('Внутренний вопрос здесь поддержан только при «та». Для внешнего вопроса верните «эт» перед частицей.', q);
        const inner = tokens.slice(open+1, until-Number(!!q));
        if (main.verb.word === 'та' && inner.length === 3 && inner[0].word === 'эмбо' &&
            person(inner[1]) && inner[2].word === 'ри' && !q && !complete && question &&
            !main.negative && !main.time && !main.phase && !main.result) {
          result.child = {ask:inner[0], who:inner[1], verb:inner[2]};
        } else {
          const shared = main.modal && !person(inner[0]);
          result.child = clause(shared ? [main.who, ...inner] : inner, false, true);
          if (shared) result.child.shared = true;
        }
        result.child.question = q;
      }
      if (main.who.supplied && !mayRestore(main, result.child))
        outside('Для такой фразы назовите участника явно.', head);
      if (!question && ending?.raw === '?')
        check(result.child?.question
          ? 'Вопрос внутри мысли. Чтобы спросить о всей реплике, закройте её «эт» и добавьте внешнее «эм».'
          : 'Знак вопроса сам не задаёт вид вопроса. В этом образце в конце ожидается «эм», «лам» или «лим».', ending);
      return result;
    }

    // A standalone noun group, pronoun, numeral or adverb has no antecedent
    // here. Report its shape, never classify it as a complete assertion.
    function fragment(list) {
      const [a,b,c] = list;
      if (list.length === 1) {
        if (person(a)) return 'person';
        if (deictics.has(a.word)) return 'pointing';
        if (locations.has(a.word)) return 'location';
        if (moments.has(a.word)) return 'moment';
      }
      if (a.word === 'па')
        check('«Па» разделяет части большого числа. Сначала назовите число, например «кити па нэ».', a);
      const digit = stock[a.word]?.group === 'Числительные' && !['ит','тэл'].includes(a.word);
      if (digit && !c && stock[b?.word]?.op === '-ам')
        check('После числа используйте имя без «-ам». Попробуйте «' + a.word + ' ' + stock[b.word].base + '».', b);
      if (digit && (!b || (noun(b) && !c))) return 'count';
      const prep = ['ин','ба','ни','бо'].includes(a.word);
      const value = prep || adjective(a) ? b : a;
      const tail = value === a ? b : c;
      if (noun(value) && (!tail || owner(tail)) && list.at(-1) === (tail || value)) return prep ? 'place' : 'noun';
      return null;
    }

    return (tokens, single = false) => {
      try {
        if (!tokens.length) return {status:'empty'};
        const issue = tokens.find(t => t.error);
        if (issue) outside('Сначала проверьте выделенное место. ' + issue.error, issue);
        const unknown = tokens.find(t => t.word && t.source !== 'Атлас');
        if (unknown?.word === 'сул') {
          const main = readBoundOwner(stock, tokens);
          if (main) return {status:'ok', kind:'statement', main};
          outside('Для «сул» нужна отдельная фраза с личным местоимением и ясными границами дополнения. При сомнении назовите владельца явно.', unknown);
        }
        // @study
        if (unknown) outside('Слово из пробы. Его значение доступно ниже. Эта конструкция не входит в основной разбор.', unknown);
        // @end
        // @core if (unknown) outside('Эта конструкция не входит в основной разбор.', unknown);
        const list = tokens.slice();
        const ending = ['.', '!', '?'].includes(list.at(-1).raw) ? list.pop() : null;
        // A separated leading answer has no visible antecedent here.
        // It never becomes a negation or an argument of the next clause.
        let answer, preface, address;
        if (list.length >= 3 && answers.has(list[0].word) && [',','.'].includes(list[1].raw)) {
          preface = list[0];
          list.splice(0, 2);
        }
        if (list.length >= 3 && ((list[1].raw === ',' && stock[list[0].word]?.op === '-ун') ||
            ([',','.'].includes(list[1].raw) && ['мали','малу'].includes(list[0].word)))) {
          address = list[0];
          list.splice(0, 2);
        }
        if (list.at(-2)?.raw === '?' && answers.has(list.at(-1)?.word) && ending?.raw !== '?')
          answer = list.pop();
        const boundary = answer ? list.pop() : ending;
        const other = list.find(t => !t.word);
        if (other) outside('Проверьте одну фразу без цитат и вставок. После вопроса можно добавить «ла» или «ли».', other);
        if (!list.length) outside('Введите слова реплики.', boundary);
        const shape = !answer && ending?.raw !== '?' && fragment(list);
        if (shape) return {status:'outside', fragment:shape, words:list, address, preface,
          text:'Это отдельная группа. Без предыдущей реплики нельзя установить её роль в разговоре.'};
        const desire = !preface && !address && !answer && (!ending || ending.raw === '.')
          ? desireContrast(list) : null;
        const result = desire || utterance(list, boundary, single === true);
        if (result.main?.quantity && (address || preface || ending?.raw === '!'))
          outside('Для объекта с квантором проверьте отдельное сообщение или вопрос.', address || preface || ending);
        if (answer && result.kind !== 'question') outside('Ответ «ла» или «ли» требует вопроса о целом сообщении.', answer);
        if (address) result.address = address;
        if (preface) {
          if (result.kind === 'answer' || answer) outside('Проверяется один короткий ответ за раз.', preface);
          result.preface = preface;
        }
        if (answer) result.answer = answer;
        if (result.main?.quantity) {
          result.main.coverage = coverage(result.main);
          if (answer) result.main.replyCoverage = coverage(result.main, answer.word === 'ли');
        }
        return {status:'ok', ...result};
      } catch (e) {
        if (e instanceof Stop) return e;
        throw e;
      }
    };
  }
  // @study
  // Optional nominal subject trial. Restrict both noun slots to the same 33
  // roots and their plurals as Morphology.nounForms, retaining the written
  // pronoun for highlighting and the canonical person for comparison.
  function prepareNominalDegree(stock) {
    function nominal(w) {
      const base = stock[w]?.op === '-ам' ? stock[w].base : w;
      return stock[base]?.group === 'Существительные' || registerNouns.has(base);
    }
    return tokens => {
      if (!tokens || tokens.length < 5 || tokens.length > 8 || tokens.at(-1).end > 4096) return;
      const end = tokens.at(-1).raw;
      const body = ['.', '?'].includes(end) ? tokens.slice(0,-1) : tokens.slice();
      if (body.some(t => !t.word || t.error || t.source !== 'Атлас')) return;
      const q = questions.has(body.at(-1).word) ? body.pop().word : '';
      if ((q && end === '.') || (!q && end === '?')) return;
      const ws = body.map(t => t.word);
      const [who,verb,marker,adj] = ws;
      if (!nominal(who) || verb !== 'ри') return;
      const value = body.at(-1);
      if (!nominal(value.word) && !isPerson(stock, value)) return;
      const parts = [['Что описываем',0,0],['Связка',1,1]];
      let degree, root, note;
      if (['ув','ов','нал'].includes(marker)) {
        if (stock[adj]?.group !== 'Прилагательные') return;
        if (marker === 'нал' ? ws.length !== 5 : ws.length !== 6 || ws[4] !== 'эн') return;
        degree = marker;
        root = adj;
        parts.push(['Степень',2,2],['Признак',3,3],['Ориентир сравнения',4,ws.length-1]);
        note = {ув:'Признак выражен сильнее, чем у ориентира.',
          ов:'Признак выражен слабее, чем у ориентира.',
          нал:'Равная степень признака. Ориентир следует сразу за признаком.'}[marker];
      } else {
        if (ws.length !== 5 || ws[3] !== 'ин') return;
        const high = stock[marker]?.op === 'долгота';
        root = high ? stock[marker].base : marker;
        if (stock[root]?.group !== 'Прилагательные' || (!high && !places.has(value.word))) return;
        degree = high ? 'max' : 'place';
        parts.push([high ? 'Превосходная степень' : 'Признак',2,2],
          [high ? 'Группа сравнения' : 'Где',3,4]);
        note = high ? 'После превосходной степени «ин» задаёт группу сравнения. Уточните, кто в неё входит.'
          : 'Здесь «ин» указывает место. Удлинение первой гласной признака изменит смысл.';
      }
      if (q) parts.push(['Вопрос',ws.length,ws.length]);
      return {kind:q ? 'question' : 'statement', parts, notes:[note],
        reading:[who,degree,root,stock[value.word].alias ?? value.word,q]};
    };
  }
  return {prepare, readBoundOwner, prepareNominalDegree};
  // @end
  // @core return {prepare, readBoundOwner};
})();
