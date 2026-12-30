// The offline partner has no access to the world, the microphone or a durable profile.
// Rebuild first-person facts from the supplied two-person conversation on each turn.
(() => {
  'use strict';
  const say = (kind, text, ru, en) => ({kind, text, ru, en});
  const unknown = () => say('unknown', 'и ли та.', 'Я не знаю.', 'I don’t know.');
  const repair = () => say('repair', 'и ли тим. малэ, мо ролу мит то.',
    'Я не понимаю. Повтори, пожалуйста.', 'I don’t understand. Could you say that again?');
  const get = w => Object.hasOwn(window.LAIU.words, w) ? window.LAIU.words[w] : undefined;
  const noun = w => {
    const item = get(w);
    return item?.group === 'Существительные' ||
      (item?.op === '-ам' && get(item.base)?.group === 'Существительные');
  };
  const quality = w => get(w)?.group === 'Прилагательные';
  const nominal = arg => {
    const words = arg.split(' ');
    return words.length === 1 ? noun(arg) :
      words.length === 2 && quality(words[0]) && noun(words[1]);
  };
  const gloss = arg => {
    const words = arg.split(' ');
    return [words.map(w => get(w).d).join(' · '),
      words.map(w => window.laiuRoman(window.LAIU.en[w])).join(' · ')];
  };
  function normal(text) {
    return (window.laiuInput || String)(String(text || '').toLowerCase()).trim().replace(/\s+/gu, ' ');
  }

  // Accusatives for natural, short bilingual replies. For arbitrary topics we
  // show the exact dictionary glosses rather than guessing nominal inflection.
  const likes = new Map([
    ['ну', ['луну', 'the moon']], ['ариам', ['звёзды', 'stars']], ['ар', ['солнце', 'the sun']],
    ['боа', ['небо', 'the sky']], ['тив', ['сад', 'the garden']], ['или', ['реку', 'the river']],
    ['нувэ', ['море', 'the sea']], ['тиам', ['деревья', 'trees']], ['нупан', ['дождь', 'rain']],
    ['нусат', ['зиму', 'winter']], ['вукипу', ['весну', 'spring']], ['повису', ['закат', 'sunsets']],
    ['вубан', ['кошек', 'cats']], ['вумипо', ['котят', 'kittens']], ['вабум', ['собак', 'dogs']],
    ['пипу', ['кроликов', 'rabbits']], ['випику', ['светлячков', 'fireflies']],
    ['мэлуми вумипо', ['пушистого котёнка', 'the fluffy kitten']],
    ['бимосу', ['музыку', 'music']], ['биром', ['песни', 'songs']],
    ['нумису', ['колыбельные', 'lullabies']], ['биван', ['гитару', 'the guitar']],
    ['мэра', ['сказки', 'fairy tales']], ['мэми', ['сны', 'dreams']],
    ['тасон', ['книги', 'books']], ['тавис', ['науку', 'science']],
    ['мэпабу', ['стихи', 'poetry']], ['кипос', ['игры', 'games']],
    ['нэпу', ['чай', 'tea']], ['пувир', ['какао', 'cocoa']], ['пубэн', ['кофе', 'coffee']],
    ['пувими пувир', ['тёплое какао', 'warm cocoa']], ['пулика', ['печенье', 'cookies']],
    ['вимису', ['клубнику', 'strawberries']], ['мэмуку', ['мороженое', 'ice cream']],
    ['муром', ['мурлыканье', 'purring']], ['мипуло', ['моти', 'mochi']],
    ['мукан', ['мёд', 'honey']], ['порим', ['шоколад', 'chocolate']]
  ]);
  const associations = new Map([
    ['ну','ариам'], ['ариам','ну'], ['ар','повису'], ['боа','нупан'], ['тив','тиам'],
    ['пувир','пулика'], ['нэпу','мипуло'], ['пубэн','порим'], ['вумипо','муром'],
    ['вубан','вумипо'], ['бимосу','биром'], ['биром','биван'], ['тасон','мэра'],
    ['тавис','ариам'], ['мэра','вумипо'], ['мэми','ну']
  ]);
  const stories = [
    ['ви вумипо пи ну. вумипо ми вэл ну. ну ри бо тив.',
     'Маленький котёнок видит луну. Ему хочется обнять её. А луна высоко над садом.',
     'A little kitten sees the moon. The kitten wants to hug it. The moon is above the garden.'],
    ['вумипо му нобипу куа ну. ну но ба нобипу. ариам пунар вумипо.',
     'Котёнок даёт луне подушку. Луна спит на подушке. Звёзды ищут котёнка.',
     'The kitten gives the moon a pillow. The moon sleeps on it. The stars are looking for the kitten.']
  ];
  const tale = history => say('story', ...stories.find(row => row[0] !== history.at(-1)?.text));
  const comfort = () => say('support', 'и ри тоу. а ми мит лэм то эм?',
    'Я здесь. Хочешь об этом поговорить?', 'I’m here. Do you want to talk about it?');
  const listening = () => say('support', 'и бис а.', 'Я тебя слушаю.', 'I’m listening.');
  const like = (arg, why = false) => {
    const [ru, en] = likes.get(arg);
    return why ?
      say('follow', 'эмри а мил ' + arg + '?', 'За что ты любишь ' + ru + '?', 'Why do you love ' + en + '?') :
      say('follow', 'а мил ' + arg + ' эм?', 'Любишь ' + ru + '?', 'Do you like ' + en + '?');
  };
  const subject = arg => {
    const [ru, en] = gloss(arg);
    return say('topic', 'а ми мит лэм ' + arg + ' эм?',
      'Хочешь поговорить на эту тему? «' + ru + '».', 'Want to talk about this topic? “' + en + '”.');
  };
  function discuss(arg, history) {
    if (arg === 'мэра') return tale(history);
    const other = associations.get(arg);
    if (other && !history.slice(-2).some(h => h.text === like(other).text)) return like(other);
    if (likes.has(arg)) return like(arg);
    const [ru, en] = gloss(arg);
    return say('topic', 'эмас а мит лэм ' + arg + '?',
      'Что скажешь на эту тему? «' + ru + '».', 'What would you say on this topic? “' + en + '”.');
  }
  const speakers = new Set(['и', 'а']);
  const motion = new Set(['ки', 'роки', 'ру', 'пунат']);
  const objects = new Set(['мил', 'ми', 'нум', 'ву', 'пи', 'би', 'бис', 'та', 'тим',
    'ро', 'мэло', 'нэм', 'сум', 'ко']);
  const days = new Set(['тумло','тумлэ','тумлу']);
  const tense = new Set(['ло','лэ','лу']);
  const holes = new Set(['эмас','эмбо','эмкуа','эмэн','эмлу']);
  function parse(text) {
    // Deliberately exclude quotations, vocatives, multiple sentences, ownership,
    // intensifiers and subordinate clauses from the simple fact store.
    if (!/^[аиэоуктпбвсмнрл ]+[.!?]?$/u.test(text)) return null;
    const tokens = text.replace(/[.!?]$/, '').split(' ');
    const day = days.has(tokens[0]) ? tokens.shift() : '';
    const hole = holes.has(tokens[0]) ? tokens.shift() : '';
    const polar = ['эм','лам','лим'].includes(tokens.at(-1));
    if (polar) tokens.pop();
    if ((polar && hole) || (text.endsWith('?') && !polar && !hole) ||
        (/[.!]$/.test(text) && (polar || hole))) return null;
    const actor = speakers.has(tokens[0]) ? tokens.shift() : (polar || hole ? 'а' : '');
    if (!actor) return null;
    const negative = tokens[0] === 'ли';
    if (negative) tokens.shift();
    const verb = tokens.shift();
    const time = tense.has(tokens[0]) ? tokens.shift() : '';
    if (day && time && day !== 'тумлэ' && day !== 'тум' + time) return null;
    const marker = ['ас','ин','эн','куа'].includes(tokens[0]) ? tokens.shift() : '';
    const arg = tokens.join(' ');
    if (marker && !arg) return null;
    if (objects.has(verb)) {
      if (marker && marker !== 'ас') return null;
      if (hole ? hole !== 'эмас' || arg : !nominal(arg)) return null;
    } else if (verb === 'ри') {
      if (hole ? hole !== 'эмбо' || arg : marker === 'ин' ? !nominal(arg) : marker || !quality(arg))
        return null;
    } else if (motion.has(verb)) {
      if (hole && (!['эмбо','эмкуа','эмэн','эмлу'].includes(hole) || arg || day)) return null;
      if (arg && (!['куа','эн','ин'].includes(marker) || !nominal(arg))) return null;
    } else return null;
    return {actor, day, time, verb, hole, polar, negative, arg, marker: marker === 'ас' ? '' : marker};
  }
  function infer(text, expanded, previous) {
    const direct = parse((normal(expanded) || text).replace(/^мали, /, ''));
    if (direct || expanded || !previous) return direct;
    // A one-word answer belongs only to the last direct question. Never
    // collapse a double question to the one asked more recently.
    const prompts = normal(previous).split(/[.!]/u).map(s => s.trim()).filter(Boolean);
    if (prompts.length !== 1 || !prompts[0].endsWith('?')) return null;
    const q = parse(prompts[0]);
    if (q?.actor !== 'а' || /[?]/.test(text)) return null;
    const word = text.replace(/[.!]$/, '');
    if (q.polar && ['ла','ли'].includes(word)) {
      return {...q, actor:'и', polar:false, negative:word === 'ла' ? q.negative : !q.negative};
    }
    if (!q.hole) return null;
    const suffix = q.time ? ' ' + q.time : '';
    const stem = 'и ' + (q.negative ? 'ли ' : '') + q.verb + suffix;
    if (q.hole === 'эмлу') return days.has(word) ? parse(word + ' ' + stem) : null;
    if (!nominal(word)) return null;
    const prep = {эмас:'',эмбо:'ин ',эмкуа:'куа ',эмэн:'эн '}[q.hole];
    return parse(stem + ' ' + prep + word);
  }
  function evidence(q, history) {
    const relevant = [];
    // Only the speaker's own reports, never Lia's questions, guesses or replies.
    for (let i=0; i<history.length; i++) {
      const row = history[i];
      if (row.state && !['ok','context'].includes(row.state)) continue;
      const fact = infer(normal(row.user), row.expanded, history[i-1]?.text);
      if (fact?.actor !== 'и' || fact.polar || fact.hole ||
          fact.verb !== q.verb || fact.time !== q.time) continue;
      if (q.hole === 'эмлу') {
        if (!fact.day || fact.arg) continue;
      } else {
        const marker = {эмкуа:'куа',эмэн:'эн',эмбо:'ин',эмас:''}[q.hole] ?? q.marker;
        if (fact.day !== q.day || fact.marker !== marker || (!q.hole && fact.arg !== q.arg)) continue;
      }
      relevant.push(fact);
    }
    return relevant;
  }
  function recall(q, history) {
    const rows = evidence(q, history);
    if (!rows.length) return unknown();
    if (q.polar) {
      if (rows.some(f => f.negative !== rows[0].negative)) return clarify();
      return rows[0].negative === q.negative ?
        say('memory', 'ла.', 'Да, всё верно.', 'Yes, that’s right.') :
        say('memory', 'ли.', 'Нет, наоборот.', 'No, the opposite.');
    }
    const target = f => q.hole === 'эмлу' ? f.day : f.arg;
    const matching = new Set(rows.filter(f => f.negative === q.negative).map(target));
    if (!matching.size) return unknown();
    const [answer] = matching;
    if (matching.size > 1 || rows.some(f => target(f) === answer && f.negative !== q.negative))
      return clarify();
    const [ru, en] = gloss(answer);
    if (q.hole === 'эмлу' && q.time) {
      // The one-word calendar rule applies to questions addressed to the
      // listener. Here it is the questioner asking about their own plans.
      if (q.verb !== 'роки' || q.time !== 'лу' || q.negative) return clarify();
      return say('memory', answer + ' а роки лу.', 'Ты вернёшься ' + ru + '.', 'You’ll come back ' + en + '.');
    }
    return say('memory', answer + '.', ru + '.', en + '.');
  }
  function clarify() {
    return say('repair', 'малэ, мо ролу мит то.', 'Повтори это, пожалуйста.', 'Please say that again.');
  }

  // A small group of directly checkable relations independent of a conversation.
  const classes = new Map([
    ['вумипо','вубан'], ['вубан','вэви'], ['вабум','вэви'], ['пипу','вэви'],
    ['витупу','вэви'], ['вэмипу','вэви'], ['вэбиво','вэви'], ['вупобо','вэви'],
    ['вэбэн','вэви'], ['вумаку','вэви'], ['випику','вэви'], ['вовипо','вэви'],
    ['нэпу','набум'], ['пувир','набум'], ['нубон','набум'], ['пубэн','набум'],
    ['пулика','вус'], ['пува','вус'], ['порим','вус'], ['мипуло','вус'], ['вакуба','вус'],
    ['ти','вунос'], ['мотон','вакипо'], ['сэтупо','тавис'], ['нумису','биром'],
    ['бэмусу','бэ'], ['муром','бэ'], ['бамуку','бэ'], ['ар','ари'], ['мэра','мэсэр']
  ]);
  function category(arg) {
    const type = classes.get(arg);
    const [ru, en] = gloss(arg), [kind, name] = gloss(type);
    return say('knowledge', arg + ' ри ' + type + '.', ru + ' — ' + kind + '.', en + ' — ' + name + '.');
  }
  function persona(q) {
    // Character preferences do not entail real perception, a relationship or
    // promises about future events. Do not extrapolate them to other tenses.
    if (q.time && q.time !== 'лэ' || q.day) return unknown();
    if (q.hole === 'эмбо' && q.verb === 'ри' && !q.negative)
      return say('persona','и ри тоу.', 'Я здесь.', 'I’m here.');
    if (q.hole === 'эмас' && !q.negative) {
      if (q.verb === 'мил') return say('persona','и мил бимосу. а мил бимосу эм?',
        'Я люблю музыку. А ты любишь музыку?', 'I love music. Do you love music?');
      if (q.verb === 'ми') return say('persona','и ми мит лэм мэра.',
        'Хочу поговорить о сказке.', 'I want to talk about a fairy tale.');
      if (q.verb === 'ко') return listening();
      if (q.verb === 'пи') return say('persona','и мэти тив.', 'Я представляю сад.', 'I’m imagining a garden.');
    }
    if (q.polar && q.verb === 'мил' && likes.has(q.arg)) {
      const [ru, en] = likes.get(q.arg);
      return say('preference', 'и мил ' + q.arg + '.', 'Я люблю ' + ru + '.', 'I love ' + en + '.');
    }
    return unknown();
  }
  function respond(f, history) {
    const {verb:v, arg, negative:no, time} = f;
    if (f.day || time === 'лу' || time === 'ло') {
      if (!no && v === 'ки' && !arg && ['ло','лу'].includes(time))
        return say('follow', 'эмкуа а ки ' + time + '?',
          time === 'лу' ? 'Куда ты пойдёшь?' : 'Куда ты шёл?', time === 'лу' ? 'Where will you go?' : 'Where were you going?');
      return listening();
    }
    if (v === 'ри') {
      if (!no && ['мэринэ','мэнэр'].includes(arg)) return comfort();
      if (!no && ['вэн','нумипул'].includes(arg))
        return say('support', 'а ми но эм?', 'Хочешь спать?', 'Do you want to sleep?');
      if (!no && arg === 'мабан')
        return say('follow', 'эмри а ри мабан?', 'Что тебя радует?', 'What makes you happy?');
      return listening();
    }
    if (motion.has(v)) {
      if (!arg && !no) return say('follow', 'эмкуа а ' + v + '?',
        'Куда ты направляешься?', 'Where are you headed?');
      if (v === 'ки' && f.marker === 'эн' && !no)
        return say('follow','эмкуа а ки?', 'Куда идёшь?', 'Where are you walking to?');
      if (arg && !no) return subject(arg);
      return listening();
    }
    if (no && ['мил','ми','нум','ву'].includes(v))
      return say('follow','эмас а ' + v + '?',
        {мил:'А что ты любишь?',ми:'А чего тебе хочется?',нум:'А что ты пьёшь?',ву:'А что ты ешь?'}[v],
        {мил:'What do you love?',ми:'What would you like?',нум:'What are you drinking?',ву:'What are you eating?'}[v]);
    if (!no && ['мэло','нэм'].includes(v)) return comfort();
    if (no) return listening();
    if (v === 'мил' && likes.has(arg)) return like(arg,true);
    if (v === 'ми' && arg === 'мэра') return tale(history);
    if (v === 'ми' && arg === 'мэлут') return listening();
    if (['пи','би','ву','нум','ми','сум'].includes(v) && likes.has(arg)) return like(arg);
    if (nominal(arg)) return subject(arg);
    return listening();
  }
  function reply(text, history = [], report = {}) {
    const input = normal(text);
    const previous = history.at(-1);
    if (!input || input.length > 420 || ['invalid','unknown'].includes(report.state)) return repair();
    const main = input.replace(/[.!?]$/u, '');
    // A rising question without a question marker is not a declaration or consent.
    if (input.endsWith('?') && !/^(?:мали, )?эм/u.test(main) && !/ (?:эм|лам|лим)$/u.test(main))
      return repair();
    const request = main.replace(/^мали, /, '').replace(/^(?:малэ, )?(?:а )?мо /, 'мо ');
    if (['мо ролу мит то','мо ролу мит'].includes(request)) {
      if (previous?.text && previous.ru && previous.en)
        return say('repeat',previous.text,previous.ru,previous.en);
      return clarify();
    }
    if (main === 'мали') return history.length ?
      say('hello','мали. а ри мабан эм?', 'Привет! Ты в хорошем настроении?', 'Hi! Are you happy?') :
      say('hello','мали. эмас а мил?', 'Привет! Что ты любишь?', 'Hi! What do you love?');
    if (main === 'малу') return say('thanks','и ри мабан.', 'Я рада.', 'I’m glad.');
    if (main === 'ал мэмиам куа а' || main === 'и ми но')
      return say('night','ал мэмиам куа а!', 'Добрых тебе снов!', 'Sweet dreams!');
    if (request === 'мо мит мэра куа и' || request === 'мо мит мэра') return tale(history);
    if (input.endsWith('?')) {
      if (main === 'эмир мит') return say('persona','и мит.', 'Говорю я.', 'I’m speaking.');
      if (['эмти а ри','эмир а ри'].includes(main))
        return main === 'эмти а ри' ?
          say('persona','и ри мэнат. а ри мабан эм?', 'Я спокойна. А ты в хорошем настроении?', 'I’m calm. Are you happy?') :
          say('persona','и ми пум а.', 'Я хочу тебе помочь.', 'I want to help you.');
      if (/^(?:а )?(?:ли )?пи (?:ас )?и эм$/.test(main))
        return say('persona', 'и ли пи а.', 'Я тебя не вижу.', 'I can’t see you.');
      if (/^(?:а )?(?:ли )?бис (?:ас )?и эм$/.test(main)) return listening();
      if (/^(?:а )?(?:ли )?ри тоу эм$/.test(main))
        return say('persona', 'и ри тоу.', 'Я здесь.', 'I’m here.');
      if (/^(?:а )?(?:ли )?мил (?:ас )?и эм$/.test(main))
        return say('support','и ри тоу. и бис а.', 'Я здесь. Я тебя слушаю.', 'I’m here. I’m listening.');
    }
    if (/^и (?:лэ )?(?:нэм|мэло|мэу на нэм|нэм на мэу)(?: тэ .+)?$/.test(main) &&
        !input.endsWith('?')) return comfort();
    if (main === 'и мил а') return say('support','малу. и ри тоу.', 'Спасибо. Я здесь.', 'Thanks. I’m here.');
    if (['и ли тим', 'и ли тим то'].includes(main)) return say('repair','и тал пум а эм?',
      'Можно тебе помочь?', 'May I help you?');

    const topic = /^(?:мо мит|и ми мит|эмас а мит) лэм (.+)$/.exec(request)?.[1];
    if (topic && nominal(topic)) return classes.has(topic) ? category(topic) : discuss(topic,history);
    const what = /^эмас ри (\S+)\?$/.exec(input)?.[1];
    if (what && classes.has(what)) return category(what);
    const classification = /^(\S+) (ли )?ри (\S+) эм\?$/.exec(input);
    if (classification && classes.get(classification[1]) === classification[3]) return category(classification[1]);

    const asked = normal(previous?.text);
    if (asked.endsWith('а ми мит лэм то эм?')) {
      if (main === 'ла') return say('support','и бис а. мо мит.', 'Я слушаю. Говори.', 'I’m listening. Go ahead.');
      if (main === 'ли') return say('support','и ри тоу.', 'Я здесь.', 'I’m here.');
    }
    const lastTopic = /(?:^|\. )а ми мит лэм (.+) эм\?$/.exec(asked)?.[1];
    if (lastTopic && nominal(lastTopic) && main === 'ла') return discuss(lastTopic,history);
    if (lastTopic && main === 'ли') return listening();

    const f = infer(input, report.expanded, previous?.text);
    if (f && (f.hole || f.polar)) return f.actor === 'и' ? recall(f, history) : persona(f);
    if (f?.actor === 'и') return respond(f,history);
    if (nominal(main)) return classes.has(main) ? category(main) : subject(main);
    if (input.endsWith('?')) return unknown();
    if (report.state !== 'ok') return repair();
    // With no safe factual reading, ask about a named subject instead of
    // silently converting a mention, quotation or denial into a fact.
    const topics = main.split(' ').filter(noun);
    if (topics.length === 1 && !/[«».,?!]/u.test(main)) return subject(topics[0]);
    return history.at(-1)?.text === 'и бис а.' ? say('follow', 'а ми мит лэм то эм?',
      'Хочешь об этом поговорить?', 'Would you like to talk about that?') : listening();
  }
  // A yes/no follow-up should not ask for a fact the other speaker just gave.
  // A changed tense or an open question can still add information.
  function restates(message,question) {
    const fact=parse(normal(message)),q=parse(normal(question));
    return !!(q?.polar && !fact?.polar && !fact?.hole && q.actor==='а' && fact?.actor==='и' &&
      fact.verb===q.verb && fact.arg===q.arg && fact.marker===q.marker &&
      (!q.time || q.time===fact.time) && (!q.day || q.day===fact.day));
  }
  window.LiaLocal = Object.freeze({reply,restates});
})();
