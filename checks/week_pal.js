// A two-person walking plan. Each question fixes the roles of the next answer.
(() => {
  'use strict';
  const place = 'мали, эмкуа ки лу?', join = 'и тал ки лан а эм?', back = 'а роки лу эм?';
  const leaveAt = 'эмлу ила ки лу?', backAt = 'эмлу а роки лу?', drink = 'а ми ил эм?';
  const water = 'и му лу ил куа а.', thanks = 'малу.', repeat = 'малэ, мо ролу мит то.';
  const words = new Map([
    [place, ['Привет! Куда пойдёшь?', 'Hi! Where will you go?']],
    [join, ['Можно мне пойти с тобой?', 'May I walk with you?']],
    [back, ['Ты вернёшься?', 'Will you come back?']],
    [leaveAt, ['Когда мы пойдём?', 'When will we go?']],
    [backAt, ['Когда ты вернёшься?', 'When will you be back?']],
    [drink, ['Хочешь воды?', 'Would you like some water?']],
    [water, ['Я дам тебе воды.', 'I’ll give you some water.']],
    [thanks, ['Спасибо.', 'Thanks.']],
    [repeat, ['Повтори, пожалуйста.', 'Please say that again.']]
  ]);
  const directions = [
    ['тив', 'К саду', 'To the garden', join],
    ['или', 'К реке', 'To the river', join],
    ['там', 'К дому', 'To the house', back]
  ];
  const schedules = [
    ['лулу', 'Скоро', 'Soon'],
    ['нуу', 'Ночью', 'At night']
  ];
  const days = [
    ['тумлэ', 'Сегодня', 'Today'],
    ['тумлу', 'Завтра', 'Tomorrow']
  ];
  // Full answers express the participant's view, including the reversal of
  // “I” and “you” when Lia asks for permission. Refusing never grants it.
  const polar = new Map([
    [join, ['а тал ки лан и', 'а ли тал ки лан и', leaveAt, back]],
    [back, ['и роки лу', 'и ли роки лу', backAt, drink]],
    [drink, ['и ми ил', 'и ли ми ил', water, thanks]]
  ]);
  function candidates(q) {
    if (q === place) return directions;
    if (q === leaveAt) return schedules;
    if (q === backAt) return [...schedules, ...days];
    if (q === back) return [['ла', 'Да', 'Yes'], ['ли', 'Нет', 'No']];
    return [['ла, малэ', 'Да, пожалуйста', 'Yes, please'], ['ли, малу', 'Нет, спасибо', 'No, thanks']];
  }

  // Match a whole reply. Keep internal punctuation and vowel length.
  function normalize(raw) {
    if (raw.length > 96) return '';
    return raw.toLowerCase().trim().replace(/[.!]$/, '').trim().replace(/\s+/gu, ' ').replace(/ *, */g, ', ');
  }
  function reply(q, raw) {
    const s = normalize(raw);
    const result = (full, next, label) => ({expanded: full + '.', next, label});
    if (q === place) {
      const prefix = s.startsWith('мали, ') ? 'мали, ' : '';
      const answer = s.slice(prefix.length);
      for (const [where,ru,en,next] of directions) {
        const full = 'и ки лу куа ' + where;
        // After the greeting the course supports a bare place or a full clause.
        if (answer === where || answer === full || (!prefix && answer === 'куа ' + where))
          return result(prefix + full, next, [ru, en]);
      }
    } else if (q === leaveAt || q === backAt) {
      const who = q === leaveAt ? 'ила ки' : 'и роки';
      if (q === backAt) {
        for (const [day,ru,en] of days) {
          const full = day + ' и роки лу';
          if (s === day || s === full) return result(full, drink, [ru, en]);
        }
      }
      for (const [time,ru,en] of schedules) {
        const full = who + ' лу ' + time;
        const forms = [time, full, time + ' ' + who + ' лу'];
        if (time === 'лулу') forms.push(who + ' лулу', 'лулу ' + who);
        if (forms.includes(s)) return result(full, drink, [ru, en]);
      }
    } else if (polar.has(q)) {
      const [yes, no, agree, refuse] = polar.get(q);
      if (q === join && ['ила мо ки', 'ла, ила мо ки'].includes(s))
        return result(s, agree, ['Пойдём вместе', 'Let’s go together']);
      if (q === drink && s === 'малу, ' + no) return result(s, refuse, ['Нет, спасибо', 'No, thanks']);
      for (const [brief, full, next] of [['ла', yes, agree], ['ли', no, refuse]]) {
        const ok = brief === 'ла';
        const label = ok ? ['Да', 'Yes'] : ['Нет', 'No'];
        if ([full, brief, brief + ', ' + full].includes(s)) return result(full, next, label);
        if (ok && [brief + ', малэ', full + ', малэ'].includes(s))
          return result(full + ', малэ', next, ['Да, пожалуйста', 'Yes, please']);
        if ([brief + ', малу', full + ', малу'].includes(s)) {
          return result(full + ', малу', next, [label[0] + ', спасибо', label[1] + ', thanks']);
        }
      }
    }
    return null;
  }

  function node(tag, text, cls) {
    const el = document.createElement(tag);
    if (text) el.textContent = text;
    if (cls) el.className = cls;
    return el;
  }

  function button(text, fn, cls) {
    const b = node('button', text, cls);
    b.type = 'button';
    b.onclick = fn;
    return b;
  }

  function mount(root, api) {
    const local = (ru, en) => api.en ? en : ru;
    const sample = s => node('code', api.form(s), 'form');
    const start = local('Позвать Лию', 'Talk to Lia');
    const you = local('Ты', 'You'), lia = local('Лия', 'Lia');
    const intro = node('p', local(
      'Лия ждёт тебя у ворот. Пойдёшь к реке, к саду или к дому? Она понимает ответы о прогулке. Пиши кириллицей или латиницей.',
      'Lia is waiting at the gate. Will you go to the river, the garden or the house? Lia understands replies about this walk. Type in Latin or Cyrillic.'));
    const history = node('details');
    const log = node('ol');
    history.append(node('summary', local('Наш разговор · полные ответы', 'Our conversation · full replies')), log);
    const prompt = node('div', '', 'row');
    prompt.setAttribute('aria-live', 'polite');
    prompt.tabIndex = -1;
    const form = node('form');
    const label = node('label', local('Твой ответ на Laiu', 'Your reply in Laiu'));
    const input = node('input');
    input.type = 'text';
    input.autocomplete = 'off';
    input.spellcheck = false;
    input.autocapitalize = 'none';
    input.style.cssText = 'display:block;width:100%;max-width:100%;box-sizing:border-box;font:inherit';
    label.append(input);
    const send = node('button', local('Ответить', 'Reply'), 'primary');
    send.type = 'submit';
    const feedback = node('p');
    feedback.setAttribute('role', 'status');
    const hint = node('details'), hintList = node('div', '', 'row');
    const askAgain = node('p', local('Попросить Лию повторить · ', 'Ask Lia to repeat · '), 'muted');
    askAgain.append(sample(repeat));
    hint.append(node('summary', local('Перевод и варианты ответа', 'Meaning and sample replies')), hintList, askAgain);
    const again = button(local('Начать заново', 'Start over'), begin);
    const row = node('div', '', 'row');
    row.append(send, again);
    form.append(label, feedback, row, hint);
    const ready = button(start, begin, 'primary');
    root.replaceChildren(intro, ready);
    root.setAttribute('translate', 'no');
    let question;

    function clear() {
      input.value = '';
      input.removeAttribute('aria-invalid');
      feedback.textContent = '';
      hint.open = false;
    }
    function begin() {
      log.replaceChildren();
      history.open = false;
      history.hidden = true;
      form.hidden = false;
      row.append(again);
      root.replaceChildren(prompt, form, history);
      ask(place);
    }
    function ask(line) {
      question = line;
      clear();
      const listen = button(local('Ещё раз', 'Play again'), () => api.say(line));
      prompt.replaceChildren(node('strong', lia), sample(line), listen);
      const meaning = local(...words.get(line));
      if (line === water || line === thanks) {
        form.hidden = true;
        prompt.append(node('span', meaning));
        root.append(again);
        history.open = true;
        prompt.focus();
        api.say(line);
        api.done();
        return;
      }
      hintList.replaceChildren(node('span', meaning));
      for (const [s,ru,en] of candidates(line)) {
        const fill = button(api.form(s) + ' · ' + local(ru,en), () => {
          clear();
          input.value = api.form(s) + '.';
          input.focus();
        });
        hintList.append(fill);
      }
      input.focus();
      api.say(line);
    }
    form.onsubmit = event => {
      event.preventDefault();
      if (form.hidden) return;
      const typed = input.value.length > 96 ? '' : window.laiuInput(input.value);
      if (normalize(typed) === normalize(repeat)) {
        clear();
        feedback.textContent = local('Повторяю вопрос.', 'Here’s my question again.');
        input.focus();
        api.say(question);
        return;
      }
      const outcome = reply(question, typed);
      if (!outcome) {
        const moon = (question === leaveAt || question === backAt) && /^ну[.!]?$/iu.test(typed.trim());
        feedback.replaceChildren(sample(repeat), ' ', local(...words.get(repeat)), ' ',
          moon ? local('«Ну» — луна. Чтобы сказать «ночью», напиши «нуу».',
                       '“Nu” means the moon. Write “nuu” for “at night”.')
               : local('Попробуй другой ответ или открой подсказку ниже.',
                       'Try another reply or open the hints below.'));
        input.setAttribute('aria-invalid', 'true');
        input.focus();
        input.select();
        api.say(repeat);
        return;
      }
      const item = node('li');
      item.append(node('strong', lia + ' '), sample(question), ' · ', local(...words.get(question)), node('br'),
                  node('strong', you + ' '), sample(outcome.expanded), ' · ', local(...outcome.label));
      log.append(item);
      history.hidden = false;
      ask(outcome.next);
    };
  }
  window.LaiuPal = Object.freeze({mount, reply, clips: Object.freeze([...words.keys()])});
})();
