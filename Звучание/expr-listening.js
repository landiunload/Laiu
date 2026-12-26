// EXPR experiment. Nothing from a listening attempt is sent to a server.
(() => {
  const $ = id => document.getElementById(id);
  const now = () => Math.round(performance.now());
  const params = new URLSearchParams(location.search);
  const requested = params.get('block');
  const extra = {edges:window.laiuExpressionEdges, cuts:window.laiuExpressionCuts, length:window.laiuExpressionLength,
    speech:window.laiuExpressionSpeech, roles:window.laiuExpressionRoles,
    continuation:window.laiuExpressionContinuation, first:window.laiuExpressionFirst};
  const blocks = ['all', 'core', 'frames', ...Object.keys(extra)];
  const block = blocks.includes(requested) ? requested : 'all';
  const pace = ['natural', 'fast'].find(value => value === params.get('pace'));
  const paceName = value => value === 'fast' ? 'быстро' : value === 'natural' ? 'обычно' : 'без метки темпа';
  const core = [1, 9, 11];
  const cards = Object.hasOwn(extra, block) ? extra[block] : window.laiuExpression.filter(card =>
    block === 'all' || core.includes(card.id) === (block === 'core'));
  const phrases = cards.flatMap(card => card.variants.map(item => item.text));
  const audio = $('audio');
  let voice, session, trials, index, active, playToken, askStart, phaseStart, started;
  window.addEventListener('laiu-language', event => {
    if (active && session.interfaceLanguage !== event.detail) session.interfaceLanguage = 'mixed';
  });
  const local = text => window.laiuLocal?.(text) ?? text;

  function shuffle(items) {
    const list = [...items];
    for (let i = list.length - 1; i; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [list[i], list[j]] = [list[j], list[i]];
    }
    return list;
  }

  function show(id, focus) {
    for (const section of document.querySelectorAll('main > section')) {
      section.hidden = section.id !== id;
    }
    $('message').hidden = true;
    $('exit').hidden = !active;
    if (id === 'intro') {
      $('counter').textContent = 'Тем — ' + cards.length + ' · Записей — ' + phrases.length;
      $('progress').hidden = true;
    }
    if (focus) $(focus).focus();
    else $(id).querySelector('h2[tabindex]')?.focus();
  }

  function showMessage(text) {
    $('message').textContent = text;
    $('message').hidden = false;
  }

  function downloadJson(value, name) {
    const link = document.createElement('a');
    link.href = URL.createObjectURL(new Blob([JSON.stringify(value, null, 2)], {type:'application/json'}));
    link.download = name;
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  }

  const waiting = $('ready').textContent;
  function resetListeningAudio() {
    voice = undefined;
    $('ready').textContent = waiting;
    return false;
  }

  function setListeningAudio(data) {
    voice = data;
    $('ready').textContent = 'Набор загружен · ' + data.audioSet.slice(0, 8) + ' · ' + paceName(data.pace);
    $('start').disabled = false;
  }

  function radios(id, choices) {
    const labels = choices.map(([key, text]) => {
      const label = document.createElement('label');
      const input = document.createElement('input');
      input.name = id;
      input.type = 'radio';
      input.value = key;
      input.required = true;
      const span = document.createElement('span');
      span.textContent = text;
      if (!$(id).classList.contains('scale')) label.className = 'choice';
      label.append(input, span);
      return label;
    });
    $(id).replaceChildren(...labels);
  }

  const scale = Array.from({length:7}, (_, i) => [i+1, i+1]);
  radios('pleasant', scale);
  radios('strain', scale);
  $(block).setAttribute('aria-current', 'page');
  $(pace || 'unlabelled').setAttribute('aria-current', 'page');
  for (const id of blocks) {
    $(id).href = '?block=' + id + (pace ? '&pace=' + pace : '');
  }
  for (const id of ['natural', 'fast', 'unlabelled']) {
    $(id).href = '?block=' + block + (id === 'unlabelled' ? '' : '&pace=' + id);
  }
  if (pace) $('paceGuide').textContent = pace === 'fast'
    ? 'Говорите быстро, как в живом разговоре, без ударения.'
    : 'Говорите в привычном темпе, без ударения.';
  show('intro');
  if (window.enableLaiuRecording && window.crypto?.subtle) {
    window.enableLaiuRecording(phrases, {
      show, showMessage, downloadJson, setListeningAudio, resetListeningAudio,
      bundleName:'laiu-voice-expr-' + block + (pace ? '-' + pace : ''), pace, distinctClips:true,
      maxTakeSeconds:25,
    });
  } else showMessage('Нужен современный браузер с доступом к локальным файлам. Попробуйте открыть страницу на localhost.');

  // Assign one recording per topic. Rotate forms across listeners. Asking
  // about alternatives before all free reports would prime later responses.
  $('start').onclick = () => {
    if (!voice || active || !$('series').reportValidity()) return;
    const series = $('series').valueAsNumber;
    trials = shuffle(cards).map(card => {
      const variant = card.variants[(series - 1 + card.id - 1) % card.variants.length];
      return {card, variant};
    });
    session = {
      interfaceLanguage:document.documentElement.lang,
      study:'expr', version:1, attempt:crypto.randomUUID(), audioSet:voice.audioSet,
      ...(voice.pace ? {pace:voice.pace} : {}),
      block, series, condition:$('condition').value, trainingMs:0, answers:[], interruptions:[],
    };
    active = true;
    started = now();
    index = 0;
    $('progress').max = cards.length * 2;
    if (session.condition === 'lesson') {
      $('explanation').value = '';
      show('lesson');
    } else listen();
  };

  $('trained').onclick = () => {
    session.trainingMs = now() - started;
    session.explanation = $('explanation').value.trim();
    listen();
  };

  function progress(round) {
    $('progress').hidden = false;
    $('progress').value = round * cards.length + index;
    $('counter').textContent = (round ? 'Уточнение' : 'Первое впечатление') +
      ' · ' + (index + 1) + ' из ' + cards.length;
  }

  function listen() {
    progress(0);
    $('play').disabled = false;
    $('playing').textContent = '';
    $('rateForm').reset();
    $('recallForm').reset();
    $('effortForm').reset();
    show('listen', 'play');
  }

  function cancelPlayback() {
    clearTimeout(playToken?.timer);
    playToken = null;
    audio.onended = audio.onerror = null;
    audio.pause();
    audio.removeAttribute('src');
    audio.load();
  }

  function play(done) {
    const token = {start:now()};
    playToken = token;
    $('message').hidden = true;
    const fail = () => {
      if (token !== playToken) return;
      cancelPlayback();
      showMessage('Запись не воспроизвелась. Проверьте звук и попробуйте ещё раз.');
      done(null);
    };
    token.timer = setTimeout(fail, 35000);
    audio.onended = () => {
      if (token !== playToken) return;
      const clip = {audioMs:Math.round(audio.duration * 1000), elapsedMs:now() - token.start};
      cancelPlayback();
      done(clip);
    };
    audio.onerror = fail;
    audio.src = voice.audio[trials[index].variant.text];
    audio.play().catch(fail);
  }

  $('play').onclick = () => {
    $('play').disabled = true;
    $('playing').textContent = 'Идёт воспроизведение…';
    play(clip => {
      if (!clip) {
        $('play').disabled = false;
        $('playing').textContent = '';
        return;
      }
      const {card, variant} = trials[index];
      session.answers.push({card:card.id, form:variant.form, first:clip, replays:[], questionsMs:[]});
      phaseStart = now();
      show('rate');
      $('pleasant').querySelector('input').focus();
    });
  };

  const answer = () => session.answers[index];

  $('rateForm').onsubmit = event => {
    event.preventDefault();
    answer().pleasantness = Number(new FormData(event.target).get('pleasant'));
    answer().ratingMs = now() - phaseStart;
    phaseStart = now();
    show('recall', 'retelling');
  };

  function recall(text) {
    answer().retelling = text;
    answer().retellingMs = now() - phaseStart;
    phaseStart = now();
    show('effort');
    $('strain').querySelector('input').focus();
  }

  $('recallForm').onsubmit = event => {
    event.preventDefault();
    const text = $('retelling').value.trim();
    if (text) recall(text);
    else showMessage('Введите пересказ или нажмите «Не удалось пересказать».');
  };
  $('skip').onclick = () => recall(null);

  $('effortForm').onsubmit = event => {
    event.preventDefault();
    answer().effort = Number(new FormData(event.target).get('strain'));
    answer().articulation = $('difficulty').value.trim();
    answer().effortMs = now() - phaseStart;
    if (++index < trials.length) listen();
    else {
      index = 0;
      repair();
    }
  };

  function repair() {
    progress(1);
    phaseStart = now();
    askStart = null;
    $('ask').textContent = 'Спросить ведущего';
    $('original').translate = answer().retelling == null;
    $('original').textContent = answer().retelling ?? 'Не удалось пересказать';
    $('revision').value = $('repairStatus').textContent = '';
    $('repeat').disabled = $('ask').disabled = $('toChoice').disabled = false;
    show('repair');
  }

  $('repeat').onclick = () => {
    $('repeat').disabled = $('ask').disabled = $('toChoice').disabled = true;
    $('repairStatus').textContent = 'Идёт воспроизведение…';
    play(clip => {
      if (clip) answer().replays.push(clip);
      $('repairStatus').textContent = 'Повторов — ' + answer().replays.length;
      $('repeat').disabled = $('ask').disabled = $('toChoice').disabled = false;
    });
  };

  $('ask').onclick = () => {
    if (askStart === null) {
      askStart = now();
      $('ask').textContent = 'Разговор окончен';
      $('repairStatus').textContent = 'Идёт отсчёт времени разговора.';
    } else {
      answer().questionsMs.push(now() - askStart);
      askStart = null;
      $('ask').textContent = 'Спросить ещё раз';
      $('repairStatus').textContent = 'Уточнений у ведущего — ' + answer().questionsMs.length;
    }
    $('repeat').disabled = $('toChoice').disabled = askStart !== null;
  };

  $('toChoice').onclick = () => {
    const {card, variant} = trials[index];
    answer().revision = $('revision').value.trim();
    answer().repairMs = now() - phaseStart;
    phaseStart = now();
    const options = shuffle(card.answers.map((text, i) => [i, text]));
    answer().optionOrder = options.map(([i]) => i);
    $('prompt').textContent = card.question;
    radios('options', [...options, ['unsaid', 'Об этом не сказано'], ['unsure', 'Не понял']]);
    $('overlap').hidden = variant.together === undefined;
    radios('moment', $('overlap').hidden ? [] : [
      ['yes', 'Да, прямо указано'], ['unsaid', 'Совпадение по времени не уточнили'], ['unsure', 'Не понял'],
    ]);
    show('choice');
    $('options').querySelector('input').focus();
  };

  $('choiceForm').onsubmit = event => {
    event.preventDefault();
    const form = new FormData(event.target);
    const {variant} = trials[index];
    const row = answer();
    row.choiceMs = now() - phaseStart;
    row.choice = form.get('options');
    row.choiceMatches = row.choice === String(variant.key);
    if (variant.together !== undefined) {
      row.moment = form.get('moment');
      row.momentMatches = row.moment === (variant.together ? 'yes' : 'unsaid');
    }
    if (++index < trials.length) repair();
    else finish(true);
  };

  function finish(completed) {
    cancelPlayback();
    active = false;
    session.completed = completed;
    session.elapsedMs = now() - started;
    const answered = session.answers.filter(row => row.choice !== undefined);
    const matched = answered.filter(row => row.choiceMatches && row.momentMatches !== false);
    $('progress').value = session.answers.length + answered.length;
    $('counter').textContent = completed ? 'Проба завершена' : 'Проба остановлена';
    $('summary').textContent = 'Прослушано фраз — ' + session.answers.length +
      '. С ключом после уточнения совпало ответов — ' + matched.length + ' из ' + answered.length + '.';
    show('complete');
  }

  $('stop').onclick = () => {
    if (confirm(local('Остановить пробу? В протоколе останутся только подтверждённые ответы.'))) finish(false);
  };
  $('save').onclick = () => downloadJson(session, (session.interfaceLanguage === 'ru' ? '' : 'EN-') + 'laiu-expr-' + session.attempt + '.json');
  $('restart').onclick = () => {
    if (!confirm(local('Начать заново? Сначала скачайте ответы, иначе они будут потеряны.'))) return;
    session = null;
    $('series').value = $('series').valueAsNumber % 30 + 1;
    show('intro', 'start');
  };
  document.addEventListener('visibilitychange', () => {
    if (active) session.interruptions.push({ms:now() - started, hidden:document.hidden});
  });
})();
