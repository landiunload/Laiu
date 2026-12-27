// The learner sees every text once. Four typefaces, two lengths, two button orders.
(() => {
  'use strict';
  const pairs = [
    ["и ки ки.","ии ки ки."],
    ["и тим а.","и тим аа."],
    ["и ми но.","ии ми но."],
    ["то ри и!","то ри ии!"],
    ["ил ри нар эм?","ил ри наар эм?"],
    ["у ки лулу эм?","уу ки лулу эм?"],
    ["ну ри сим эм?","ну ри сиим эм?"],
    ["лоло о ки эм?","лоло оо ки эм?"],
    ["то ри ви там эм?","то ри вии там эм?"],
    ["эмбо там сула ри?","эмбо там сулаа ри?"],
    ["и ми тэ а ри тоу.","и ми тэ аа ри тоу."],
    ["и ли пи ас иам ти.","ии ли пи ас иам ти."],
    ["ли, а кэ ло ил эн и.","ли, а кэ ло ил эн ии."],
    ["и мэу тэ а роки лу.","и мэу тэ аа роки лу."],
    ["и би ло мон ин тив.","ии би ло мон ин тив."],
    ["ли, там сули ри воу.","ли, там сулии ри воу."]
  ];
  const narrow = document.documentElement.hasAttribute('data-narrow');
  const fonts = ['Bloom','Flow','Mono'];
  if (!narrow) fonts.push('Hand');
  const size = fonts.length * 4;
  const order = [0,15,2,4,5,3,14,8,9,6,7,1,12,10,11,13];
  const codes = [2,15,6,5,3,11,7,12,0,13,10,4,14,1,8,9];
  function schedule(plan, position) {
    // Drop the four control conditions in the three-face course.
    if (narrow) {
      let index = 0;
      for (let i = 1; i <= 16; ++i) {
        const row = condition(plan, i);
        if (row.font && ++index === position) return row;
      }
      throw Error('Reading position outside the plan');
    }
    return condition(plan, position);
  }
  function condition(plan, position) {
    // All 16 combinations occur once per plan, once per pair and once per position.
    const p = plan - 1, q = order[position - 1];
    const shift = ((p << 1) & 15) ^ ((p & 8) ? 3 : 0);
    const code = codes[q ^ shift];
    return {pair:(q ^ p) + 1, font:fonts[code & 3], target:(code >> 2) & 1, left:(code >> 3) & 1};
  }

  const $ = id => document.getElementById(id);
  const buttons = [$('L'), $('R'), $('unknown')];
  const language = () => document.documentElement.lang === 'en' ? 'en' : 'ru';
  let responses = [], current, plan, startTime, interrupted, busy = true;
  let url, interfaceLanguage;
  function show(id) {
    for (const section of ['intro','test','result']) $(section).hidden = section !== id;
    $('practice').hidden = id === 'test';
  }
  function releaseFile() {
    if (url) URL.revokeObjectURL(url);
    url = undefined;
    $('save').removeAttribute('href');
  }
  function finish() {
    show('result');
    const valid = responses.filter(r => !r.interrupted);
    const correct = r => r.choice === (r.target === r.left ? 'L' : 'R');
    const total = valid.filter(correct).length;
    $('score').textContent = valid.length ? 'Верно ' + total + ' из ' + valid.length : 'Все задания прерваны';
    $('score').focus({preventScroll:true});
    $('context').textContent = 'Набор ' + plan + ' · выполнено без прерываний ' + valid.length + ' из ' + size + '.';
    $('language').textContent = {
      ru:'Варианты ответа · кириллица (RU).',
      en:'Варианты ответа · латиница (EN).',
      mixed:'Язык менялся. Результат учитывается отдельно.'
    }[interfaceLanguage];
    const body = document.querySelector('tbody');
    body.replaceChildren();
    for (const font of fonts) {
      const trials = valid.filter(r => r.font === font);
      const hit = trials.filter(correct).length;
      const unsure = trials.filter(r => r.choice === '?').length;
      const row = body.insertRow();
      for (const cell of [font, hit, trials.length - hit - unsure, unsure, 4 - trials.length])
        row.insertCell().textContent = cell;
    }
    const header = ['version','plan','position','pair','font','target','left','choice','ms','interrupted','interfaceLanguage'];
    const lines = responses.map((r, i) => [narrow ? 'laiu-read-narrow-1' : 'laiu-read-2', plan, i+1, r.pair, r.font,
      r.target, r.left, r.choice, r.ms, Number(r.interrupted), interfaceLanguage]);
    const text = [header, ...lines].map(row => row.join('\t')).join('\n') + '\n';
    releaseFile();
    url = URL.createObjectURL(new Blob([text], {type:'text/tab-separated-values;charset=utf-8'}));
    $('save').href = url;
    $('save').download = 'Laiu-reading-' + plan + '-' + interfaceLanguage + '.tsv';
  }
  function showOptions() {
    const forms = pairs[current.pair - 1];
    const spelling = index => language() === 'en' ? window.laiuRoman(forms[index]) : forms[index];
    $('L').textContent = spelling(current.left);
    $('R').textContent = spelling(1-current.left);
  }
  function next() {
    busy = true;
    buttons.forEach(b => b.disabled = true);
    if (responses.length === size) { finish(); return; }
    const position = responses.length + 1;
    current = schedule(plan, position);
    const forms = pairs[current.pair - 1];
    $('step').textContent = 'Фраза ' + position + ' из ' + size;
    document.querySelector('progress').value = position - 1;
    $('notice').textContent = '';
    $('prompt').style.fontFamily = current.font;
    $('prompt').textContent = forms[current.target];
    showOptions();
    $('stimulus').focus({preventScroll:true});
    interrupted = document.hidden;
    requestAnimationFrame(() => {
      startTime = performance.now();
      busy = false;
      buttons.forEach(b => b.disabled = false);
    });
  }
  function pause() {
    if ($('test').hidden) return;
    interrupted = true;
    $('notice').textContent = 'Пауза · вне зачёта';
  }
  document.addEventListener('visibilitychange', () => { if (document.hidden) pause(); });
  window.addEventListener('blur', pause);
  window.addEventListener('resize', pause);
  window.addEventListener('laiu-language', () => {
    if ($('test').hidden) return;
    interfaceLanguage = 'mixed';
    pause();
    showOptions();
  });
  buttons.forEach((button, n) => button.addEventListener('click', event => {
    if (busy || event.detail > 1 || $('test').hidden) return;
    const elapsed = Math.round(performance.now() - startTime);
    if (elapsed > 86400000) interrupted = true;
    responses.push({...current, choice:['L','R','?'][n], ms:Math.min(86400000,elapsed), interrupted});
    next();
  }));
  $('start').onclick = () => {
    plan = Number($('plan').value);
    interfaceLanguage = language();
    responses = [];
    show('test');
    next();
  };
  $('again').onclick = () => {
    releaseFile();
    $('plan').value = String(plan % 16 + 1);
    show('intro');
    $('plan').focus();
  };
  for (let n = 1; n <= 16; ++n) $('plan').add(new Option(String(n), String(n)));
  $('plan').selectedIndex = Math.floor(Math.random() * 16);
  Promise.all(fonts.map(name => document.fonts.load('36px ' + name, 'ии ки.'))).then(loaded => {
    if (loaded.some(group => group.length !== 1 || group[0].status !== 'loaded')) throw Error();
    $('status').textContent = 'Если ведущий дал номер, выбери его. Иначе оставь случайный.';
    $('start').disabled = false;
  }).catch(() => {
    $('status').textContent = narrow ? 'Проверь, что все три шрифта лежат рядом со страницей.' : 'Не удалось открыть все четыре шрифта. Распакуй комплект целиком и обнови страницу.';
  });
})();
