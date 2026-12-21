(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const api = window.inputCheck;
  const stock = window.LAIU?.words;
  const trials = window.inputTrials;
  const phrase = $('phrase');
  let check, backup, fileRequest = 0;
  const node = (tag, text, cls = '') => {
    const n = document.createElement(tag);
    n.textContent = text;
    n.className = cls;
    return n;
  };
  function reveal(start, end) {
    phrase.focus();
    phrase.setSelectionRange(start, end);
  }
  function item(t) {
    const li = node('li', '', t.error ? 'problem' : '');
    const head = node('div', '', 'row');
    const select = node('button', t.raw);
    select.onclick = () => reveal(t.start, t.end);
    head.append(select);
    if (t.source === 'Атлас') {
      const link = node('a', 'Атлас ↗');
      link.href = '../Атлас/index.html#' + encodeURIComponent(t.word);
      link.target = '_blank';
      link.rel = 'noopener';
      link.setAttribute('aria-label', 'Атлас · ' + t.word);
      head.append(link);
    } else if (t.source) head.append(node('span', 'Проба · ' + t.source, 'trial'));
    li.append(head);
    if (t.gloss) li.append(node('p', t.gloss));
    if (t.parts) li.append(node('small', t.parts.join(' + ')));
    if (t.error) li.append(node('p', t.error, 'error'));
    for (const note of t.notes) li.append(node('p', note, 'note'));
    return li;
  }
  function render() {
    const text = phrase.value;
    $('items').replaceChildren();
    $('writing').replaceChildren();
    $('status').textContent = '';
    $('totals').textContent = '';
    $('fatal').textContent = '';
    let tokens;
    try {
      tokens = check(text, $('speech').checked);
    } catch (e) {
      $('fatal').textContent = e.message;
      return;
    }
    const preview = document.createDocumentFragment();
    const rows = document.createDocumentFragment();
    let end = 0, beats = 0, known = 0, samples = 0, errors = 0;
    for (const t of tokens) {
      if (t.source || t.error || t.notes.length) rows.append(item(t));
      if (t.error) errors++;
      if (!t.source) continue;
      if (t.source === 'Атлас') known++;
      else samples++;
      beats += (t.word.match(/[аиоуэ]/gu) || []).length;
      const span = node('span', t.raw, 'glyph');
      span.style.fontFamily = $('font').value;
      preview.append(text.slice(end, t.start), span);
      end = t.end;
    }
    preview.append(text.slice(end));
    $('writing').append(preview);
    $('items').append(rows);
    $('totals').textContent = !text.trim() ? 'Начните писать или выберите пример.'
      : 'Слов из Атласа ' + known + ' · Проб ' + samples + ' · Отказов ' + errors + ' · Долей ' + beats;
  }
  function replace(value) {
    if (phrase.value && backup === undefined) backup = phrase.value;
    $('restore').hidden = backup === undefined;
    phrase.value = value;
    render();
    reveal(value.length, value.length);
  }
  function configure(pud) {
    check = api.prepare(stock, trials, pud);
    $('count').textContent = Object.keys(stock).length + ' форм Атласа';
    $('detach').hidden = !pud;
    render();
  }
  async function font() {
    const name = $('font').value;
    $('fontState').textContent = '';
    try {
      if (!(await document.fonts.load('36px ' + name, 'киив')).length) throw Error();
    } catch {
      if ($('font').value === name)
        $('fontState').textContent = 'Шрифт не открылся. Сверяйте исходную кириллицу.';
    }
  }

  $('copy').onclick = async () => {
    const text = phrase.value;
    if (!text) return;
    try {
      await navigator.clipboard.writeText(text);
      if (phrase.value === text) $('status').textContent = 'Скопирован исходный текст.';
    } catch {
      if (phrase.value !== text) return;
      reveal(0, text.length);
      $('status').textContent = 'Текст выделен. Выберите «Копировать» или нажмите Ctrl+C.';
    }
  };
  $('clear').onclick = () => replace('');
  $('sample').onchange = e => {
    if (e.target.value) replace(e.target.value);
    e.target.selectedIndex = 0;
  };
  $('restore').onclick = () => {
    const text = backup;
    backup = undefined;
    phrase.value = text;
    $('restore').hidden = true;
    render();
    reveal(text.length, text.length);
  };
  if (!api || !stock) {
    $('fatal').textContent = 'Проверка недоступна. Откройте страницу из полной папки проекта вместе с Атласом.';
    return;
  }
  for (const key of api.alphabet + ' ‹›?') {
    const button = node('button', key === ' ' ? 'Пробел' : key);
    button.onclick = () => {
      phrase.setRangeText(key, phrase.selectionStart, phrase.selectionEnd, 'end');
      phrase.focus();
      phrase.dispatchEvent(new Event('input'));
    };
    $('keys').append(button);
  }
  $('terms').onchange = async e => {
    const file = e.target.files[0];
    if (!file) return;
    const id = ++fileRequest;
    e.target.value = '';
    $('loadState').textContent = 'Читаем файл…';
    try {
      if (file.size > api.maxFile) throw Error('Размер файла превышает 1 МиБ.');
      const text = new TextDecoder('utf-8', {fatal:true}).decode(await file.arrayBuffer());
      if (id !== fileRequest) return;
      const {words, archived} = api.readTerms(text);
      configure(words);
      $('loadState').textContent = 'Проб PUD подключено — ' + words.size +
        '. Значения Атласа сохранены.' + (archived ? ' Снятое «вэну» пропущено.' : '');
    } catch (error) {
      if (id === fileRequest) $('loadState').textContent =
        'Файл не подключён. Предыдущий набор сохранён. ' + error.message;
    }
  };
  $('detach').onclick = () => {
    fileRequest++;
    configure();
    $('loadState').textContent = 'PUD отключён.';
  };
  $('speech').onchange = render;
  $('font').onchange = () => { render(); font(); };
  phrase.oninput = () => {
    backup = undefined;
    $('restore').hidden = true;
    render();
  };
  if (!trials) $('loadState').textContent = 'Проверка проб недоступна. Подключён только Атлас.';
  configure();
  font();
})();
