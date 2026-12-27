(() => {
  const {read, speak, label} = window.exprReader;
  const $ = id => document.getElementById(id);
  const local = text => window.laiuLocal?.(text) ?? text;
  const transcription = text => document.documentElement.lang === 'en' ? window.laiuRoman(text) : text;
  const display = text => document.body.classList.contains('script') ? text : transcription(text);
  const topics = ['Возвращение', 'Момент', 'Рядом с тобой', 'Опасность', 'Желание',
    'Событие', 'Точка обзора', 'Источник', 'Сила чувства', 'Сходство'];
  const roles = {
    joint:'В один момент', 'на':'Обе мысли', 'эна':'Противопоставление',
    source:'Источник', ongoing:'Момент', profile:'Состояние', not:'Отрицание',
    danger:'Опасность', action:'Действие', like:'Сравнение', edit:'Действие',
    trace:'Воспоминание', event:'Событие', stance:'Отношение',
  };
  const board = $('board'), paper = $('paper');
  const svg = $('paths');
  const pressed = (id, value) => $(id).setAttribute('aria-pressed', String(value));
  let rows, root, order, selected, limit, drag, practice;
  let compact = true, variant = 0;
  const visible = n => n.level <= limit;
  const shown = () => order.filter(visible);
  topics.forEach((topic, i) => $('card').add(new Option((i+1) + ' · ' + topic, i)));
  $('card').add(new Option('Свой граф', '-1'));
  $('card').lastElementChild.disabled = true;

  function open(graph) {
    // Validate before replacing the current graph or losing a good layout.
    const tree = read(graph);
    rows = graph;
    selected = root = tree;
    limit = root.depth - 1;
    order = [];
    function collect(node) {
      if (node.parents) return;
      node.parents = [];
      order.push(node);
      for (const child of node.kids) {
        collect(child);
        child.parents.push(node);
      }
    }
    collect(root);
    // Shared vertices have the depth of the longest path from the root.
    // The topological order keeps every child below all of its parents.
    for (const n of [...order].sort((a,b) => b.id - a.id))
      n.level = n === root ? 0 : 1 + Math.max(...n.parents.map(p => p.level));
    $('json').value = JSON.stringify(rows);
    $('error').textContent = $('feedback').textContent = '';
    paper.scrollLeft = paper.scrollTop = 0;
    arrange();
  }

  function gallery(side) {
    variant = side;
    const i = Number($('card').value);
    if (i < 0) return;
    $('a').disabled = $('b').disabled = false;
    pressed('a', side === 0);
    pressed('b', side === 1);
    open(window.exprGallery.pairs[i][side]);
  }
  $('card').onchange = () => gallery(variant);
  $('a').onclick = () => gallery(0);
  $('b').onclick = () => gallery(1);
  async function changeScript() {
    const active = $('script').checked;
    const select = $('scriptFace');
    select.disabled = !active;
    const face = select.value;
    const status = $('fontStatus');
    status.hidden = true;
    let loaded = false;
    if (active) {
      // Measure vertices only with the requested face. A late load may belong
      // to an earlier selection or a script the reader has since turned off.
      try {
        loaded = (await document.fonts.load('24px ' + face, 'а')).length > 0;
      } catch {
        loaded = false;
      }
      if (!$('script').checked || select.value !== face) return;
      if (!loaded) {
        status.textContent = 'Шрифт не загрузился. Карта показана кириллицей. Выберите другое начертание.';
        status.hidden = false;
      }
    }
    document.body.style.setProperty('--script-font', face);
    document.body.classList.toggle('script', loaded);
    arrange();
  }
  $('script').onchange = $('scriptFace').onchange = changeScript;
  $('current').onclick = () => {
    $('json').value = JSON.stringify(rows);
    $('json').select();
  };
  $('load').onclick = () => {
    try {
      if ($('json').value.length > 65536) throw Error('Слишком длинная запись.');
      open(JSON.parse($('json').value));
      $('card').value = '-1';
      $('a').disabled = $('b').disabled = true;
      pressed('a', false);
      pressed('b', false);
      root.el.focus();
    } catch (e) {
      $('error').textContent = e instanceof SyntaxError ? 'Проверьте синтаксис JSON.' : e.message;
    }
  };

  function showPhrase(element, text) {
    const reading = element.parentElement;
    if (document.body.classList.contains('script')) {
      reading.setAttribute('role','img');
      reading.setAttribute('aria-label', transcription(text));
      element.setAttribute('aria-hidden','true');
    } else {
      reading.removeAttribute('role');
      reading.removeAttribute('aria-label');
      element.removeAttribute('aria-hidden');
    }
    element.textContent = display(text);
  }
  function showReading() {
    const text = speak(root, compact, visible);
    showPhrase($('phrase'), text);
    if ($('narration')) {
      const phrase = document.createElement('span');
      phrase.dataset.utterance = text;
      $('narration').replaceChildren(phrase);
    }
    $('cost').textContent = limit + 1 < root.depth ? 'Остались скрытые части.'
      : 'Гласных долей — ' + (text.match(/[аиоэу]/g) || []).length +
        ' · Букв — ' + text.replaceAll(' ', '').length;
    inspect(selected);
    measure();
  }
  function reading(short) {
    compact = short;
    pressed('short', compact);
    pressed('full', !compact);
    $('feedback').textContent = '';
    showReading();
  }
  $('short').onclick = () => reading(true);
  $('full').onclick = () => reading(false);

  function inspect(node) {
    selected?.el?.removeAttribute('aria-current');
    selected = node;
    node.el.setAttribute('aria-current','true');
    shown().forEach(n => n.el.classList.toggle('child', node.kids.includes(n)));
    $('role').textContent = '№ ' + node.id + ' · ' + roles[node.kind];
    showPhrase($('fragment'), speak(node, compact, visible));
    const edges = node.kids.map((n, i) => (i+1) + ' → ' + (visible(n) ? '№ ' + n.id : '…'));
    $('relations').textContent = edges.length ? 'Порядок связей · ' + edges.join(' · ') : 'Конец ветви';
  }

  function button(node, width) {
    const el = document.createElement('button');
    el.className = 'node' + (node === root ? ' root' : node.parents.length > 1 ? ' shared' : '');
    el.style.width = width + 'px';
    const title = document.createElement('small');
    title.textContent = local('№ ' + node.id + ' · ' + roles[node.kind]);
    const content = document.createElement('span');
    content.className = 'speech';
    content.translate = false;
    content.setAttribute('aria-hidden','true');
    const name = label(node);
    content.textContent = display(name);
    el.append(title, content);
    const edges = node.kids.map((n,i) => 'ветвь ' + (i+1) + (visible(n) ? ', вершина ' + n.id : ' скрыта'));
    el.setAttribute('aria-label', [title.textContent, transcription(name), ...edges.map(local)].join('. '));
    el.onfocus = el.onclick = () => inspect(node);
    el.onkeydown = event => {
      const delta = {ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[event.key];
      if (!delta) return;
      event.preventDefault();
      const step = event.shiftKey ? 40 : 10;
      move(node, node.x + step*delta[0], node.y + step*delta[1]);
      el.scrollIntoView({block:'nearest', inline:'nearest'});
    };
    el.onpointerdown = event => {
      if (drag || !event.isPrimary || event.button !== 0) return;
      el.setPointerCapture(event.pointerId);
      inspect(node);
      drag = {id:event.pointerId, x:event.clientX - node.x, y:event.clientY - node.y};
    };
    el.onpointermove = event => {
      if (drag?.id === event.pointerId) move(node, event.clientX - drag.x, event.clientY - drag.y);
    };
    el.onlostpointercapture = () => { drag = null; };
    return el;
  }

  function place(n, x, y) {
    n.x = x;
    n.y = y;
    n.el.style.left = x + 'px';
    n.el.style.top = y + 'px';
  }

  function move(n, x, y) {
    const clamp = (v, max) => Math.round(Math.max(8, Math.min(v, max - 8)));
    const a = clamp(x, board.clientWidth - n.w), b = clamp(y, board.clientHeight - n.h);
    const overlap = shown().some(other => n !== other && a < other.x+other.w+5 &&
      a+n.w+5 > other.x && b < other.y+other.h+5 && b+n.h+5 > other.y);
    if (!overlap) {
      place(n, a, b);
      drawPaths();
      measure();
    }
    $('status').textContent = overlap ? 'Место занято. Выберите другую позицию.'
      : '№ ' + n.id + ' · Позиция ' + n.x + ', ' + n.y;
  }

  function arrange() {
    drag = null;
    board.replaceChildren(svg);
    const levels = Array.from({length:limit+1}, () => []);
    for (const node of shown()) levels[node.level].push(node);
    const count = Math.max(...levels.map(a => a.length)), gap = 18;
    const width = Math.min(196, Math.max(126, Math.floor((paper.clientWidth - gap*(count-1)-24)/count)));
    const total = Math.max(paper.clientWidth, count*(width+gap)-gap+24);
    board.style.width = total + 'px';
    let y = 22;
    for (const level of levels) {
      const left = Math.round((total - level.length*(width+gap) + gap)/2);
      level.forEach((n, i) => {
        n.el = button(n, width);
        board.append(n.el);
        // Keep a lone intermediate vertex under its parent. Otherwise a
        // second edge to the shared grandchild would run through this box.
        const align = level.length === 1 && n.parents.length === 1;
        place(n, align ? n.parents[0].x : left + i*(width+gap), y);
        n.w = n.el.offsetWidth;
        n.h = n.el.offsetHeight;
      });
      y += Math.max(...level.map(n => n.h)) + 48;
    }
    board.style.height = y + 'px';
    $('step').textContent = 'Уровень ' + (limit+1) + ' из ' + root.depth;
    $('less').disabled = Boolean(practice) || limit === 0;
    $('more').disabled = $('all').disabled = limit+1 === root.depth;
    $('practice').disabled = limit+1 < root.depth;
    $('status').textContent = '';
    if (!visible(selected)) selected = root;
    drawPaths();
    showReading();
  }

  $('less').onclick = () => { limit--; arrange(); };
  $('more').onclick = () => { limit++; arrange(); };
  $('all').onclick = () => { limit = root.depth - 1; arrange(); };
  $('reset').onclick = arrange;

  function shape(tag, attrs, parent = svg) {
    const el = document.createElementNS(svg.namespaceURI, tag);
    for (const [k,v] of Object.entries(attrs)) el.setAttribute(k, v);
    parent.append(el);
    return el;
  }

  function drawPaths() {
    svg.replaceChildren();
    const marker = shape('marker', {id:'head', markerWidth:6, markerHeight:6, refX:5, refY:3, orient:'auto'});
    shape('path', {d:'M0 0 L6 3 L0 6 Z',fill:'#73556c'}, marker);
    for (const p of shown()) {
      p.kids.forEach((n,i) => {
        if (!visible(n)) return;
        // Ports follow the boxes. Edge order comes only from the graph.
        const x = p.x + p.w/2, y = p.y + p.h/2, dx = n.x + n.w/2 - x, dy = n.y + n.h/2 - y;
        const port = b => 1 / Math.max(Math.abs(dx)/(b.w/2+3), Math.abs(dy)/(b.h/2+3));
        const start = port(p), end = 1 - port(n);
        const duplicate = p.kids[0] === p.kids[1];
        const offset = duplicate ? (i ? 16 : -16) : 0;
        const point = t => [x + t*dx + (Math.abs(dx) <= Math.abs(dy) ? offset : 0),
          y + t*dy + (Math.abs(dx) > Math.abs(dy) ? offset : 0)];
        shape('path', {d:'M' + point(start) + 'L' + point(end), stroke:'#73556c',
          'stroke-width':1.7, 'marker-end':'url(#head)'});
        if (p.kids.length > 1) {
          const [cx,cy] = point((start+end)/2);
          shape('circle', {cx, cy, r:10, fill:'#fff', stroke:'#95748d'});
          shape('text', {x:cx, y:cy+4, 'font-size':12, 'text-anchor':'middle', fill:'#48213f'}).textContent = i+1;
        }
      });
    }
  }

  function measure() {
    if (practice || limit + 1 < root.depth) {
      $('area').textContent = 'Откройте весь граф и текст для сравнения.';
      return;
    }
    const items = shown();
    const w = Math.max(...items.map(n => n.x+n.w)) - Math.min(...items.map(n => n.x));
    const h = Math.max(...items.map(n => n.y+n.h)) - Math.min(...items.map(n => n.y));
    const box = $('phrase').getBoundingClientRect();
    const rect = (a,b) => a + ' × ' + b + ' = ' + (a*b).toLocaleString('ru') + ' пикс.²';
    $('area').textContent = 'Граф ' + rect(w,h) + '. Текст ' + rect(Math.ceil(box.width),Math.ceil(box.height)) + '.';
  }

  function quiz(start) {
    practice = start ? performance.now() : null;
    $('answer').hidden = $('focusTitle').parentElement.hidden = $('import').hidden = start;
    $('quiz').hidden = !start;
    for (const id of ['card','a','b','load','short','full','less']) $(id).disabled = start;
    if (!start) {
      $('less').disabled = limit === 0;
      $('a').disabled = $('b').disabled = $('card').value === '-1';
    }
    $('attempt').value = $('feedback').textContent = '';
    measure();
    if (start) $('attempt').focus();
    else $('practice').focus();
  }
  $('practice').onclick = () => quiz(true);
  $('cancel').onclick = () => quiz(false);
  $('quiz').onsubmit = event => {
    event.preventDefault();
    const answer = $('attempt').value.trim().toLowerCase();
    const typed = (window.laiuInput?.(answer) ?? answer).split(/\s+/);
    const expected = speak(root, compact).split(' ');
    const mismatch = expected.findIndex((w, i) => typed[i] !== w);
    const same = mismatch < 0 && typed.length === expected.length;
    const duration = ((performance.now() - practice) / 1000).toFixed(1);
    quiz(false);
    $('feedback').textContent = (same ? 'Фраза совпала.' :
      'Первое отличие на слове № ' + ((mismatch < 0 ? expected.length : mismatch) + 1) + '.') +
      ' Время с вводом — ' + duration + ' с.';
  };

  const query = new URLSearchParams(location.search);
  const card = Number(query.get('card'));
  if (Number.isInteger(card) && card >= 1 && card <= topics.length) $('card').value = card-1;
  const blind = query.get('quiz') === '1';
  if (blind) $('answer').hidden = $('focusTitle').parentElement.hidden = true;
  gallery(query.get('side') === 'b' ? 1 : 0);
  reading(query.get('full') !== '1');
  if (blind) {
    quiz(true);
    $('graphTitle').scrollIntoView({block:'start'});
  }
  window.addEventListener('resize', arrange);
  window.addEventListener('laiu-language', arrange);
  if ($('script').checked) changeScript();
})();
