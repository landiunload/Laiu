// EXPR experiment. Python provides ordered graph rows, never the two readings.
(() => {
  const {limit, actions, attitudes, people, joint, strength, clocks} = window.exprGallery;
  const pair = n => ['joint', 'на', 'эна'].includes(n.kind);
  const statement = n => !['trace', 'event'].includes(n.kind);
  const words = (...parts) => parts.filter(Boolean).join(' ');

  function valid({kind, fields:f, kids:k}) {
    const shape = (a,b) => f.length === a && k.length === b;
    const [who, neg, verb, time, still, degree, view] = f;
    const header = people.includes(who) && (!neg || neg === 'ли') && (!time || clocks.includes(time));
    switch (kind) {
      case 'joint': return shape(0,2) && k.every(n => n.kind === 'stance' && n.fields[3] === 'лэ');
      case 'на':
      case 'эна': return shape(0,2) && k.every(statement);
      case 'action': return shape(4,0) && header && actions.includes(verb);
      case 'like': return shape(1,2) && ['тэпу','сиу'].includes(f[0]) && k.every(n => n.kind === 'action');
      case 'source': return shape(1,1) && people.includes(who) && statement(k[0]);
      case 'ongoing': return shape(1,0) && clocks.includes(f[0]);
      case 'profile': return shape(3,0) && people.includes(who) && clocks.includes(f[1]) && people.includes(f[2]);
      case 'danger':
      case 'event': return shape(0,0);
      case 'not': return shape(0,1) && k[0].kind === 'danger';
      case 'trace': return shape(0,1) && k[0].kind === 'event';
      case 'edit': return shape(4,1) && header && ['рувэ','лэром'].includes(verb) && !statement(k[0]);
      case 'stance': return shape(7,1) && header && attitudes.includes(verb) && statement(k[0])
        && (!still || still === verb) && (!degree || strength.includes(degree))
        && (!view || (verb === 'мэти' && clocks.includes(view)));
      default: return false;
    }
  }

  function read(rows) {
    if (!Array.isArray(rows) || !rows.length || rows.length > limit) throw Error('Нужен массив из 1–256 вершин.');
    const nodes = [], keys = new Set();
    for (const row of rows) {
      const id = nodes.length;
      const fail = () => { throw Error('Проверьте поля и номера связей вершины № ' + id + '.'); };
      if (!Array.isArray(row) || row.length !== 3) fail();
      const [kind, fields, links] = row;
      if (typeof kind !== 'string' || !Array.isArray(fields) || fields.length > 7 ||
          !fields.every(w => typeof w === 'string' && w.length <= 16) ||
          !Array.isArray(links) || links.length > 2 ||
          !links.every(i => Number.isInteger(i) && i >= 0 && i < id)) fail();
      const kids = links.map(i => nodes[i]);
      const size = 1 + kids.reduce((s,n) => s + n.size, 0);
      const depth = 1 + Math.max(0, ...kids.map(n => n.depth));
      const node = {id, kind, fields, kids, size, depth};
      const key = JSON.stringify(row);
      if (size > limit || depth > 40 || !valid(node) || keys.has(key)) fail();
      keys.add(key);
      nodes.push(node);
    }
    const root = nodes.at(-1);
    // Canonical first encounter in postorder, as in expression.graph.
    const visited = new Set();
    function visit(node) {
      if (visited.has(node)) return;
      node.kids.forEach(visit);
      if (node.id !== visited.size) throw Error('Лишняя вершина или нарушен порядок обхода ветвей.');
      visited.add(node);
    }
    visit(root);
    if (!statement(root)) throw Error('Нужна законченная мысль.');
    const full = speak(root, false);
    const tokens = full.split(' ');
    let nesting = 0;
    for (const word of tokens) {
      nesting += (word === 'тэ') - (word === 'эт');
      if (nesting > 16) throw Error('Вложено больше 16 рамок.');
    }
    if (tokens.length > limit || full.length > 2048) throw Error('Развёртка слишком длинная.');
    return root;
  }

  function common(kind, a, b) {
    if (a.kind !== 'stance' || b.kind !== 'stance' || a.kids[0] !== b.kids[0]) return '';
    const [p, neg, x, t, still, m, view] = a.fields;
    const [q, neg2, y, u, still2, n, view2] = b.fields;
    if (p !== q || neg || neg2 || still || still2 || view || view2) return '';
    if (kind === 'joint' && x !== y && joint.includes(x) && joint.includes(y) && !m && !n)
      return words(p, 'лэ', x, 'на', y);
    if (kind === 'на' && x === y && ['мэу','нэм'].includes(x) && t && u && t !== u && m && n && m !== n)
      return words(p, x, t, m, 'на', u, n);
    return '';
  }

  function label({kind, fields:f}) {
    switch (kind) {
      case 'joint': return 'лэлэ … на';
      case 'source': return words('мэн', ...f);
      case 'ongoing': return words('то лури ри', ...f, 'ри');
      case 'profile': return words('тэсу', f[0], f[1], 'лэмэ', f[2]);
      case 'not': return 'ли';
      case 'danger': return 'нэпо';
      case 'like': return words('нал', ...f, 'эн');
      case 'event': return 'то тэвин';
      case 'trace': return 'роум си';
      case 'stance': return words(...f.slice(0,6), f[6] && 'эн', f[6]);
      case 'на':
      case 'эна': return kind;
      default: return words(...f);
    }
  }

  function speak(node, compact, visible = () => true) {
    const {kind, kids:[a,b]} = node;
    const say = n => speak(n, compact, visible);
    const frame = n => words('тэ', say(n), 'эт');
    const branch = n => pair(n) ? frame(n) : say(n);
    if (!visible(node)) return '…';
    if (pair(node)) {
      const shared = compact && visible(a) && visible(b) && common(kind, a, b);
      if (shared) return words(shared, frame(a.kids[0]));
      return kind === 'joint' ? words('лэлэ', branch(a), 'на', branch(b))
        : words(branch(a), kind, branch(b));
    }
    if (!a) return label(node);
    if (kind === 'like') return words(say(a), label(node), frame(b));
    return words(label(node), kind === 'source' || kind === 'stance' ? frame(a) : say(a));
  }
  window.exprReader = {read, speak, label};
})();
