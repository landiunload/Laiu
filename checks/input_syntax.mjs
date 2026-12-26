// Compare labelled roles with Lean, independently of page rendering and punctuation.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_syntax.js');
const {words} = window.LAIU;
const check = window.inputCheck.prepare(words, window.inputTrials);
const inspect = window.inputSyntax.prepare(words);
const read = (text, single = false) => inspect(check(text), single);
const word = t => t ? words[t.word].alias ?? t.word : '';
const owner = t => word({word:words[t.word].base});
const participant = (t, adj) => (['Местоимения','Ясные формы'].includes(words[t.word].group)
  ? 'person:' : 'noun:') + (adj ? word(adj) + ' ' : '') + word(t);

function fields(row) {
  const values = [row.who, row.negative, row.verb, row.time, row.question].map(word);
  if (row.holder) values.push('holder:' + owner(row.holder));
  for (const tag of ['moment','again','phase','continuing','result','property','pace','counted','ask'])
    if (row[tag]) values.push(tag + ':' + word(row[tag]));
  if (row.restrictor) {
    values.push('restrictor:' + row.restrictor.words.map(word).join(' '));
  }
  if (row.link) values.push((row.mark ? 'ас:' : 'object:') + 'link:' + word(row.link));
  if (row.object) values.push((row.mark ? 'ас:' : 'object:') +
    (row.object.word === 'эмир' ? 'gap:эмир' : participant(row.object, row.quality)));
  if (row.owner) values.push('owner:' + owner(row.owner));
  if (row.role) values.push(row.role.kind + ':' + (row.role.kind === 'location'
    ? word(row.role.value) : participant(row.role.value)));
  if (row.role?.owner) values.push('landmark:' + owner(row.role.owner));
  if (row.focus) values.push('focus:' + row.focus.target);
  return values.join('|');
}
function signature(result) {
  if (result.status !== 'ok') return 'reject';
  if (!result.main) return result.kind + ':' + word(result.answer || result.courtesy);
  const {kind, main, child, gap, ask} = result;
  const start = kind === 'open' ? kind + ':' + gap + ':' + word(ask) : kind;
  const join = child?.relative ? '/#' : child?.shared ? (main.action ? '=' : '/=') : '/';
  return start + ':' + fields(main) + (child ? join + fields(child) : '');
}

const people = Object.keys(words).filter(s =>
  ['Местоимения','Ясные формы'].includes(words[s].group));
const nouns = Object.keys(words).filter(s => words[s].group === 'Существительные');
assert.equal(people.length, 19);
assert.equal(nouns.length, 30);
const cases = new Map();
function add(parts, accepts = true) {
  const text = parts.filter(Boolean).join(' ');
  const result = read(text);
  assert.equal(result.status === 'ok', accepts, text + ' · ' + (result.text || result.status));
  cases.set(text, signature(result));
}
for (const w of ['ла', 'ли', 'мали', 'малу']) add([w]);
const examples = {
  ки:'куа там', роки:'эн тив', ру:'ин ти', но:'', нум:'ил', ву:'вус', сум:'ил',
  кэ:'ил эн о', му:'вус куа а', ко:'там', пи:'ас ну', би:'мон', бис:'бэ', мит:'мон куа и',
  та:'', ра:'', мил:'тив', тим:'', ро:'там', мэло:'', рэл:'', нэм:'', мэу:'',
};
const clocks = ['', 'ло', 'лэ', 'лу'];
const questions = ['', 'эм', 'лам', 'лим'];
let n = 0;
for (const p of people) {
  for (const [v, arg] of Object.entries(examples)) {
    for (const time of clocks) for (const neg of ['', 'ли']) {
      add([p, neg, v, time, arg, questions[(n++ + clocks.indexOf(time)) % 4]]);
    }
  }
  for (const q of people) {
    for (const mark of ['', 'ас']) {
      add([p, 'ли би лу', mark, q, 'эм'], p !== q || !['и','а'].includes(p));
    }
    for (const outer of ['', 'ли']) for (const inner of ['', 'ли']) {
      add([p, outer, 'та', clocks[n % 4], 'тэ', q, inner, 'нум', clocks[(n+1) % 4],
           'ил', questions[n % 4], 'эт', questions[Math.floor(n / 4) % 4]]);
      n++;
    }
    add([p, 'та тэ', q, 'ки эм']);
    add([p, 'та тэ', q, 'ки эт эм']);
  }
  for (const v of ['та','мит','ра','тим','ро','нэм','мэу']) {
    add([p, 'ли', v, 'ло тэ а ли роки лу']);
    add([p, v, 'тэ и му ил куа а эт лим']);
  }
  for (const where of ['боу','ниу','ину','эну','тоу','воу','ин тив','ин ти','ин там']) {
    add([p, 'ри', where]);
    add([p, 'ли ри лу', where, 'лим']);
  }
  for (const v of Object.keys(examples)) {
    const obj = v === 'пи' ? 'ас ну' : ['му','кэ','сум'].includes(v) ? 'ил' : '';
    add([p, v, obj, 'ин тив']);
  }
  for (const tail of ['ки ил','но ас у','ки лу ло','ли ли ки','ки эм эм','му куа а',
    'мит ил куа','мэу ил','сум','кэ','би ас','нум ли','та тэ а эм','та тэ ки эт',
    'ро тэ о ки эм эт','та тэ эт','та тэ о ки эт эт','бис а и']) add([p, tail], false);
}
for (const obj of nouns) {
  add(['и пи ас', obj]);
  add(['у му лу', obj, 'куа ээ лам']);
}

// Separate browser policy from the Lean corpus: register, punctuation and support limits.
assert.equal(read('').status, 'empty');
for (const text of ['и мэу ки', 'и та тэ у ра тэ а ки эт эт', 'о ки ло куа тив ин там',
  'а тал пи ну ну', 'а ли ки эм? и ки.', '«а ки эм»', 'мали, ‹Ирина›.', 'и мэло тэ а ки эт',
  'а би вэну', 'и мэло Дана', 'а ки?','а ли ки эм? ла?','ла? ли.', 'и та тэ а ки эм?']) {
  assert.notEqual(read(text).status, 'ok', text);
}
assert.equal(read('и ки ил').status, 'check');
assert.equal(read('а тал пи ну').child.object.word, 'ну');
assert.equal(read('и сум').status, 'check');
assert.equal(read('а ли ки эм? ла.').answer.word, 'ла');
assert.equal(read('а ли ки лим? ли').answer.word, 'ли');
assert.equal(read('а ли ки лам?').main.question.word, 'лам');
assert.equal(read('и та тэ у ки эм.').child.question.word, 'эм');
assert.equal(read('и та тэ у ки эм.').kind, 'statement');
assert.equal(read('и та тэ у ки эт эм?').kind, 'question');
assert.equal(read('и та тэ у ки эм эт лим?').child.question.word, 'эм');
assert.equal(read('и та тэ у ки эм эт лим?').main.question.word, 'лим');
assert.equal(read('и та тэ у ки эм эт лим?').complete, false);
assert.equal(read('и та тэ у ки эм.').complete, true);
assert.equal(read('Ли.').kind, 'answer');
assert.equal(read('ли, и нум ил.').preface.word, 'ли');
assert.equal(read('ли, и нум ил.').main.negative, null);
assert.equal(read('ли, и ли нум ил.').main.negative.word, 'ли');
assert.equal(read('ла. а мил ну эм?').kind, 'question');
assert.equal(read('ла. ли.').status, 'outside');
assert.equal(read('и.').status, 'outside');
assert.equal(read('и ри тоу.').main.role.kind, 'location');
assert.equal(read('о му ло ил куа а').main.role.kind, 'recipient');
assert.equal(read('а ки ло куа там').main.role.kind, 'goal');
assert.equal(read('о му ло ил куа а').main.object.word, 'ил');
assert.equal(read('и би ас а').main.mark.word, 'ас');
assert.equal(read('а ли ки').main.negative.word, 'ли');
assert.equal(read('а ли ки').main.time, null);
assert.equal(read('а ки ил').token.word, 'ил');
assert.equal(read('и та тэ о ли ки лу эт').main.negative, null);
assert.equal(read('и та тэ о ли ки лу эт').child.negative.word, 'ли');
assert.equal(read('а би имя').status, 'outside');
const noTrials = window.inputCheck.prepare(words);
assert.equal(inspect(noTrials('и би ас а')).status, 'ok');
const pud = window.inputCheck.prepare(words, {}, new Map([['типу','вид'],['ил','другое']]));
assert.equal(inspect(pud('и пи типу')).status, 'outside');
assert.equal(inspect(pud('и пи ил')).main.object.gloss, words.ил.d);

const rejected = [...cases.values()].filter(s => s === 'reject').length;
assert.deepEqual([cases.size, rejected], [7834, 346]);
// Additional rows use a separate mode so the original matrix remains intact.
function withListener(text, accepts = true) {
  const result = read(text, true);
  assert.equal(result.status === 'ok', accepts, text + ' · ' + (result.text || result.status));
  cases.set('@ ' + text, signature(result));
}
for (const p of people) {
  for (const op of ['ми','лип','тал','тил','мэру']) {
    for (const outer of ['', 'ли']) for (const inner of ['', 'ли']) {
      add([p, outer, op, 'ло', inner, 'нум ил эм']);
      add([p, outer, op, 'тэ а', inner, 'роки лу эт']);
    }
    add([p, op, 'ви там'], op === 'ми');
    add([p, op, 'тэ пи ас ур эт']);
    add([p, op, 'тэ и ри тоу']);
    add([p, op, 'ки ил'], false);
  }
  for (const modifier of ['ролу', 'тиа', 'нэо']) add([p, modifier, 'ки лу ка куа тив']);
  add([p, 'ки ки']);
  add([p, 'ли би ло би мон']);
  add([p, 'мил сии']);
  add([p, 'мил наа'], ['ии','ила','инэ','аа','уу','оо','ээ'].includes(words[p].alias || p));
  add([p, 'ри сим']);
  add([p, 'ри ви там']);
  add([p, 'ро мон суламэ']);
  add([p, 'мэло там сулила']);
  add([p, 'ки носу']);
  add([p, 'мит сиу']);
  add([p, 'ми ру куа там сула']);
  add([p, 'ри ин тив сулила']);
  add([p, 'пи ну бу']);
  add([p, 'пи бу ну бу'], false);
  add(['лулу', p, 'ки лу']);
  add(['лулу', p, 'ки ло'], false);
  for (const tail of ['бу му ил', 'му бу ил', 'му ил бу', 'му ил куа а бу','му ил эн о бу'])
    add([p, tail, 'эм']);
  for (const tail of ['му бу ил бу','му ил бу бу','му бу куа и','му ил куа бу и']) add([p,tail],false);
  for (const wh of ['эмлу','эмбо','эмэн','эмкуа']) add([wh, p, 'роки лу']);
  add(['эмир', p, 'ри']);
  add(['эмас', p, 'би ло']);
  add(['эмас', p, 'тил ко']);
  add(['эмки ир', p, 'пи']);
  add([p, 'та тэ эмбо о ри эт эм']);
  add([p, 'пи ир тэ тэр ко там эт эм']);
}
for (const a of Object.keys(words).filter(s => words[s].group === 'Прилагательные')) {
  add(['ил ри', a]);
  add(['то ри', a, 'сок сула эм']);
  add(['а ми', a, 'тамам']);
}
for (const text of ['пи ас и эм','ми тэ и ри тоу эт эм','ли лип ки эм','лип ли ки эм',
  'би мон эм','мо ли ки','эмбо ри','эмэн ки','эмкуа ру лу']) {
  assert.notEqual(read(text).status, 'ok', text);
  withListener(text);
}
for (const text of ['ми ил','нэм','пи и','эмлу ки','эмас пи','и та тэ ки эт','та тэ ки эт эм',
  'ми тэ ки ил эт эм','мо ки ло','мо ми ки','нэм тэ у ки эт эм','ли ролу ки эм',
  'ли ролу пи ил эм','ри ло ин тив эм','ли ри сим эм','сум ас ил эм','сум ил ин тив эм',
  'сум сум ил эм','кэ ил ин тив эм','му му ил куа а эм']) withListener(text, false);
// The same listener may be left out of a question but never a statement.
for (const op of ['ми','лип','тал','тил','мэру']) {
  for (const neg of ['', 'ли']) for (const action of ['ки', 'ли ки', 'пи ас и', 'но', 'нум ил']) {
    const body = [neg, op, action].filter(Boolean).join(' ');
    withListener(body, false);
    for (const q of questions.slice(1)) withListener(body + ' ' + q);
  }
}
for (const verb of ['пи','би','бис','мил','та','тим','ро','мэло','рэл','нэм']) {
  for (const target of people) for (const mark of ['','ас'])
    withListener([verb, mark, target, 'эм'].filter(Boolean).join(' '), target !== 'а');
}
for (const word of Object.keys(words).filter(s => words[s].group === 'Существительные' ||
    ['-ур','-ас','-ум','-ив','-эвэ','-ри','-ал','-ам'].includes(words[s].op))) {
  add(['эмбо', word, 'ри']);
  add(['и ми', word]);
}
for (const text of ['эмир а ки','эмас а пи ну','эмки ти а ки','эмки ти ри ин',
  'эмас эн сим эла сим','эмбо и ри тоу','эмбо и ки куа тив','эмир и ри лу ло'])
  add([text], false);
for (const text of ['а ки эм?','и ми но','и ри сим','ила мо ки носу','о ми тэ у пи ну эт'])
  assert.deepEqual(read(text, true), read(text));
assert.equal(read('а пи и эм', true).main.who.supplied, undefined);
assert.equal(read('пи и эм', true).main.who.supplied, true);
assert.equal(read('пи и эм', 'group').status, 'outside');
assert.equal(read('и лип ло ли ки').child.negative.word, 'ли');
assert.equal(read('и лип ло ли ки').main.negative, null);
assert.equal(read('и ми тэ а ри тоу').child.shared, undefined);
assert.equal(read('и ми тэ ри тоу').child.shared, true);
assert.equal(read('эмир пи ну?').gap, 'actor');
assert.equal(read('эмас и пи?').gap, 'object');
assert.equal(read('эмир пи ну? ла.').status, 'outside');
assert.equal(read('ил.').fragment, 'noun');
assert.equal(read('ил.').status, 'outside');
assert.equal(read('ил?').fragment, undefined);
assert.equal(read('а пи и эм? ла.').answer.word, 'ла');
assert.equal(read('и ми пиур').child, undefined);
assert.equal(read('и ми пи ур').child.object.word, 'ур');
assert.equal(read('и ми пиур').main.object.word, 'пиур');
assert.equal(read('а ли лип ки эм? ли.').answer.word, 'ли');
assert.equal(read('и му ил бу куа у').main.focus.target, 'item');
assert.equal(read('и му ил куа у бу').main.focus.target, 'recipient');
for (const [person, adverb] of [['а','лэлэ'], ['у','лулу'], ['о','лоло']]) {
  const first = [adverb,person,'ки','эм'], last = [person,'ки',adverb,'эм'];
  add(first);
  add(last);
  assert.equal(signature(read(first.join(' '))), signature(read(last.join(' '))));
  const half = adverb.slice(0,2);
  add([person,'ки',half,half,'эм'], false);
  add([half,half,person,'ки','эм'], false);
  add([adverb,person,'ки',adverb,'эм'], false);
}
const failures = [...cases.values()].filter(s => s === 'reject').length;
assert.deepEqual([cases.size, failures], [11291, 745]);
const bases = Object.keys(words).filter(s => words[s].group === 'Прилагательные');
const degrees = Object.keys(words).filter(s => words[s].op === 'долгота');
assert.equal(bases.length, 12);
assert.deepEqual([...degrees].sort(), bases.map(s => s.replace(/[аэиоу]/, '$&$&')).sort());
for (const form of degrees) {
  const base = words[form].base;
  assert.equal(base.replace(/[аэиоу]/, '$&$&'), form);
  for (const actor of [...people, ...nouns, 'то', 'во', 'том', 'вом']) {
    for (const a of [base, form]) {
      add([actor, 'ри', a]);
      add([actor, 'ри', a, 'эм']);
      assert.equal(read(actor + ' ри ' + a).main.property.word, a);
    }
  }
  for (const question of ['лам', 'лим']) add(['там ри', form, question]);
  // VOICE-11 also includes a possessor, a plural subject and a nominal predicate.
  for (const a of [base, form]) {
    add(['мон сула ри', a]);
    add(['ариам ри', a]);
    add(['то ри', a, 'там эм']);
    add(['то ри', a, 'там']);
    add(['и ри', a, 'ари ин тив']);
    add(['и ри ло', a, 'ари']);
    add(['и ли ри', a, 'ари эм']);
    add(['и ми ри', a, 'ари']);
    add(['и та тэ а ри', a, 'ари эт']);
    add(['и ри', a, 'ари ари'], false);
    add(['и ри', a, 'ари ин'], false);
    add(['и ри', a, 'ари куа тив'], false);
  }
  add(['и ри ло', form, 'ин тив']);
  add(['и та тэ а ри', form, 'ин тив эт']);
  add(['и ми ри', form, 'ин тив']);
  add(['и ли ри ло', form]);
  add(['и та тэ а ри', form, 'эт']);
  add(['а лип ри', form]);
  add(['то ри', form, 'сок сула эм']);
  add(['и ми', form, 'тамам']);
  add(['и пи', form, 'ари']);
  add(['и ри', form, 'ари']);
  assert.equal(read(form + ' ари').fragment, 'noun');
  cases.set('~ ' + form + ' ари', 'fragment:noun');
  withListener('ри ' + form + ' эм');
  add(['и ри', base, 'ин тив']);
  assert.equal(read('и ри ' + base + ' ин тив').main.role.kind, 'place');
  for (const reference of ['тив', 'тамам', 'а', 'имэ']) {
    add(['и ри', form, 'ин', reference]);
    assert.equal(read('и ри ' + form + ' ин ' + reference).main.role.kind, 'reference');
  }
  for (const actor of ['и', 'там']) {
    add([actor, 'ри', form.replace(/[аэиоу]/, '$&$&')], false);
    add([actor, 'ри', form, form], false);
    add([actor, 'ри ув', form], false);
  }
  add(['и ми', form], false);
  add(['и ри', form, 'ин'], false);
  add(['и ри', form, 'ин там сули'], false);
  add(['там ри', form, 'ин тив'], false);
  add(['эмас эн', form, 'эла', base], false);
}
for (const text of ['и ри симу', 'там ри симу', 'и ри ваау', 'там ри вииу']) add([text], false);
const totalFailures = [...cases.values()].filter(s => s === 'reject').length;
console.log('Уникальных входов', cases.size, 'принято', cases.size-totalFailures, 'отказов', totalFailures);
// A rank separator is not a digit. Counted nouns do not also take -ам.
const digits = ['нэ','кати','кити','коти','оти','ото','уки','ики','оки','ати'];
for (const w of [...digits,'па','ит','тэл']) {
  for (const n of ['', 'ти', 'тиам', 'ир', 'ирам', 'киур', 'киурам']) {
    const text = [w,n].join(' ').trim();
    const valid = digits.includes(w) && !n.endsWith('ам');
    const result = read(text);
    assert.equal(result.fragment, valid ? 'count' : undefined, text);
    if (digits.includes(w) && n.endsWith('ам')) assert.equal(result.status, 'check', text);
    assert.notEqual(result.status, 'ok', text);
    cases.set('~ ' + text, valid ? 'fragment:count' : 'reject');
  }
}
if (process.argv.includes('--dialogues')) {
  const turns = JSON.parse(readFileSync(0,'utf8'));
  let admitted = 0, restored = 0, groups = 0;
  for (const text of turns) {
    const plain = read(text);
    const result = read(text, true);
    // A turn needing context must not be presented as a grammar mistake.
    for (const r of [plain,result]) assert.ok(['ok','outside'].includes(r.status), text + ' · ' + r.text);
    if (plain.status === 'ok') assert.deepEqual(result, plain);
    if (plain.fragment) {
      assert.equal(plain.status, 'outside');
      assert.deepEqual(result, plain);
      if (plain.address) cases.set('! '+word(plain.address), 'address:' + word(plain.address));
      cases.set('~ ' + plain.words.map(t => t.word).join(' '), 'fragment:' + plain.fragment);
      groups++;
    }
    if (result.status !== 'ok') continue;
    const supplied = plain.status !== 'ok';
    if (supplied) {
      assert.equal(result.main.who.supplied, true);
      restored++;
    } else admitted++;
    const core = check(text).filter(t => t.word).map(t => t.word);
    if (result.preface) add([core.shift()]);
    if (result.address) {
      const address = core.shift();
      cases.set('! '+address, 'address:' + address);
    }
    if (result.kind === 'question' && result.answer) add([core.pop()]);
    if (supplied) withListener(core.join(' '));
    else add(core);
    assert.equal(signature(result), cases.get((supplied ? '@ ' : '') + core.join(' ')), text);
  }
  console.log('Целых реплик', admitted, 'из', turns.length);
  console.log('Дополнительно с явным адресатом', restored);
  console.log('Групп без контекста', groups);
}
if (process.argv.includes('--lean')) {
  const oracle = spawnSync('lake', ['env', 'lean', '-DwarningAsError=true', '--run', '../checks/input_syntax.lean'], {
    cwd:fileURLToPath(new URL('../Lean/', import.meta.url)), encoding:'utf8', windowsHide:true,
    input:[...cases.keys()].join('\n') + '\n', timeout:120000, maxBuffer:8 * 1024 * 1024,
  });
  if (oracle.error) throw oracle.error;
  assert.equal(oracle.status, 0, oracle.stderr + oracle.stdout.slice(0,1000));
  const rows = oracle.stdout.trimEnd().split(/\r?\n/);
  assert.equal(rows.length, cases.size, 'Lean · число ответов');
  let i = 0;
  for (const [text, expected] of cases) assert.equal(rows[i++], expected, text);
  console.log('Роли и отказы совпали с Lean.');
}
