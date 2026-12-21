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
const read = text => inspect(check(text));
const word = t => t ? words[t.word].alias ?? t.word : '';
const participant = t => (words[t.word].group === 'Существительные' ? 'noun:' : 'person:') + word(t);

function fields(row) {
  const values = [row.who, row.negative, row.verb, row.time, row.question].map(word);
  if (row.object) values.push((row.mark ? 'ас:' : 'object:') + participant(row.object));
  if (row.role) values.push(row.role.kind + ':' + (row.role.kind === 'location'
    ? word(row.role.value) : participant(row.role.value)));
  return values.join('|');
}
function signature(result) {
  if (result.status !== 'ok') return 'reject';
  if (!result.main) return result.kind + ':' + word(result.answer || result.courtesy);
  return result.kind + ':' + fields(result.main) + (result.child ? '/' + fields(result.child) : '');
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
  'а тал пи ну', 'а ли ки эм? и ки.', '«а ки эм»', 'мали, ‹Ирина›.', 'и мэло тэ а ки эт',
  'а би вэну', 'и мэло Дана', 'а ки?','а ли ки эм? ла?','ла? ли.', 'и та тэ а ки эм?']) {
  assert.notEqual(read(text).status, 'ok', text);
}
assert.equal(read('и ки ил').status, 'check');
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
console.log('Уникальных строк', cases.size, 'принято', cases.size-rejected, 'отказов', rejected);
if (process.argv.includes('--dialogues')) {
  const turns = JSON.parse(readFileSync(0,'utf8'));
  let admitted = 0;
  for (const text of turns) {
    const result = read(text);
    // A turn needing context must not be presented as a grammar mistake.
    assert.ok(['ok','outside'].includes(result.status), text + ' · ' + result.text);
    if (result.status !== 'ok') continue;
    admitted++;
    const core = check(text).filter(t => t.word).map(t => t.word);
    if (result.preface) add([core.shift()]);
    if (result.kind === 'question' && result.answer) add([core.pop()]);
    add(core);
    assert.equal(signature(result), cases.get(core.join(' ')), text);
  }
  console.log('Целых реплик', admitted, 'из', turns.length);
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
