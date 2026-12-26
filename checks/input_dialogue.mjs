// The page never sees the deck. Check the extra grammar on unseen changes
// of participant, time, deixis, role and case of an omitted subject.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_syntax.js');
await import('../Письмо/input_dialogue.js');
const {words} = window.LAIU;
const check = window.inputCheck.prepare(words, window.inputTrials);
const base = window.inputSyntax.prepare(words);
const read = window.inputDialogue.prepare(words,base);
const forms = new Map();
const keys = ['who','verb','directive','again','negative','time','day','moment','holder','property','quality','object'];
function signature(r) {
  if (!r.trial) return 'reject';
  const fields = [r.kind];
  const add = (name,t) => {if (t) fields.push(name + ':' + (words[t.word]?.alias ?? t.word));};
  for (const k of ['preface','address','polite','joint']) add(k,r[k]);
  const clause = row => {
    for (const k of keys) {
      if (k === 'holder' && row.holder) add(k,{word:words[row.holder.word].base});
      else add(k,row[k]);
    }
    for (const role of [row.role,row.extra]) if (role) add(role.kind,role.value);
  };
  if (r.main.who?.supplied) fields.push('supplied');
  clause(r.main);
  if (r.child) {
    fields.push(r.child.shared ? '/shared' : r.child.restored ? '/restored' : r.child.who?.supplied ? '/supplied' : '/');
    clause(r.child);
  }
  add('question',r.main.question || r.child?.question);
  return fields.join(' ');
}
function probe(text, expected, single = false) {
  const tokens = check(text);
  const old = base(tokens,single);
  const result = read(tokens,single,true);
  assert.equal(!!result.trial, expected, text);
  if (expected) {
    assert.equal(result.status, 'ok', text);
    assert.notEqual(old.status,'ok', text);
    assert.deepEqual(read(tokens,single),old);
  }
  const input = tokens.map(t => t.word || t.raw).join(' ');
  forms.set((single ? '@ ' : '') + input, signature(result));
  return result;
}

const turns = JSON.parse(readFileSync(0,'utf8'));
assert.equal(turns.length,200);
let retained = 0, groups = 0, extra = 0, supplied = 0;
const fragments = new Map(), sources = new Map();
for (const text of turns) {
  const tokens = check(text);
  for (const active of [false,true]) {
    const prior = base(tokens,active);
    const off = read(tokens,active,false);
    assert.equal(off.status,prior.status);
    if (!prior.fragment) assert.deepEqual(off,prior);
    if (prior.status === 'ok') assert.deepEqual(read(tokens,active,true),prior);
  }
  const known = base(tokens,true);
  if (known.status === 'ok') {retained++; continue;}
  if (known.fragment) {
    const result = read(tokens,true,true);
    assert.equal(result.fragment,known.fragment);
    assert.equal(result.status,'outside');
    assert.notEqual(result.text,known.text);
    assert.deepEqual({...result,text:known.text},known);
    fragments.set(result.fragment,(fragments.get(result.fragment)||0)+1);
    groups++;
    continue;
  }
  const requires = read(tokens,false,true).status !== 'ok';
  const result = probe(text,true,requires);
  sources.set(result.trial,(sources.get(result.trial)||0)+1);
  // Change a single word or punctuation mark, including the absence of that
  // mark. A surviving reading must agree with the independent Lean parser.
  const changes = ['','во','ли','пум','лан','ин','пур','эна','и','а','мэмиам','вэн','рэв',
    'малэ','ти','мэс','куа','ну','эм','ки','тумлэ',',','.','?','!'];
  for (let i=0; i<tokens.length; i++) for (const word of changes) {
    if (tokens[i].raw === word) continue;
    const changed = check(tokens.map((t,j) => i === j ? word : t.raw).filter(Boolean).join(' '));
    if (changed.some(t => t.error)) continue;
    forms.set('@ '+changed.map(t => t.raw).join(' '), signature(read(changed,true,true)));
  }
  extra++;
  if (requires) {
    probe(text,false);
    supplied++;
  }
}
assert.deepEqual([retained,extra,supplied,groups],[156,20,2,24]);
assert.equal(sources.get('TALK'),18);
assert.equal(sources.get('Две фразы'),1);
assert.equal(sources.get('Союз эна'),1);
assert.equal(fragments.size,7);

for (const p of ['и','а','оо','имэ','ила']) {
  for (const verb of ['тун','пум','вэл']) for (const tense of ['',' лу']) {
    for (const o of ['а','и','у','омэ']) {
      const expected = p !== o || !['и','а'].includes(p);
      probe(p+' '+verb+tense+' '+o+' эм?',expected);
      probe(p+' тал '+verb+tense+' '+o+' эм?',expected);
    }
  }
  for (const day of ['тумло','тумлэ','тумлу']) for (const verb of ['ки','ру','роки']) {
    probe(day+' '+p+' '+verb+' эм?',true);
    probe(day+' '+p+' '+verb+' нуу.',true);
    probe(day+' '+p+' '+verb+' лу эм?',false);
  }
  for (const v of ['то','во']) {
    probe(v+' ри ари. '+p+' пи во эм?',true);
    probe(v+' ри там. пи то эм?',true,true);
    probe(v+' ри там. пи то эм?',false);
  }
}
for (const v of ['би','бис','пи']) for (const f of ['тим','нэм','рэл','мил']) {
  probe('и '+v+' ло а эна ли '+f+' лу а.',true);
  probe('и '+v+' а эна у '+f+' о.',true);
  probe('и '+v+' а эна ли '+f+'.',false);
}
for (const s of ['у ри лав тив.', 'там сула ри нэн ти.', 'у мит мэра куа и лэм ар эм?',
       'и тал ки лан у эм?', 'а мо ри лан о рэв пур!', 'нар мэмиам куа а!',
       'мэс у ри воу эм?', 'а ли би у эна тим о.', 'а ри вэн эм?']) probe(s,true);
for (const s of ['и ри нэн.', 'там сули ри нэн а.', 'и ри лав лав там.', 'а мо ри лан и рэв.',
       'а мо ри лан и лан о.', 'и мит мэра лэм ну куа а эм?', 'и мит мэра куа и лэм эм?',
       'а мит мэра куа а куа о эм?', 'и мит мэра куа и лэм ну лэм ар эм?',
       'а мо вэл лу и.', 'и мо вэл а.', 'малэ мо ролу мит то.', 'малэ, мо ролу мит тоу.', 'ал мэмиам куа и!',
       'ал мэмиам куа а?', 'мэс у ри то эм?', 'и вэл а а эм?', 'и тал вэл эм?',
       'во ри ти. пи воу эм?', 'во ри ти. пи во?', 'во ри ти. пи во эм? ла.',
       'и би а эна эна ли тим а.', 'и би а эна ли тим и.', 'и би эна ли тим а.',
       'и би ас а эна ли тим а.', 'и тиа би а эна ли тим а.', 'и би а эна ролу тим а.',
       'и би а эна ли тим а?', 'и би а эна ли тим а эна мил о.']) probe(s,false,true);
const pud = window.inputCheck.prepare(words,{},new Map([['вэл','проба']]));
assert.equal(read(pud('и вэл а эм?'),true,true).status,'outside');
assert.equal(read(check('и вэл а эм?'),false,'yes').status,'outside');
assert.equal(read(check('во ри ти. пи во эм?'),'yes',true).status,'outside');
console.log('Группы', Object.fromEntries(fragments), 'Источники', Object.fromEntries(sources));
const rejected = [...forms.values()].filter(x => x === 'reject').length;
console.log('Дополнительные входы',forms.size,'принято',forms.size-rejected,'отказов',rejected);
// Keep the previous matrix intact. The storyteller, the person who wants
// the story and its recipient may all be different.
const previous = forms.size;
const persons = Object.keys(words).filter(w => words[w].group === 'Местоимения');
assert.equal(persons.length,13);
for (const h of persons) for (const p of persons) for (const r of persons) {
  const q = h+' ми тэ '+p+' мит мэра куа '+r;
  const frame = probe(q+' лэм ну эт эм?',true);
  assert.deepEqual([frame.main.who.word,frame.child.who.word,frame.child.role.value.word,
    frame.child.extra.value.word,frame.main.question.word],[h,p,r,'ну','эм']);
  assert.equal(frame.child.question,undefined);
  probe(q+' эт эм?',true);
  probe(q+' лэм ну эм эт?',false);
  probe(q+' лэм ну эм?',false);
}
for (const n of Object.keys(words).filter(w => words[w].group === 'Существительные')) {
  probe('а ми тэ и мит мэра куа а лэм '+n+' эт эм?',true);
  probe('и мит лу мэра куа а лэм '+n+' эм?',true);
  probe('и мит мэра куа а лэм '+n+' эм?',true);
}
for (const q of ['имэ ми тэ умэ мит мэра куа омэ эт эм?', 'и мит лу мэра куа авэ эм?',
  'авэ ми тэ эмэ мит мэра куа амэ лэм там эт эм?']) probe(q,true);
for (const q of ['и ми тэ мит мэра куа а эт эм?', 'а ми тэ и мит мэра куа а эм эт эм?',
  'а ми тэ и мит мэра куа а эт?', 'а ми тэ и мит мэра лэм ну куа а эт эм?',
  'и мит лу мэра куа а лэм ки эм?', 'и мит лу мэра куа а лэм ну лэм там эм?',
  'а ми тэ и мит мэра куа а лэм ну эт эм эт?', 'а мо мит лу мэра куа о эм?',
  'а ми тэ и мит мэра куа а куа о эт эм?', 'а ми тэ и мит мэра куа а лэм эт эм?']) probe(q,false);
const storyRejects = [...forms.values()].slice(previous).filter(x => x === 'reject').length;
console.log('Вопросы о рассказе',forms.size-previous,'принято',forms.size-previous-storyRejects,'отказов',storyRejects);
const clear = new Map(Object.entries(words).filter(([,v]) => v.group === 'Ясные формы')
  .map(([word,v]) => [v.alias,word]));
const marked = p => clear.get(p) || p;
const spoken = text => text.replaceAll(' ','').replace(/(.)\1+/gu,'$1');
const normalKeys = new Set(), clearKeys = new Set();
const storySize = forms.size;
for (const h of persons) for (const p of persons) for (const r of persons) {
  const form = (x,y,z) => x+' ми тэ '+y+' мит мэра куа '+z+' лэм ну эт эм';
  const raw = form(h,p,r);
  const precise = form(marked(h),marked(p),marked(r));
  assert.equal(signature(probe(precise+'?',true)),signature(read(check(raw+'?'),false,true)),precise);
  normalKeys.add(spoken(raw));
  clearKeys.add(spoken(precise));
}
assert.deepEqual([normalKeys.size,clearKeys.size],[343,2197]);
console.log('Профили рассказа',normalKeys.size,clearKeys.size,'новых написаний',forms.size-storySize);
if (process.argv.includes('--lean')) {
  const run = spawnSync('lake',['env','lean','-DwarningAsError=true','--run','../checks/input_dialogue.lean'], {
    cwd:fileURLToPath(new URL('../Lean/',import.meta.url)),input:[...forms.keys()].join('\n')+'\n',
    encoding:'utf8', windowsHide:true,timeout:120000,maxBuffer:8*1024*1024,
  });
  if (run.error) throw run.error;
  assert.equal(run.status,0,run.stderr+run.stdout.slice(0,400));
  const rows = run.stdout.trimEnd().split(/\r?\n/);
  assert.equal(rows.length,forms.size);
  let i = 0;
  for (const [text,expected] of forms) assert.equal(rows[i++],expected,text);
  console.log('Роли дополнительных реплик совпали с Lean.');
}
