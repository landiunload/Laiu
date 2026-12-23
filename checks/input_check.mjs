// Run with Node, no browser or network.
import assert from 'node:assert/strict';
globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
const {prepare, readTerms, alphabet, refusal} = window.inputCheck;
const {words} = window.LAIU;
const trials = window.inputTrials;
const check = prepare(words, trials);
const notes = (s, speech) => check(s, speech).flatMap(t => t.notes).join(' ');
const issues = (s, speech) => check(s, speech).filter(t => t.error);
assert.equal(new Set(alphabet).size, 15);
assert.equal(Object.keys(words).length, 830);
assert.equal(Object.keys(trials).length, 138);
for (const [word, d] of Object.entries(words)) {
  for (const raw of [word, word.toUpperCase()]) {
    const [item] = check(raw);
    assert.deepEqual([item.raw, item.word, item.source, item.gloss], [raw, word, 'Атлас', d.d]);
    assert.equal(refusal(raw.toLowerCase()), '');
  }
  if (d.alias) for (const prefix of ['', 'сул']) {
    assert.ok(notes(prefix + d.alias).includes('«' + prefix + word + '»'));
    assert.doesNotMatch(notes(prefix + word), /помехах/);
  }
}
for (const [word, [source, gloss]] of Object.entries(trials)) {
  const [item] = check(word);
  assert.deepEqual([item.source, item.gloss], [source, gloss]);
  assert.ok(gloss);
}
for (const text of ['а ки эм?', 'и та тэ у ки эм.', 'и та тэ а ра тэ у ки лу',
  'и та тэ у ки эт эм?', '‹тэ эт›. «Düsseldorf».', 'мали, ‹Дана [ˈdana]›.']) {
  assert.deepEqual(issues(text), [], text);
}
assert.match(notes('и та тэ у ки эм.'), /Вопрос внутри/);
assert.match(notes('и та тэ у ки эт эм?'), /Вопрос вне/);
assert.match(notes('и та тэ а ра тэ у ки эм'), /Глубина — 2/);
assert.match(notes('и мэло лэ тэ то лури ри лэ ри эт'), /Проба EXPR/);
assert.match(notes('а рис рис тэ нэпо эт'), /Проба EXPR/);
for (const marker of ['лэ', 'лэлэ'])
  assert.match(notes('и ' + marker + ' мэу на нэм тэ а роки лу эт'), /Проба EXPR/);
assert.match(notes('и мэу на нэм тэ а роки лу эт'), /сам по себе/);
assert.match(notes('куа а'), /гласную заново/);
assert.match(notes('ар ри'), /согласные/);
assert.doesNotMatch(notes('куа, а'), /гласную заново/);
assert.equal(check('«и та тэ у ки эм»').filter(t => t.source).length, 0);
assert.equal(check('«и та тэ у ки эм»', true).filter(t => t.source).length, 6);
assert.equal(check('и ‹тэ› эт').find(t => t.word === 'эт').error.includes('нет открытой'), true);
for (const s of ['эт', 'тэ эт', 'тэ.', 'и та тэ у ки. эт', '‹', '‹›', '›', 'и‹имя›',
  '‹имя›и', '‹а ‹б›', 'и\u200bи', 'мк', 'ииии', 'тку', 'тумп', 'миркка',
  'бэло', 'y', 'иa', 'тэ🙂', '42', 'миркэми']) assert.ok(issues(s).length, s);
assert.throws(() => check('и'.repeat(4097)));
const text = '‹🙂›  и\n  вэну.';
for (const t of check(text)) assert.equal(text.slice(t.start, t.end), t.raw);
const header = 'форма\tзначение\n';
for (const sample of ['а\t', 'a\tсмысл', 'мэу\tскрыто\u202e', 'тэ\tраз\nтэ\tдва',
  'а'.repeat(65)+'\tдлинно', 'и\tраз\tдва']) assert.throws(() => readTerms(header+sample));
const data = readTerms('\uFEFF'+header+'и\tзамена\r\nвэри\tжить\r\nвэну\tвозраст\r\nтипу\tвид\n');
assert.ok(data.archived);
assert.ok(!data.words.has('вэну'));
const custom = prepare(words, trials, data.words);
assert.equal(custom('и')[0].gloss, words.и.d);
assert.match(custom('и')[0].notes.join(' '), /Сверьте смысл/);
assert.equal(custom('вэри')[0].source, 'EXPR');
assert.equal(custom('типу')[0].source, 'PUD');
assert.equal(custom('вэну')[0].source, 'TALK');
assert.match(custom('вэну')[0].notes.join(' '), /снято/);
assert.equal(prepare(words)('ии')[0].source, 'Атлас');
console.log('Проверены 830 форм, 138 проб, явные лица, границы и отказы.');
