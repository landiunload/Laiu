// Exercise only the published API and real tokens, as in the offline editor.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_links.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const short = check('Им о ки ло, эли роки лу.');
const full = check('Им о ки ло, эли о роки лу.');

// A paused continuation has no new seam. Only omitting the subject
// immediately after эли requires the optional phonology module.
for (const dependency of [undefined, {prepare(){throw Error();}}, {prepare:()=>({})},
  {prepare:()=>({afterEli(){throw Error();}})}]) {
  window.shortSeams = dependency;
  const basic = window.inputLinks.prepare(stock);
  assert.equal(basic(short), undefined);
  assert.equal(basic(full)?.kind, 'statement');
  assert.equal(basic(check('Им о ки ло, роки лу.'))?.kind, 'statement');
  assert.equal(basic(check('Им о ки ло, эли у ки лу.'))?.kind, 'statement');
}
await import('../Письмо/short_seams.js');
const read = window.inputLinks.prepare(stock);
assert.equal(read(short)?.kind, 'statement');
const edges = window.shortSeams.prepare(stock);
const seams = Object.fromEntries(Object.keys(stock).map(w => {
  const value = edges.afterEli(w);
  assert.equal(typeof value, 'boolean');
  return [w, value];
}));
// The stricter phase test wrongly rejects роки, the goal test admits ли.
assert.equal(edges.phase('эли', 'роки'), false);
assert.equal(edges.goal('эли', 'ли'), true);
assert.equal(window.inputLinks.prepare({...stock, 'элироки':{}})(short), undefined);

function inspect(text) {
  const tokens = check(text);
  for (const t of tokens) {
    Object.freeze(t.notes);
    Object.freeze(t);
  }
  const result = read(Object.freeze(tokens));
  if (result === undefined) return null;
  assert.equal(result.kind, 'statement');
  assert.ok(result.notes.length && result.notes.every(x => typeof x === 'string' && x.trim()));
  const roles = [];
  let next = 0;
  for (const [label, start, end] of result.parts) {
    if (tokens[next]?.raw === ',') next++;
    assert.equal(start, next, text);
    assert.ok(Number.isInteger(end) && end >= start && end < tokens.length, text);
    const raw = text.slice(tokens[start].start, tokens[end].end);
    const words = tokens.slice(start, end+1).map(t => t.word);
    assert.deepEqual(raw.toLowerCase().split(/\s+/u), words, text);
    roles.push([label, words]);
    next = end+1;
  }
  assert.equal(next, tokens.length - Number(tokens.at(-1)?.raw === '.'), text);
  return [roles, result.notes];
}

// A non-Atlas token or input error must never become a valid link.
const test = check('эли и ки.');
test[2].source = 'PUD';
assert.equal(read(test), undefined);
test[2].source = 'Атлас';
test[1].error = 'ошибка';
assert.equal(read(test), undefined);
const answers = JSON.parse(readFileSync(0,'utf8')).map(inspect);
console.log(JSON.stringify({answers, seams}));
