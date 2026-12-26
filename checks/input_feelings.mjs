// Run the same offline tokenizer as the page, with the experiment opted in.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/short_seams.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_syntax.js');
await import('../Письмо/input_feelings.js');

const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock, window.inputTrials);
const ordinary = window.inputSyntax.prepare(stock);
const read = window.inputFeelings.prepare(stock);

function inspect(text) {
  const tokens = check(text);
  for (const token of tokens) Object.freeze(token);
  const result = read(Object.freeze(tokens));
  if (result === undefined) return null;
  assert.equal(result.kind, 'statement', text);
  assert.notEqual(ordinary(tokens).status, 'ok', text);
  assert.ok(result.notes.every(n => typeof n === 'string' && n.length), text);
  let position = 0;
  for (const [label, start, end] of result.parts) {
    assert.ok(typeof label === 'string' && label.length, text);
    assert.equal(start, position, text);
    assert.ok(Number.isInteger(end) && end >= start && end < tokens.length, text);
    assert.ok(tokens.slice(start, end+1).every(t => t.word && !t.error && t.source === 'Атлас'), text);
    position = end + 1;
  }
  assert.equal(position, tokens.length - Number(tokens.at(-1)?.raw === '.'), text);
  return result;
}

const example = 'и лэ мэу на нэм тэ а роки лу эт';
assert.equal(inspect('лэ '.repeat(1300)), null);
assert.equal(inspect(example.replace('на', 'на\u200b')), null);
assert.deepEqual(inspect('И ' + example.slice(2) + '.'), inspect(example));
assert.deepEqual(inspect(example.replace(' ', '    ')), inspect(example));
console.log(JSON.stringify(JSON.parse(readFileSync(0, 'utf8')).map(inspect)));
