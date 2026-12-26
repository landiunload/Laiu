// Run the actual offline tokeniser and reader, without the page or a network.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_numbers.js');

const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock, window.inputTrials);
const read = window.inputNumbers.prepare(stock);

function inspect(text) {
  const tokens = check(text);
  for (const token of tokens) Object.freeze(token);
  const result = read(Object.freeze(tokens));
  if (result === undefined) return null;
  assert.ok(['group','statement'].includes(result.kind), text);
  assert.ok(result.notes.every(n => typeof n === 'string' && n.length), text);
  let position = 0;
  for (const [label, start, end] of result.parts) {
    assert.ok(typeof label === 'string' && label.length, text);
    assert.equal(start, position, text);
    assert.ok(Number.isInteger(end) && end >= start && end < tokens.length, text);
    assert.ok(tokens.slice(start, end+1).every(t => t.word && !t.error && t.source === 'Атлас'), text);
    position = end + 1;
  }
  assert.ok(position > 0, text);
  assert.equal(position, tokens.length - Number(tokens.at(-1)?.raw === '.'), text);
  return result;
}

// Long valid and malformed inputs must leave the next parse intact.
const longest = 'кати' + ' па нэ'.repeat(682);
assert.equal(longest.length, 4096);
assert.equal(inspect(longest).parts[0][0], 'Количество · 1' + '0'.repeat(7 * 682));
assert.throws(() => check(longest + '.'), /4096/);
assert.equal(inspect('па '.repeat(1365)), null);
assert.equal(inspect('вим си '.repeat(500)), null);
assert.equal(inspect('кити\u200b ти'), null);
assert.equal(inspect('кити   ви  тив.').parts.at(-1)[1], 2);
assert.equal(inspect('Кити ти.').kind, 'group');
assert.equal(inspect('и ки.'), null);

const texts = JSON.parse(readFileSync(0, 'utf8'));
console.log(JSON.stringify(texts.map(inspect)));
