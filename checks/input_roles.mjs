// Project the public role buttons back onto the original tokens. Do not feed
// expected roles, glossary answers or the Lean output into the browser parser.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_roles.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock, window.inputTrials);
const read = window.inputRoles.prepare(stock);
function inspect(text) {
  const tokens = check(text);
  const result = read(tokens);
  if (result === undefined) return null;
  assert.equal(result.kind, 'statement');
  assert.ok(result.notes.length && result.notes.every(x => typeof x === 'string' && x.length));
  const roles = {};
  let next = 0;
  for (const [label, start, end] of result.parts) {
    assert.equal(start, next, text);
    assert.ok(Number.isInteger(end) && end >= start && end < tokens.length, text);
    assert.ok(label && !Object.hasOwn(roles, label), text);
    const raw = text.slice(tokens[start].start, tokens[end].end);
    const words = tokens.slice(start,end+1).map(t => t.word);
    assert.deepEqual(raw.toLowerCase().split(/\s+/u), words, text);
    roles[label] = words.map(w => stock[w].alias || w).join(' ');
    next = end+1;
  }
  assert.equal(next, tokens.length - Number(tokens.at(-1)?.raw === '.'), text);
  return [roles, result.notes];
}
console.log(JSON.stringify(JSON.parse(readFileSync(0,'utf8')).map(inspect)));
