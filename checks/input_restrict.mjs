// Observe the displayed token spans and compare the ordinary parser separately.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_syntax.js');
await import('../Письмо/input_dialogue.js');
await import('../Письмо/input_restrict.js');
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock, window.inputTrials);
const ordinary = window.inputSyntax.prepare(stock);
const dialogue = window.inputDialogue.prepare(stock, ordinary);
const read = window.inputRestrict.prepare(stock);

function inspect(text) {
  const tokens = check(text);
  const result = read(tokens);
  if (result === undefined) return null;
  assert.equal(result.kind, 'statement');
  for (const single of [false,true]) {
    assert.notEqual(ordinary(tokens, single).status, 'ok', text);
    assert.notEqual(dialogue(tokens, single, true).status, 'ok', text);
  }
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
  assert.equal(roles['Глагол речи'], 'мит');
  assert.equal(roles['Начало сообщения'], 'тэ');
  assert.equal(roles['Передача'], 'му');
  assert.equal(roles['Конец сообщения'], 'эт');
  const inside = roles['Только получатель'] === 'бу';
  assert.notEqual(inside, roles['Только сообщение'] === 'бу');
  assert.match(result.notes[0], inside ? /перед «эт» ограничивает получателя/ : /после «эт» ограничивает сообщение/);
  assert.match(result.notes[1], /пересказ.*не подтверждает передачу/);
  const [to, name] = roles['Кому'].split(' ');
  assert.equal(to, 'куа');
  return [roles['Кто говорит'], roles['Время речи'], roles['Кто даёт'],
    roles['Время передачи'], roles['Что дают'], name, inside ? 'recipient' : 'message'].join('|');
}
console.log(JSON.stringify(JSON.parse(readFileSync(0,'utf8')).map(inspect)));
