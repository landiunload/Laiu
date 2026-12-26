// Batch bridge to the shipping browser parser. No grammar or expected rows here.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/short_seams.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_short.js');

const parse = window.inputShort.prepare(window.LAIU.words);
const check = window.inputCheck.prepare(window.LAIU.words, window.inputTrials);

function inspect(text) {
  const tokens = check(text);
  const got = parse(tokens);
  if (got === undefined) return null;
  assert.ok(Array.isArray(got.full) && got.full.every(w => typeof w === 'string' && w), text);
  assert.ok(Number.isInteger(got.index) && tokens[got.index]?.word, text);
  // Expanding a single contraction must not offer another expansion.
  const full = got.full.join(' ');
  assert.equal(parse(check(full)), undefined, text);
  const proposals = parse.suggestions(check(full));
  const words = tokens.filter(t => t.word).map(t => t.word);
  const back = proposals.filter(p => p.short.join(' ') === words.join(' '));
  assert.equal(back.length, 1, text);
  assert.equal(back[0].family, got.family);
  assert.equal(back[0].kind, got.kind);
  const beats = s => [...s].filter(letter => 'аэиоу'.includes(letter)).length;
  assert.equal(back[0].saved, beats(full) - beats(text), text);
  for (const p of proposals) assert.deepEqual(parse(check(p.short.join(' '))).full, got.full);
  return [got.family, got.kind, full];
}

const texts = JSON.parse(readFileSync(0, 'utf8'));
console.log(JSON.stringify(texts.map(inspect)));
