// Finite countermodels from the first lab. No default semantics for an
// unspecified object is assumed by the grammar.
import assert from 'node:assert/strict';

const people = [0, 1, 2];
const count = (n, test) => Array.from({length: 2 ** n}, (_, mask) =>
  test(i => Boolean(mask & (1 << i)))).filter(Boolean).length;

assert.equal(count(3, p => people.some(p) !== p(0)), 3);
assert.equal(count(3, p => !people.some(p) !== people.some(i => !p(i))), 6);
assert.equal(count(3, p => !p(0) !== !people.some(p)), 3);

const edges = people.flatMap(x => people.filter(y => x !== y).map(y => [x, y]));
const models = test => count(edges.length, bit =>
  test((x, y) => x !== y && bit(edges.findIndex(([a,b]) => a === x && b === y))));
assert.equal(models(r => edges.every(([x,y]) => r(x,y))), 1);
assert.equal(models(r => people.every(x =>
  people.some(y => r(x,y)) && people.some(y => r(y,x)))), 18);
assert.equal(models(r => people.every(x =>
  people.some(y => r(x,y) && r(y,x)))), 10);
