// Compare loss of word boundaries with loss of length. These are sound
// profiles, not an instruction to pronounce a marker before each object.
import assert from 'node:assert/strict';

const join = s => s.replaceAll(" ", "");
const collapse = s => join(s).replace(/(.)\1+/gu, "$1");
for (const [left, right, marked, exact] of [
  ["и мил о", "и мил ло о", "и мил ло ас о", false],
  ["у пи лу у ин тив", "у пи лу и ин тив", "у пи лу ас и ин тив", false],
  ["а ми пиур эм", "а ми пи ур эм", "а ми пи ас ур эм", true],
  ["и пи ам ир", "и пи иам ир", "и пи ас иам ир", false]
]) {
  assert.equal(join(left) === join(right), exact);
  assert.equal(collapse(left), collapse(right));
  assert.notEqual(collapse(left), collapse(marked));
}
