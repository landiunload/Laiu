// Canonical regressions for the active inventory and auditory roots.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {activeInv, activeRoots, activeVs, inv, letters, suffix} from "./laiya_inventory.mjs";

const read = path => readFileSync(path, "utf8");
const lexicon = read("Lean/Laiu/Lexicon.lean");
const morphology = read("Lean/Laiu/Morphology.lean");
const voice = read("Lean/Laiu/Voice.lean");
const dictionary = read("Лексика.md");

const approved = ["би", "бис"];
const exclamations = ["кэс", "вэкта"];
const coarseNouns = ["савак", "тусар", "пэкат"];
const markedRoots = [...exclamations, ...coarseNouns];
const marked = [...markedRoots, ...coarseNouns.flatMap(w => [w + "ам", w + "ун"])];
const register = dictionary.split(/^## Обсценная лексика\s*$/mu)[1]?.split(/^## /mu)[0];
assert(register?.includes("[!warning]"));
assert.deepEqual([...register.matchAll(/^\| `([а-я]+)` \|/gmu)].map(m => m[1]), markedRoots);
assert.equal(activeRoots.length, 195);
assert.deepEqual(activeRoots.filter(w => marked.includes(w)), markedRoots);
assert.equal(activeVs.length, 32);
assert(approved.every(word => activeRoots.filter(root => root === word).length === 1));
assert(approved.every(word => activeVs.filter(verb => verb === word).length === 1));
assert(lexicon.includes('("би", "слышать, воспринимать звук")'));
assert(lexicon.includes('("бис", "слушать, намеренно уделять внимание звуку")'));
assert(morphology.includes('"пи", "би", "бис", "рис"'));
assert(voice.includes('| .hear => "би"'));
assert(voice.includes('| "би" => some .hear'));
assert(voice.includes('| .listen => "бис"'));
assert(voice.includes('| "бис" => some .listen'));
assert(dictionary.includes("| `би` | слышать, воспринимать звук |"));
assert(dictionary.includes("| `бис` | слушать, намеренно уделять внимание звуку |"));

const family = approved.flatMap(root => [root, ...suffix.flatMap(suffix => [root + suffix, root + suffix + "ам"])]);
assert.equal(family.length, 26);
assert.equal(new Set(family).size, family.length);
assert(family.every(word => !inv.includes(word)));
assert.equal(activeInv.length, 830);
assert(family.every(word => activeInv.includes(word)));

const nouns = ["бэ", "бэам", "бэлун", "мон", "монам", "монун"];
assert.deepEqual(new Set(activeInv), new Set([
  ...inv.filter(word => word !== "бэло"), ...family, ...nouns, "бу", ...marked
]));
assert(!activeRoots.includes("бэло"));
for (const word of ["бэ", "мон", "бу"]) assert(activeRoots.includes(word));

const sound = words => words.join("").replace(/(.)\1+/gu, "$1");
const devoice = words => words.map(word => word.replaceAll("б", "п"));
const hearing = ["и", "би", "а"];
const listening = ["и", "бис", "а"];
const seeing = ["и", "пи", "а"];
assert.notEqual(sound(hearing), sound(seeing));
assert.equal(sound(devoice(hearing)), sound(devoice(seeing)));
assert.notEqual(sound(hearing), sound(listening));
assert.equal(sound(listening.map(word => word.replace(/с(?=$)/u, ""))), sound(hearing));

const mergedPairs = [...letters].flatMap(source => [...letters]
  .filter(target => source < target && new Set(activeInv.map(word => word.replaceAll(source, target))).size < activeInv.length)
  .map(target => source + target));
assert.equal(mergedPairs.length, 102);
const safePairs = [...letters].flatMap(a => [...letters]
  .filter(b => a < b && !mergedPairs.includes(a + b)).map(b => a + b));
assert.deepEqual(safePairs.sort(), ["оп", "пу", "су"]);
for (const [source, target, left, right] of [
  ["б", "э", "бэ", "ээ"], ["б", "э", "бу", "эу"], ["б", "у", "бу", "уу"]
]) {
  assert(activeInv.includes(left) && activeInv.includes(right) && left !== right);
  assert.equal(left.replaceAll(source, target), right.replaceAll(source, target));
}

console.log(JSON.stringify({roots: activeRoots.length, verbs: activeVs.length, family,
  inventory: activeInv.length, mergingPairs: mergedPairs.length}));
