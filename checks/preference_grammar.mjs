// Offline adapter of the actual optional browser fragment; no new grammar.
import {readFileSync} from 'node:fs';
globalThis.window = {};
await import('../Атлас/data.js');
await import('../Письмо/input_trials.js');
await import('../Письмо/input_check.js');
await import('../Письмо/input_syntax.js');
const {words} = window.LAIU;
const check = window.inputCheck.prepare(words, window.inputTrials);
const inspect = window.inputSyntax.prepare(words);
const word = t => t?.word ?? null;
function clause(row) {
  if (!row) return null;
  return {who:word(row.who), negative:word(row.negative), verb:word(row.verb),
    time:word(row.time), question:word(row.question), mark:word(row.mark),
    object:word(row.object), role:row.role ? [row.role.kind,word(row.role.value),word(row.role.owner)] : null,
    ...(row.quantity ? {quantity:word(row.quantity), objectNegative:word(row.objectNegative),
                        coverage:row.coverage, replyCoverage:row.replyCoverage ?? null} : {}),
    ...Object.fromEntries(['moment','phase','continuing','result','again','property','quality',
      'pace','counted','link','owner','holder','ask','directive'].map(key => [key, word(row[key])])),
    restrictor:row.restrictor?.words.map(word) ?? null, focus:row.focus?.target ?? null,
    relative:!!row.relative, shared:!!row.shared};
}
const phrases = JSON.parse(readFileSync(0,'utf8'));
console.log(JSON.stringify(phrases.map(text => {
  const result = inspect(check(text));
  return result.status === 'ok'
    ? {status:'ok', signature:{kind:result.kind, main:clause(result.main), child:clause(result.child),
         complete:result.complete ?? null, preface:word(result.preface), answer:word(result.answer),
         courtesy:word(result.courtesy), address:word(result.address),
         gap:result.gap ?? null, ask:word(result.ask)}}
    : {status:result.status};
})));
