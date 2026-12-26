// LAIU_ESPEAK can point at espeak-ng.js outside the repository.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { beat, makeVoice, PronunciationMismatch, sampleRate, synthesize, wave } from "./speech.mjs";

const speaker = await makeVoice();
const ms = n => sampleRate * n / 1000;
const pcm16 = b => new Int16Array(b.buffer, b.byteOffset, b.length / 2);
const rms = a => Math.sqrt(a.reduce((sum, v) => sum + v * v, 0) / a.length);
const interval = Math.round(ms(5));
function duration(samples, beforeStop = false) {
  // Independent of the renderer's event times. Find active 5 ms windows.
  let start, end;
  for (let i = 0; i + interval <= samples.length; i += interval) {
    if (rms(samples.subarray(i, i + interval)) > 250) {
      start ??= i;
      end = i + interval;
    } else if (beforeStop && end && i - end >= ms(15)) break;
  }
  assert(end > start);
  return end - start;
}
const ipa = new Map(Array.from("аэиоупбтквсмнрл", (letter, i) => [letter, "aɛioupbtkvsmnɾl"[i]]));
const vowels = "аэиоу";
let count = 0;
function render(text) {
  const phones = [];
  const pcm = synthesize(text, speaker, (unit, id, samples) => {
    assert.equal(id, ipa.get(unit[0]), text);
    assert(samples.length && rms(samples) > 10, text);
    if (vowels.includes(unit[0])) {
      assert.equal(samples.length, beat * unit.length);
      for (let i = 0; i + 3 * interval <= samples.length; i += interval) {
        assert(rms(samples.subarray(i, i + 3 * interval)) > 100, text);
      }
    }
    phones.push(unit);
  });
  assert.deepEqual(phones, text.toLowerCase().match(/([аэиоу])\1*|[пбтквсмнрл]/gu), text);
  assert(!pcm.subarray(-2 * Math.floor(ms(10))).some(Boolean), text);
  count++;
  return pcm16(pcm);
}
// Compare the first and last half-beat of each vowel pair to isolated
// vowels by their spectral envelopes. No event labels or times are used.
function spectrum(samples) {
  const bands = [];
  for (let base = 0; base < 3600; base += 240) {
    let energy = 0;
    for (let hz = base + 45; hz < base + 240; hz += 40) {
      let re = 0, im = 0;
      for (let i = 0; i < samples.length; i++) {
        const x = samples[i] * (.5 - .5 * Math.cos(2 * Math.PI * i / samples.length));
        const phase = 2 * Math.PI * hz * i / sampleRate;
        re += x * Math.cos(phase);
        im += x * Math.sin(phase);
      }
      energy += re * re + im * im;
    }
    bands.push(Math.sqrt(energy));
  }
  const norm = Math.hypot(...bands);
  return bands.map(v => v / norm);
}
function boundaryVowels(samples) {
  const left = samples.findIndex(x => Math.abs(x) > 200);
  const right = samples.findLastIndex(x => Math.abs(x) > 200);
  const q = Math.round(beat / 4);
  return [spectrum(samples.subarray(left + q, left + 3*q)),
          spectrum(samples.subarray(right - 3*q, right - q))];
}
const refs = Array.from(vowels, v => boundaryVowels(render(v))[0]);
function closestVowel(bands) {
  const scores = refs.map(ref => ref.reduce((sum, v, i) => sum + v * bands[i], 0));
  return vowels[scores.indexOf(Math.max(...scores))];
}
for (const vowel of vowels) {
  const lengths = [1, 2, 3].map(n => duration(render(vowel.repeat(n))));
  for (let i = 0; i < lengths.length; i++) {
    assert(Math.abs(lengths[i] - (i + 1) * beat) <= 2 * interval, vowel);
    assert(Math.abs(lengths[i] / lengths[0] - (i + 1)) < .12, vowel);
  }
  for (const other of vowels) {
    if (other === vowel) continue;
    const pair = render(vowel + other);
    const span = duration(pair);
    assert(span > ms(200) && span < ms(320), vowel + other);
    assert.equal(boundaryVowels(pair).map(closestVowel).join(""), vowel + other);
  }
}
for (const n of [1, 2, 3]) {
  const t = "и".repeat(n) + " ки";
  assert(Math.abs(duration(render(t), true) - n * beat) < ms(10), t);
}
for (const t of ["иииу", "тиа", "боа", "киив", "ар ри", "бакэрри", "мэли, и ли ки.", "тэв", "мил"]) render(t);
const atlas = await readFile(new URL("../Атлас/data.js", import.meta.url), "utf8");
const words = Object.keys(JSON.parse(atlas.trim().slice("window.LAIU = ".length, -1)).words);
assert.equal(words.length, 830);
for (const word of words) render(word);
for (const invalid of ["hello", "мёд", "аˈа", "<speak>", "", "и + ки", "???"]) {
  assert.throws(() => synthesize(invalid, speaker), PronunciationMismatch);
}
// Verify that the disposable syllable falls outside the generated WAV.
// Supplying a stress mark or audible tail at the cut must fail closed.
function fake(id, bleed) {
  return {synthesize(input, accept) {
    const pcm = new Int16Array(sampleRate);
    pcm.fill(1500, 0, Math.round(ms(110)));
    pcm.fill(3100, Math.round(ms(bleed ? 145 : 190)));
    accept(pcm, [id, "", "p", "ˈa"].map((id, i) => ({
      type: "phoneme", id, audio_position: [0, 110, 190, 225][i],
    })));
  }};
}
for (const id of ["ˈi", "ˌi", "iː", "ɪ"]) {
  assert.throws(() => synthesize("и", fake(id, false)), PronunciationMismatch);
}
assert.throws(() => synthesize("и", fake("i", true)), PronunciationMismatch);
const clean = synthesize("и", fake("i", false));
assert(!pcm16(clean).includes(3100));
assert(pcm16(clean).includes(1500));
const wav = wave(clean);
assert.equal(wav.readUInt32LE(24), sampleRate);
assert.equal(wav.readUInt32LE(40), clean.length);
assert.deepEqual(wav.subarray(44), clean);
console.log("Laiu ·", count, "stimuli · audible intervals, 1/2/3 beats, hiatus, consonants and silent cuts");
