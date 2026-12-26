// Studio tool only. The learner's pages need the audio, never the TTS engine.
import { readFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";

export const sampleRate = 22_050;
const samples = ms => Math.round(sampleRate * ms / 1_000);
export const beat = samples(110);
export class PronunciationMismatch extends Error {}

export async function makeVoice(language = "pt", enginePath = process.env.LAIU_ESPEAK) {
  const name = "@echogarden/espeak-ng-emscripten";
  const source = enginePath ? pathToFileURL(enginePath).href : import.meta.resolve(name);
  const pkg = JSON.parse(await readFile(new URL("package.json", source), "utf8"));
  if (pkg.name !== name || pkg.version !== "0.3.5") throw Error("Нужен " + name + " 0.3.5");
  const { default: init } = await import(source);
  const engine = await init();
  const worker = new engine.eSpeakNGWorker();
  worker.set_voice(language);
  worker.set_rate(145);
  worker.set_pitch(53);
  worker.set_range(0);
  if (worker.get_samplerate() !== sampleRate) throw Error("Неверная частота дискретизации eSpeak");
  return worker;
}

const alphabet = "аэиоупбтквсмнрл";
// pt's bare "l" can merge its final event into the vowel. "l/" yields
// the same [l] with its own event and its own audible interval.
const codes = [..."aEioupbtkvsmn*", "l/"];
const phones = "aɛioupbtkvsmnɾl";
const vowel = c => "аэиоу".includes(c);

// Keep the pitch of all voiced sounds. Lay short overlapping windows along
// the vowel, aligning neighbouring cycles by normalised correlation. Only
// vowels are retimed. Both transitions at their edges remain in the output.
function align(input, output, start, overlap, expected, last) {
  const radius = samples(6);
  let best = expected, high = -Infinity;
  for (let offset = Math.max(0, expected - radius); offset <= Math.min(last, expected + radius); offset++) {
    let a = 0, b = 0, dot = 0;
    for (let i = 0; i < overlap; i += 4) {
      const x = output[start + i], y = input[offset + i];
      a += x * x;
      b += y * y;
      dot += x * y;
    }
    const score = dot / Math.sqrt(a * b + 1) - 0.02 * Math.abs(offset - expected) / radius;
    if (score > high) { high = score; best = offset; }
  }
  return best;
}

function retime(input, target) {
  const width = samples(22);
  if (input.length < width) throw new PronunciationMismatch("Слишком короткий звук");
  const out = new Int16Array(target);
  out.set(input.subarray(0, width));
  const hops = Math.ceil((target - width) / samples(11));
  let end = width;
  for (let h = 1; h <= hops; h++) {
    const start = Math.round((target - width) * h / hops);
    const overlap = end - start;
    const last = input.length - width;
    const offset = h === hops ? last : align(input, out, start, overlap, Math.round(h * last / hops), last);
    for (let i = 0; i < overlap; i++) {
      const a = i / (overlap - 1);
      out[start + i] = Math.round((1 - a) * out[start + i] + a * input[offset + i]);
    }
    out.set(input.subarray(offset + overlap, offset + width), end);
    end = start + width;
  }
  return out;
}

function renderClause(text, speaker, onPhone) {
  const symbols = text.match(/([аэиоу])\1*|./gu);
  const units = symbols.filter(s => s !== " ");
  const input = symbols.map((s, i) => {
    if (s === " ") return " ";
    // Keep distinct vowels in hiatus and both taps in e.g. бакэрри.
    const separate = i > 0 && ((vowel(symbols[i-1][0]) && vowel(s[0])) ||
      (symbols[i-1] === "р" && s === "р"));
    return (separate ? "|" : "") + codes[alphabet.indexOf(s[0])];
  }).join("");
  const chunks = [], events = [];
  // eSpeak otherwise stresses a lexical vowel automatically. Direct its
  // accent to a separate disposable syllable *after* a silent boundary.
  speaker.synthesize("[[" + input + " _ p'a]]", (pcm, batch) => {
    if (pcm.length) chunks.push(Buffer.copyBytesFrom(pcm));
    for (const e of batch) if (e.type === "phoneme") events.push(e);
  });
  const raw = Buffer.concat(chunks);
  const data = new Int16Array(raw.buffer, raw.byteOffset, raw.length / 2);
  const audible = events.filter(e => e.id);
  const expected = units.map(u => phones[alphabet.indexOf(u[0])]);
  const marker = events.indexOf(audible.at(-2));
  if (audible.length !== expected.length + 2 || audible.at(-2)?.id !== "p" || audible.at(-1)?.id !== "ˈa" ||
      events[marker - 1]?.id !== "" || expected.some((id, i) => id !== audible[i].id)) {
    throw new PronunciationMismatch("Звуки «" + text + "» — ожидались " + expected.join(" ") +
      ", получены " + audible.map(e => e.id).join(" "));
  }
  const pos = n => samples(events[n].audio_position);
  const cut = Math.floor((pos(marker - 1) + pos(marker)) / 2);
  const margin = samples(10);
  if (pos(marker - 1) + margin > cut || cut + margin > pos(marker) || pos(marker) > data.length ||
      data.subarray(cut - margin, cut + margin).some(Boolean)) {
    throw new PronunciationMismatch("Не удалось отделить окончание «" + text + "»");
  }
  const parts = [];
  let previous = 0, index = 0;
  for (let i = 0; i < marker - 1; i++) {
    if (!events[i].id) continue;
    const unit = units[index++];
    let left = pos(i), right = pos(i + 1);
    if (left < previous || right <= left || right > cut) throw new PronunciationMismatch("Границы «" + text + "»");
    if (!vowel(unit[0])) {
      const consonant = data.subarray(left, right);
      if (!consonant.some(Boolean)) throw new PronunciationMismatch("Пустая согласная «" + text + "»");
      onPhone?.(unit, events[i].id, consonant);
      continue;
    }
    // Stop closures can be included in the preceding vowel's event.
    // Leave those gaps intact, outside the interval whose length we set.
    let peak = 0;
    for (let j = left; j < right; j++) peak = Math.max(peak, Math.abs(data[j]));
    if (!peak) throw new PronunciationMismatch("Пустая гласная «" + text + "»");
    while (Math.abs(data[left]) < peak * 0.02) left++;
    while (Math.abs(data[right - 1]) < peak * 0.02) right--;
    const rendered = retime(data.subarray(left, right), unit.length * beat);
    onPhone?.(unit, events[i].id, rendered);
    parts.push(raw.subarray(previous * 2, left * 2), Buffer.from(rendered.buffer));
    previous = right;
  }
  parts.push(raw.subarray(previous * 2, cut * 2));
  return Buffer.concat(parts);
}

export function synthesize(text, speaker, onPhone) {
  const line = text.toLowerCase().trim().replace(/\s+/gu, " ");
  if (!/[аэиоупбтквсмнрл]/u.test(line) || /[^аэиоупбтквсмнрл ,.?!]/u.test(line)) {
    throw new PronunciationMismatch("Проверьте запись Laiu «" + text + "»");
  }
  const parts = [];
  for (const [, clause, pause] of line.matchAll(/([аэиоупбтквсмнрл ]+)([,.?!]*)/gu)) {
    if (!clause.trim()) continue;
    parts.push(renderClause(clause.trim(), speaker, onPhone));
    if (pause) parts.push(Buffer.alloc(samples(pause === "," ? 110 : 230) * 2));
  }
  return Buffer.concat(parts);
}

export function wave(pcm) {
  const header = Buffer.alloc(44);
  header.write("RIFF", 0);
  header.writeUInt32LE(36 + pcm.length, 4);
  header.write("WAVEfmt ", 8);
  header.writeUInt32LE(16, 16);
  header.writeUInt16LE(1, 20);
  header.writeUInt16LE(1, 22);
  header.writeUInt32LE(sampleRate, 24);
  header.writeUInt32LE(sampleRate * 2, 28);
  header.writeUInt16LE(2, 32);
  header.writeUInt16LE(16, 34);
  header.write("data", 36);
  header.writeUInt32LE(pcm.length, 40);
  return Buffer.concat([header, pcm]);
}
