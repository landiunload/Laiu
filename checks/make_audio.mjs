// Rebuild with @echogarden/espeak-ng-emscripten 0.3.5.
// Pass the absolute path to espeak-ng.js if installed outside the repository.
import { createHash } from "node:crypto";
import { deepStrictEqual } from "node:assert";
import { constants } from "node:fs";
import { copyFile, mkdir, readFile, writeFile } from "node:fs/promises";
import { resolve, sep } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { makeVoice, sampleRate, synthesize, wave } from "./speech.mjs";

const output = new URL("../Звучание/", import.meta.url);
const notes = (await readFile(new URL("../Фонология.md", import.meta.url), "utf8")).replaceAll("\r\n", "\n");
const clips = [...notes.matchAll(/!\[\[Звучание\/([^\]\n]+\.wav)\]\]\n((?:> \*\*`[^`\n]+`\*\*[^\n]*\n)+)/gu)];
if (clips.length === 0) throw new Error("В фонологии нет размеченных аудиопримеров");
const transcriptLines = (transcript) => [...transcript.matchAll(/\*\*`([^`]+)`\*\*/gu)].map((match) => match[1]);
const numbered = (rows) => rows.map((phrases, index) => ({
  id: String(index + 1).padStart(2, "0"), phrases,
}));
const pairs = numbered([...notes.matchAll(/^\| `([^`\n]+)` \| `([^`\n]+)` \| (?:сохраняется|теряется) \|$/gmu)]
  .map(([, first, second]) => [first, second]));
const ratingSection = notes.split("\n### Оценка звучания\n")[1]?.split("\n> [!note]", 1)[0] ?? "";
const preference = [...ratingSection.matchAll(/^\| ([a-z]+) \| ([^|\n]+) \| `([^`\n]+)` \| `([^`\n]+)` \|$/gmu)]
  .map(([, id, title, first, second]) => ({ id, title, phrases: [first, second] }));
if (pairs.length === 0 || preference.length === 0) throw new Error("В фонологии недостаёт пар для пробы");
if (new Set(preference.map(({ id }) => id)).size !== preference.length ||
    preference.some(({ phrases }) => phrases[0] === phrases[1])) {
  throw new Error("У каждой пары для оценки должен быть свой код и две разные фразы");
}
const adverbs = (await readFile(new URL("../Наречия.md", import.meta.url), "utf8")).replaceAll("\r\n", "\n");
const timingSection = adverbs.split("\n### Близкое время в начале и в конце\n")[1]?.split("\n#", 1)[0] ?? "";
const timingRows = [...timingSection.matchAll(/^\| `([^`\n]+)` \| `([^`\n]+)` \| `([^`\n]+)` \|$/gmu)];
const timingLabels = [["soon", "Скоро"], ["recent", "Недавно"]];
if (timingRows.length !== timingLabels.length) throw new Error("Нужны две тройки для пробы времени");
const timingPairs = numbered(timingRows.flatMap(([, bare, final, initial]) => [[bare, final], [bare, initial]]));
const timingPreference = timingRows.map(([, , final, initial], index) => {
  const [id, title] = timingLabels[index];
  return { id, title, phrases: [final, initial] };
});
const general = { file: "practices.js", global: "laiuListening", pairs, preference };
const timing = { file: "timing.js", global: "laiuTiming", study: "time", pairs: timingPairs, preference: timingPreference };
const voices = (await readFile(new URL("../Залоги.md", import.meta.url), "utf8")).replaceAll("\r\n", "\n");
const loveSection = voices.split("\n### Люблю или любил\n")[1]?.split("\n#", 1)[0] ?? "";
const loveRows = [...loveSection.matchAll(/^\| `([^`\n]+)` \| `([^`\n]+)` \| `([^`\n]+)` \| `([^`\n]+)` \|$/gmu)];
if (loveRows.length !== 1 || new Set(loveRows[0].slice(1)).size !== 4) {
  throw new Error("Нужны четыре разные реплики для пробы «Люблю и любил»");
}
const [, present, past, markedPresent, markedPast] = loveRows[0];
const love = {
  file: "love.js", global: "laiuLove", study: "love",
  pairs: numbered([[present, past], [markedPresent, markedPast]]),
  preference: [
    { id: "present", title: "Люблю", phrases: [present, markedPresent] },
    { id: "past", title: "Любил", phrases: [past, markedPast] },
  ],
};
function meaningStudy(config, recognitionHeading, ratingHeading) {
  const recognition = notes.split(`\n### ${recognitionHeading}\n`)[1]?.split("\n#", 1)[0] ?? "";
  const pairs = [...recognition.matchAll(
    /^\| `([^`\n]+)` \| ([^|\n]+) \| `([^`\n]+)` \| ([^|\n]+) \| (?:сохраняется|теряется) \|$/gmu,
  )].map(([, first, firstMeaning, second, secondMeaning], index) => ({
    id: String(index + 1).padStart(2, "0"), phrases: [first, second], meanings: [firstMeaning, secondMeaning],
  }));
  const ratings = notes.split(`\n### ${ratingHeading}\n`)[1]?.split("\n#", 1)[0] ?? "";
  const preference = [...ratings.matchAll(
    /^\| ([a-z]+) \| ([^|\n]+) \| `([^`\n]+)` \| `([^`\n]+)` \|$/gmu,
  )].map(([, id, title, first, second]) => ({ id, title, phrases: [first, second] }));
  if (!pairs.length || !preference.length) throw new Error(`В пробе ${config.study} нужны пары фраз`);
  return { ...config, pairs, preference };
}
const dialogue = meaningStudy(
  { file: "dialogue.js", global: "laiuDialogue", study: "dialogue" },
  "Разборчивость реплик", "Мягкость разговорных реплик",
);
const invitation = meaningStudy(
  { file: "invitation.js", global: "laiuInvitation", study: "invitation" },
  "Разборчивость приглашений", "Мягкость приглашений",
);
const conditions = meaningStudy(
  { file: "conditions.js", global: "laiuConditions", study: "conditions" },
  "Разборчивость условий", "Мягкость условий",
);
const modalTime = meaningStudy(
  { file: "modal-time.js", global: "laiuModalTime", study: "modal-time" },
  "Разборчивость времени в условиях", "Мягкость условий со временем",
);
const groupTime = meaningStudy(
  { file: "group-time.js", global: "laiuGroupTime", study: "group-time" },
  "Разборчивость общего времени", "Мягкость общего времени",
);
const quantifiers = meaningStudy(
  { file: "quantifiers.js", global: "laiuQuantifiers", study: "quantifiers", recordingOnly: true },
  "Разборчивость кванторов", "Мягкость кванторов",
);
const affection = meaningStudy(
  {
    file: "affection.js", global: "laiuAffection", study: "affection", recordingOnly: true,
    primaryRating: "Милота",
    studyNote: "«Нулан» и «нумун» — не слова Laiu, а звуковые контроли для гласной и связующего согласного.",
    controlForms: ["нулан", "нумун"],
  },
  "Распознавание ласковых обращений после знакомства", "Милота ласковых обращений",
);
const warm = meaningStudy(
  {
    file: "warm.js", global: "laiuWarm", study: "warm", recordingOnly: true,
    primaryRating: "Милота",
    studyNote: "Слушайте обе роли. Выбирайте смысл ответа второго человека. Варианты просьбы об объятии пробные.",
  },
  "Разборчивость тёплых ответов", "Милота тёплых ответов",
);
const echo = meaningStudy(
  {
    file: "echo.js", global: "laiuEcho", study: "echo", recordingOnly: true,
    primaryRating: "Милота",
    studyNote: "Слушайте обе роли. Выбирайте смысл ответа второго человека, включая обращение, если варианты отличаются им. Здесь есть пробные сокращения.",
  },
  "Разборчивость ответов на признание", "Милота ответов на признание",
);
const comfort = meaningStudy(
  {
    file: "comfort.js", global: "laiuComfort", study: "comfort", recordingOnly: true,
    primaryRating: "Милота",
    studyNote: "Слушайте вопрос и ответ вместе. Выберите, что разрешили или запретили. В этой пробе есть экспериментальные слова.",
  },
  "Разборчивость ответов на просьбу", "Милота ответов на просьбу",
);
function trainingRows(heading) {
  const intro = notes.split(`\n### ${heading}\n`)[1]?.split("\n#", 1)[0] ?? "";
  return [...intro.matchAll(/^\| `([^`\n]+)` \| ([^|\n]+) \|$/gmu)]
    .map(([, phrase, meaning]) => ({phrase, meaning}));
}
const desire = meaningStudy(
  {
    file: "desire.js", global: "laiuDesire", study: "desire", recordingOnly: true,
    primaryRating: "Милота",
    studyNote: "Вам предлагают включить запись. Что спрашивает собеседник?",
    training: trainingRows("Знакомство с голосом"),
  },
  "Разборчивость вопросов о голосе", "Милота вопросов о голосе",
);
const locations = meaningStudy(
  {
    file: "locations.js", global: "laiuLocations", study: "locations", recordingOnly: true,
    primaryRating: "Милота",
    studyNote: "Представьте, что вы спросили «Где камень?». Слушайте ответ и выбирайте место.",
    training: trainingRows("Знакомство с местом"),
  },
  "Разборчивость ответов о месте", "Милота ответов о месте",
);
const shortStudies = new Map([
  ["--desire", desire],
  ["--locations", locations],
  ["--comfort", comfort],
  ["--echo", echo],
  ["--warm", warm],
  ["--time", timing], ["--love", love], ["--dialogue", dialogue], ["--invitation", invitation],
  ["--conditions", conditions], ["--modal-time", modalTime], ["--group-time", groupTime],
  ["--quantifiers", quantifiers], ["--affection", affection],
]);

function recordingFiles(trial) {
  const recordings = new Map();
  trial.training?.forEach(({phrase}, i) => recordings.set(phrase, `intro-${i+1}.wav`));
  for (const { id, phrases } of [
    ...trial.pairs.map(pair => ({ ...pair, id: `pair-${pair.id}` })),
    ...trial.preference,
  ]) {
    phrases.forEach((phrase, side) => {
      if (!recordings.has(phrase)) recordings.set(phrase, `${id}-${"ab"[side]}.wav`);
    });
  }
  return recordings;
}

const shortStudy = shortStudies.get(process.argv[2]);
const [mode, folder] = process.argv.slice(shortStudy ? 3 : 2);
const selected = shortStudy ?? general;
if (mode === "--list") {
  for (const [phrase, file] of recordingFiles(selected)) console.log(`${file}\t${phrase}`);
  process.exit(0);
}
const isHuman = mode === "--recordings";
let destination = output;
const check = mode === "--check";
const enginePath = check ? folder : mode;
const queue = [];
async function stage(url, payload) {
  const bytes = Buffer.from(payload);
  if (check) {
    const current = url.pathname.endsWith(".js")
      ? Buffer.from((await readFile(url, "utf8")).replaceAll("\r\n", "\n")) : await readFile(url);
    if (!current.equals(bytes)) throw Error("Нужно обновить " + fileURLToPath(url));
  } else {
    queue.push([url, bytes]);
  }
}
if (isHuman) {
  if (!folder) throw new Error("Укажите отдельную папку со сделанными WAV-записями");
  destination = pathToFileURL(resolve(folder) + sep);
  if (resolve(fileURLToPath(destination)).toLowerCase() === resolve(fileURLToPath(output)).toLowerCase()) {
    throw new Error("Выберите отдельную папку для живых записей, чтобы сохранить публичные материалы пробы");
  }
}

function synthesizeExample(lines, speaker) {
  return Buffer.concat(lines.flatMap((line, index) => {
    const speech = synthesize(line, speaker);
    return index === 0 ? [speech] : [Buffer.alloc(sampleRate), speech];
  }));
}

async function writeExamples(examples) {
  const voice = await makeVoice("pt", enginePath);
  for (const [, filename, transcript] of examples) {
    const pcm = synthesizeExample(transcriptLines(transcript), voice);
    await stage(new URL(encodeURIComponent(filename), output), wave(pcm));
    console.log(`${filename}: ${(pcm.length / (2 * sampleRate)).toFixed(2)} с`);
  }
}

async function writeTrial({
  file, global, study, pairs, preference, recordingOnly,
  primaryRating, studyNote, controlForms, training,
}) {
  const metadata = {
    ...(training === undefined ? {} : { training }),
    ...(primaryRating === undefined ? {} : { primaryRating }),
    ...(studyNote === undefined ? {} : { studyNote }),
    ...(controlForms === undefined ? {} : { controlForms }),
  };
  if (recordingOnly && !isHuman) {
    const data = { study, ...metadata, pairs, preference };
    const url = new URL(file, destination);
    const prefix = `window.${global} = `;
    if (check) {
      // Hand-prepared recording sheets may use indentation. Keep it untouched.
      const current = (await readFile(url, "utf8")).trim();
      if (!current.startsWith(prefix) || !current.endsWith(";")) throw Error(file);
      deepStrictEqual(JSON.parse(current.slice(prefix.length, -1)), data, file);
    } else await stage(url, prefix + JSON.stringify(data) + ";\n");
    console.log(`${file}: пар — ${pairs.length}, реплик для записи — ${recordingFiles(data).size}.`);
    return;
  }
  // A fresh worker per study keeps the samples stable across partial builds.
  const voice = isHuman ? null : await makeVoice("pt", enginePath);
  const recordings = recordingFiles({ training, pairs, preference });
  const audio = {};
  const fingerprint = createHash("sha256");
  for (const [phrase, filename] of recordings) {
    const wav = isHuman ? await readFile(new URL(filename, destination)) : wave(synthesize(phrase, voice));
    if (wav.length <= 44 || wav.toString("ascii", 0, 4) !== "RIFF" || wav.toString("ascii", 8, 12) !== "WAVE") {
      throw new Error(`Нужна непустая WAV-запись: ${filename}`);
    }
    fingerprint.update(phrase).update(wav);
    audio[phrase] = `data:audio/wav;base64,${wav.toString("base64")}`;
  }
  const data = {
    source: isHuman ? "human" : "synthetic", audioSet: fingerprint.digest("hex"),
    study, ...metadata, pairs, preference, audio,
  };
  await stage(new URL(file, destination), `window.${global} = ${JSON.stringify(data)};\n`);
  console.log(`${file}: пар — ${pairs.length}, записей — ${recordings.size}.`);
}

await writeTrial(selected);
if (!isHuman && !shortStudy) {
  await writeExamples(clips);
  for (const trial of shortStudies.values()) {
    // Voice-only studies carry no synthesis. Do not rewrite their metadata.
    if (!trial.recordingOnly || check) await writeTrial(trial);
  }
}
// Nothing is replaced until every requested clip has passed validation.
if (!isHuman && !check) await mkdir(output, { recursive: true });
for (const [url, bytes] of queue) await writeFile(url, bytes);
if (isHuman) {
  await Promise.all(["Проба.html", "recording.js"].map(file =>
    copyFile(new URL(file, output), new URL(file, destination))));
  for (const other of [general, ...shortStudies.values()]) {
    if (other === selected) continue;
    try {
      await copyFile(new URL(other.file, output), new URL(other.file, destination), constants.COPYFILE_EXCL);
    } catch (error) {
      if (error.code !== "EEXIST") throw error;
    }
  }
}
