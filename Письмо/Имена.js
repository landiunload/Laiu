"use strict";

const notes = {
  j: ["й y", "Короткий «й», как в начале слова «йога»."],
  w: ["у w", "Округли губы как для «у» и сразу перейди к следующей гласной."],
  d: ["д", "Поставь язык как для «т» и добавь голос."],
  ɡ: ["г g", "Поставь язык как для «к» и добавь голос."],
  z: ["з", "Произнеси «с» с голосом."],
  f: ["ф", "Пропусти воздух между нижней губой и верхними зубами."],
  h: ["h придыхание английское х", "Мягко выдохни перед гласной. Язык уже готов к гласной."],
  x: ["х", "Приподними заднюю часть языка к мягкому нёбу и пропусти воздух через щель."],
  ɣ: ["звонкое х", "Произнеси [x] с голосом."],
  ɸ: ["японское ф двугубное", "Слегка сблизь обе губы и выдыхай сквозь щель между ними."],
  β: ["б двугубное звонкое", "Слегка сблизь обе губы, оставь щель и добавь голос."],
  ʃ: ["ш sh", "Уведи кончик языка чуть дальше, чем для «с», и округли губы. Это частый ориентир для английского sh."],
  ʒ: ["ж zh", "Сохрани положение языка как для [ʃ] и добавь голос."],
  ɕ: ["мягкое ш", "Подними середину языка к твёрдому нёбу и пропусти воздух через щель. Кончик языка держи низко."],
  ʑ: ["мягкое ж", "Сохрани положение языка как для [ɕ] и добавь голос."],
  ʂ: ["твёрдое ш ретрофлекс", "Подними кончик языка к нёбу за бугорком позади верхних зубов. Оставь щель для воздуха."],
  ʐ: ["твёрдое ж ретрофлекс", "Произнеси [ʂ] с голосом."],
  ʈ: ["твёрдое т ретрофлекс", "Подними кончик языка к нёбу за бугорком позади верхних зубов, на мгновение перекрой и выпусти воздух."],
  ɖ: ["твёрдое д ретрофлекс", "Произнеси [ʈ] с голосом."],
  ɻ: ["р ретрофлекс", "Загни кончик языка вверх и назад, оставив щель у нёба."],
  θ: ["th межзубное", "Слегка высунь кончик языка между зубами и пропусти воздух через щель."],
  ð: ["th межзубное звонкое", "Слегка высунь кончик языка между зубами, пропусти воздух через щель и добавь голос."],
  "t͡ʃ": ["ч ch", "Сразу выпусти «т» в [ʃ]. Дуга связывает их в одну согласную."],
  "d͡ʒ": ["дж j", "Выпусти звонкое «д» в [ʒ] одним движением."],
  "t͡s": ["ц ts", "Выпусти «т» в «с» одним движением."],
  "d͡z": ["дз dz", "Выпусти звонкое «д» в «з» одним движением."],
  "t͡ɕ": ["ч chi", "Подними середину языка к нёбу и выпусти смычку в [ɕ] одним движением."],
  "d͡ʑ": ["мягкое дж ji", "Подними середину языка к нёбу и выпусти звонкую смычку в [ʑ]."],
  "ʈ͡ʂ": ["zh ретрофлекс чж", "Подними кончик языка как для [ʈ] и сразу выпусти смычку в [ʂ]."],
  "ɖ͡ʐ": ["дж ретрофлекс", "Подними кончик языка как для [ɖ] и выпусти звонкую смычку в [ʐ]."],
  ŋ: ["нг ng", "Приподними заднюю часть языка как для «к», а воздух пропусти через нос."],
  ɲ: ["нь ñ gn", "Прижми середину языка к твёрдому нёбу и пропусти воздух через нос."],
  ɹ: ["r английское р", "Подними кончик языка к верхней части рта и оставь между ними щель."],
  ɾ: ["р короткое", "Один раз легко коснись кончиком языка бугорка за верхними зубами."],
  ʁ: ["r французское р", "Приподними заднюю часть языка к язычку и добавь голос."],
  y: ["ü ю французское u", "Поставь язык как для «и» и округли губы как для «у»."],
  ø: ["ö ё eu", "Поставь язык как для закрытого [e] и округли губы как для «о»."],
  œ: ["открытое ö eu œ", "Округли губы как для [ø], а язык держи чуть ниже, как для [ɛ]."],
  ə: ["шва", "Расслабь губы и держи язык примерно посередине рта."],
  ɨ: ["ы центральный", "Подними язык как для «и» и сдвинь его к центру. Губы не округляй."],
  ɯ: ["японское у неокруглённое", "Подними заднюю часть языка как для «у». Губы держи без округления."],
  e: ["закрытое э е", "Поставь язык чуть выше, чем для [ɛ]. Губы держи без округления."],
  æ: ["ae английское a", "Поставь язык ближе к передней части рта и открой рот шире, чем для [ɛ]."],
  ɑ: ["заднее а английское a", "Открой рот как для [a] и отведи язык назад. Губы держи без округления."],
  ɔ: ["открытое о", "Округли губы как для [o], а челюсть и язык опусти чуть ниже."],
  ɪ: ["английское и краткое", "Опусти язык чуть ниже, чем для [i], и сдвинь его немного к центру."],
  ʊ: ["английское у краткое", "Опусти язык чуть ниже, чем для [u], и сдвинь его немного к центру. Губы округлены."],
  ʔ: ["гортанная смычка", "На мгновение перекрой голос в горле и сразу выпусти его."],
  "ˈ": ["ударение основное", "Поставь перед ударным слогом."],
  "ˌ": ["ударение второстепенное", "Поставь перед слогом со второстепенным ударением."],
  "ː": ["долгота длинный", "Поставь после звука и произнеси его дольше."],
  ".": ["слог граница", "Показывает место, где начинается следующий слог."],
  "˥": ["тон высокий ровный", "Удерживай голос высоко на протяжении слога."],
  "˩˥": ["тон восходящий", "Начни звук низко и подними голос, пока его произносишь."],
  "˥˩": ["тон нисходящий", "Начни звук высоко и опусти голос, пока его произносишь."],
  "˨˩˦": ["тон нисходяще-восходящий", "Сначала понизь голос, затем подними его."],
  "̃": ["носовой гласный диакритика", "Поставь сразу после гласной, которую произносишь с выходом воздуха через нос."],
  "ʰ": ["придыхание диакритика", "Поставь после согласной с коротким выдохом."],
  "ʲ": ["мягкость диакритика", "Поставь после согласной. При её произнесении приподними середину языка к нёбу."],
  "͡": ["дуга аффриката", "Поставь между двумя знаками, которые произносятся одним движением."],
};

const affricates = "t͡s d͡z t͡ʃ d͡ʒ t͡ɕ d͡ʑ ʈ͡ʂ ɖ͡ʐ";
const sections = [
  ["Часто нужны в именах", "j w d ɡ z f h x ʃ ʒ θ ð t͡ʃ d͡ʒ t͡s ŋ ɲ ɹ ɾ ʁ y ø ə æ ʔ"],
  ["Слитные согласные", affricates],
  ["Расширенные гласные", "e æ ɑ ɔ ɪ ʊ ə ɨ y ø œ ɯ"],
  ["Согласные", "p b t d ʈ ɖ c ɟ k ɡ q ɢ ʔ m ɱ n ɳ ɲ ŋ ɴ ʙ r ʀ ⱱ ɾ ɽ ɸ β f v θ ð s z ʃ ʒ ʂ ʐ ç ʝ x ɣ χ ʁ ħ ʕ h ɦ ɬ ɮ ʋ ɹ ɻ j ɰ l ɭ ʎ ʟ w ʍ ɥ ɺ ɕ ʑ ɧ ʜ ʢ ʡ"],
  ["Гласные", "a ɑ ɐ ɒ æ ɶ e ɛ ə ɘ ɚ ɜ ɝ ɞ i ɪ ɨ y ʏ ø œ ɵ o ɔ ɤ ʌ u ʊ ʉ ɯ"],
  ["Ударение, долгота и тон", "ˈ ˌ ː ˑ ̆ . | ‖ ‿ ˥ ˦ ˧ ˨ ˩ ˩˥ ˥˩ ˨˩˦ ˧˦˨ ꜜ ꜛ ↗ ↘ ̋ ́ ̄ ̀ ̏ ̌ ̂ ᷄ ᷅ ᷈"],
  ["Диакритика", "̃ ʰ ʲ ʷ ˠ ˤ ˞ ⁿ ˡ ̥ ̬ ̤ ̰ ̪ ̼ ̺ ̻ ̹ ̜ ̟ ̠ ̈ ̽ ̩ ̯ ̘ ̙ ̝ ̞ ̚ ͡ ͜"],
  ["Щелчки, имплозивные и эжективные", "ʘ ǀ ǃ ǂ ǁ ɓ ɗ ʄ ɠ ʛ ʼ pʼ tʼ kʼ sʼ"],
];
const symbols = new Set(sections.flatMap(([, sounds]) => sounds.split(" ")));

const $ = (id) => document.getElementById(id);
const original = $("name");
const ipa = $("ipa");
const result = $("result");
const copy = $("copy");
const status = $("status");
// Общие знаки Bloom и Mono. Латинскую g и знак МФА ɡ сохраняем как ввёл читатель.
const studioGlyphs = new Set([
  ..."aɛioupbtkvsmnrldgɡzfʃʒŋjwɹɲɕʑyøʁɑθðʂʐʈɖɻʔhxɣɸβɾeæɔœɪʊəɨɯ",
  ...affricates.split(" ").flatMap(pair => [pair, pair.replace("͡", "͜")]),
]);

function showExtended(phones) {
  const preview = $("extended-preview");
  const clusters = phones.match(/\P{M}\p{M}*[͜͡]\P{M}\p{M}*|\P{M}\p{M}*|\p{M}+/gu) ?? [];
  preview.hidden = !result.value || !clusters.some(cluster => studioGlyphs.has(cluster));
  if (preview.hidden) return;
  $("extended-result").replaceChildren(...clusters.map(cluster => {
    if (!studioGlyphs.has(cluster)) return document.createTextNode(cluster);
    const letter = document.createElement("span");
    letter.className = "extended-letter";
    letter.textContent = cluster;
    return letter;
  }));
}

function refreshResult() {
  const name = original.value.trim();
  const raw = ipa.value.trim();
  const phones = raw.startsWith("[") && raw.endsWith("]") ? raw.slice(1, -1).trim() : raw;
  const badName = /[‹›]/u.test(name);
  const badPhones = /[\[\]‹›]/u.test(phones);
  result.value = phones && !badName && !badPhones ? `‹${name ? `${name} ` : ""}[${phones}]›` : "";
  const preview = $("panel-preview");
  preview.hidden = !phones || badPhones;
  preview.textContent = `[${phones}]`;
  copy.disabled = !result.value;
  status.textContent = badName ? "Уголки ‹…› ставятся вокруг готовой вставки."
    : badPhones ? "Одна пара квадратных скобок окружает всю транскрипцию." : "";
  showExtended(phones);
}

function insertSound(sound, label, tip) {
  ipa.setRangeText(sound, ipa.selectionStart, ipa.selectionEnd, "end");
  $("sound-example").textContent = `[${label}]`;
  $("sound-tip").textContent = tip ?? "Произношение этого знака есть в таблице МФА.";
  refreshResult();
}

function renderSounds() {
  const query = $("search").value.trim().toLowerCase();
  const words = query.split(/\s+/u);
  const exact = symbols.has(query);
  const fragment = document.createDocumentFragment();
  const seen = new Set();
  for (const [heading, sounds] of sections) {
    const buttons = [];
    for (const sound of sounds.split(" ")) {
      const [aliases, tip] = notes[sound] ?? [];
      const shortcuts = aliases?.split(" ") ?? [];
      const matches = exact ? sound === query : words.every(word => shortcuts.includes(word));
      if (query && (seen.has(sound) || !matches)) continue;
      seen.add(sound);
      const label = /^\p{Mark}/u.test(sound) ? `◌${sound}` : sound;
      const button = document.createElement("button");
      button.type = "button";
      button.textContent = label;
      button.setAttribute("aria-label", `Вставить ${label}`);
      if (tip) button.title = tip;
      button.addEventListener("click", () => insertSound(sound, label, tip));
      buttons.push(button);
    }
    if (!buttons.length) continue;
    const group = document.createElement("details");
    const title = document.createElement("summary");
    const keys = document.createElement("div");
    group.open = Boolean(query) || heading === sections[0][0];
    title.textContent = heading;
    keys.className = "keys";
    keys.append(...buttons);
    group.append(title, keys);
    fragment.append(group);
  }
  $("noSounds").hidden = fragment.childElementCount > 0;
  $("groups").replaceChildren(fragment);
}

for (const field of [original, ipa]) field.addEventListener("input", refreshResult);
$("search").addEventListener("input", renderSounds);
copy.addEventListener("click", async () => {
  try {
    await navigator.clipboard.writeText(result.value);
    status.textContent = "Вставка скопирована.";
  } catch {
    result.focus();
    result.select();
    status.textContent = "Вставка выделена для копирования.";
  }
});
refreshResult();
renderSounds();
if (window.laiuExtended?.font && "FontFace" in window) {
  const font = new FontFace("Laiu Extended", `url(data:font/ttf;base64,${window.laiuExtended.font})`);
  font.load().then(ready => {
    document.fonts.add(ready);
    $("ipaFace").querySelector('[value="extended"]').disabled = false;
  }).catch(() => {});
}
