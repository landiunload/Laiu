// Optional headless browser regression. Synthetic signals and UI input never
// leave the test browser. No microphone request or real listener results.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const url = pathToFileURL(resolve('Звучание/Выразительность.html')).href;
const {cards, sets} = JSON.parse(execFileSync(process.env.PYTHON || 'python', ['-X','utf8','-c',`
import json
from check_docs import ROOT, read_trial_script, listening_fingerprint
from test_listening import pcm_fixture
cards = read_trial_script(ROOT / "Звучание" / "expr-cards.js", "laiuExpression")
edges = read_trial_script(ROOT / "Звучание" / "expr-edges.js", "laiuExpressionEdges")
cuts = read_trial_script(ROOT / "Звучание" / "expr-cuts.js", "laiuExpressionCuts")
length = read_trial_script(ROOT / "Звучание" / "expr-length.js", "laiuExpressionLength")
speech = read_trial_script(ROOT / "Звучание" / "expr-speech.js", "laiuExpressionSpeech")
roles = read_trial_script(ROOT / "Звучание" / "expr-roles.js", "laiuExpressionRoles")
continuation = read_trial_script(ROOT / "Звучание" / "expr-continuation.js", "laiuExpressionContinuation")
first = read_trial_script(ROOT / "Звучание" / "expr-first.js", "laiuExpressionFirst")
extra = {"edges":edges, "cuts":cuts, "length":length, "speech":speech, "roles":roles,
         "continuation":continuation, "first":first}
def fixture(group, draft=False, duplicate=False, pace=None, mixed=False):
    phrases = [v["text"] for item in extra.get(group, cards)
               if group == "all" or group in extra or (item["id"] in (1, 9, 11)) == (group == "core")
               for v in item["variants"]]
    if mixed:
        # Same size and pace, valid fingerprint, one phrase from a different block.
        phrases[0] = next(v["text"] for c in speech for v in c["variants"] if v["text"] not in phrases)
    clips = phrases[:1] if draft else phrases
    audio = {s: pcm_fixture([0, i+400, 0], 48000) for i,s in enumerate(clips)}
    if duplicate:
        audio[clips[-1]] = audio[clips[0]]
    data = dict(version=1, phrases=phrases, audio=audio, audioSet=listening_fingerprint(audio, clips, pace))
    if pace:
        data["pace"] = pace
    return data
sets = {name:fixture(name) for name in ("core", "frames", "all")}
sets.update(bad=fixture("core",duplicate=True), draft=fixture("core",draft=True))
sets.update({f"{name}-{pace}":fixture(name,pace=pace) for name in extra for pace in ("natural", "fast")})
sets.update({f"mixed-{name}-{pace}":fixture(name,pace=pace,mixed=True)
             for name in ("roles", "continuation", "first") for pace in ("natural", "fast")})
print(json.dumps(dict(cards=cards+edges+cuts+length+speech+roles+continuation+first, sets=sets), ensure_ascii=False))
`], {cwd:resolve('checks'), encoding:'utf8', maxBuffer:4 * 1024 * 1024}));

const browser = await chromium.launch({
  ...(process.env.PLAYWRIGHT_CHROMIUM === 'bundled' ? {} : {channel:'chrome'}),
  headless:true, args:['--mute-audio'],
});
try {
  for (const [block, width, series, count, pace] of [['core',360,3,3], ['frames',1200,2,8],
    ['all',390,1,11], ['edges',360,2,9,'natural'], ['edges',750,3,9,'fast'],
    ['cuts',360,30,2,'natural'], ['cuts',750,12,2,'fast'], ['length',360,1,5,'natural'], ['length',750,2,5,'fast'],
    ['speech',360,6,8,'natural'], ['speech',1180,15,8,'fast'],
    ['roles',360,5,5,'natural'], ['roles',1180,1,5,'fast'],
    ['continuation',360,1,4,'natural'], ['continuation',1180,3,4,'fast'],
    ['first',360,2,5,'natural'], ['first',1180,30,5,'fast']]) {
    const tracked = {roles:[36,37,38,39,40],continuation:[41,42,43,44],first:[45,46,47,48,49]}[block];
    const page = await browser.newPage({viewport:{width,height:800}});
    const errors = [];
    page.on('pageerror', e => errors.push(e.message));
    page.on('dialog', d => d.accept());
    // Generate a test tone entirely inside the page. No browser permission
    // and no physical audio input or output are needed.
    await page.addInitScript(() => {
      Object.defineProperty(navigator, 'mediaDevices', {value:{
        async getUserMedia() {
          const context = new AudioContext();
          const tone = context.createOscillator();
          const out = context.createMediaStreamDestination();
          tone.connect(out);
          tone.start();
          await context.resume();
          window.testTrack = out.stream.getAudioTracks()[0];
          return out.stream;
        },
      }});
    });
    page.setDefaultTimeout(5000);
    const upload = async bundle => {
      await page.locator('#bundleFile').setInputFiles({
        name:'test.json', mimeType:'application/json', buffer:Buffer.from(JSON.stringify(bundle)),
      });
    };
    const downloadResult = async (english = false) => {
      const saved = page.waitForEvent('download');
      await page.click('#save');
      const download = await saved;
      assert.equal(download.suggestedFilename().startsWith('EN-'), english);
      const chunks = [];
      for await (const chunk of await download.createReadStream()) chunks.push(chunk);
      await download.delete();
      return JSON.parse(Buffer.concat(chunks).toString('utf8'));
    };
    const layout = async () => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await page.goto(url + '?block=' + block + (pace ? '&pace=' + pace : ''));
    await page.waitForSelector('#openBundle:enabled');
    assert.ok(await page.isDisabled('#start'));
    await layout();
    if (block === 'core') {
      await upload(sets.frames);
      await page.waitForSelector('#openBundle:enabled');
      assert.ok(await page.isDisabled('#start'));
      await upload(sets.bad);
      await page.waitForSelector('#openBundle:enabled');
      assert.match(await page.innerText('#message'), /повторяется/);
      assert.ok(await page.isDisabled('#start'));
      await upload(sets.draft);
      await page.waitForSelector('#recording:visible');
      assert.equal(await page.innerText('#recordPhrase'), sets.core.phrases[1]);
      await page.click('#lang');
      assert.doesNotMatch(await page.innerText('#recording'), /[а-яё]/i);
      assert.ok(await page.isVisible('#recording .en-trial'));
      await page.click('#capture');
      await page.waitForFunction(() => window.testTrack?.readyState === 'live');
      await page.waitForTimeout(500);
      await page.click('#capture');
      await page.waitForSelector('#acceptTake:visible');
      assert.equal(await page.evaluate(() => window.testTrack.readyState), 'ended');
      await page.click('#acceptTake');
      assert.doesNotMatch(await page.innerText('#recording'), /[а-яё]/i);
      await page.click('#lang');
      assert.equal(await page.innerText('#recordPhrase'), sets.core.phrases[2]);
      await page.click('#backToIntro');
      assert.ok(await page.isDisabled('#start'));
    }
    const currentVoice = sets[pace ? block + '-' + pace : block];
    if (block === 'cuts' || block === 'length' || block === 'speech' || tracked) {
      await upload(sets.all);
      await page.waitForSelector('#openBundle:enabled');
      assert.ok(await page.isDisabled('#start'));
    }
    if (tracked) {
      await upload(sets['mixed-' + block + '-' + pace]);
      await page.waitForSelector('#openBundle:enabled');
      assert.match(await page.innerText('#message'), /этой пробы/);
      assert.ok(await page.isDisabled('#start'));
      await page.evaluate(() => {
        window.played = [];
        document.getElementById('audio').addEventListener('play', event => {
          window.played.push(event.target.src);
        });
      });
    }
    if (pace) {
      await upload(sets[block + '-' + (pace === 'fast' ? 'natural' : 'fast')]);
      await page.waitForSelector('#openBundle:enabled');
      assert.match(await page.innerText('#message'), /темп/);
      assert.ok(await page.isDisabled('#start'));
    }
    await upload(currentVoice);
    await page.waitForSelector('#start:enabled');
    await page.fill('#series',String(series));
    if (block === 'core') await page.selectOption('#condition', 'lesson');
    await page.click('#start');
    if (block === 'core') {
      await page.fill('#explanation', 'Проверка');
      await page.click('#trained');
    }
    const seen = new Set();
    for (let i=0; i<count; i++) {
      await page.click('#play');
      await page.waitForSelector('#rate:visible');
      assert.ok(await page.isHidden('#choice'));
      assert.ok(await page.isHidden('#recall'));
      const visible = await page.innerText('body');
      assert.ok(!cards.some(c => visible.includes(c.question) || c.variants.some(v => visible.includes(v.text))));
      assert.ok(await page.isHidden('#play'));
      await layout();
      await page.check('#pleasant input[value="7"]');
      await page.click('#rateForm button');
      if (tracked) {
        assert.ok(await page.isHidden('#choice'));
        assert.ok(await page.isHidden('#options'));
        assert.ok(await page.isHidden('#recordPhrase'));
      }
      if (i === 0) {
        await page.click('#recallForm .primary');
        assert.ok(await page.isVisible('#message'));
        await page.click('#skip');
      } else {
        await page.fill('#retelling', 'Проверка ' + i);
        await page.click('#recallForm .primary');
      }
      await page.check('#strain input[value="2"]');
      await page.click('#effortForm button');
    }
    for (let i=0; i<count; i++) {
      await page.waitForSelector('#repair:visible');
      assert.ok(await page.isHidden('#choice'));
      assert.equal(await page.innerText('#original'), i ? 'Проверка ' + i : 'Не удалось пересказать');
      if (i === 0) {
        await page.click('#repeat');
        await page.waitForSelector('#toChoice:enabled');
        await page.click('#ask');
        assert.ok(await page.isDisabled('#toChoice'));
        assert.ok(await page.isDisabled('#repeat'));
        await page.click('#ask');
        await page.fill('#revision', 'Уточнение');
      }
      await page.click('#toChoice');
      const prompt = await page.innerText('#prompt');
      const card = cards.find(c => prompt === c.question);
      assert.ok(card && !seen.has(card.id));
      if (block === 'core') {
        await page.click('#lang');
        assert.ok(await page.isVisible('.en-trial'));
        assert.doesNotMatch(await page.innerText('#choice'), /[а-яё]/i);
        await layout();
        await page.click('#lang');
        assert.equal(await page.innerText('#prompt'), card.question);
      }
      seen.add(card.id);
      const target = card.variants[(series-1+card.id-1)%card.variants.length];
      await page.check('#options input[value="' + target.key + '"]');
      if (card.id === 1) {
        await page.check('#moment input[value="' + (target.together ? 'yes' : 'unsaid') + '"]');
      } else assert.ok(await page.isHidden('#overlap'));
      await layout();
      await page.click('#choiceForm button');
    }
    const result = await downloadResult(block === 'core');
    assert.equal(result.study, 'expr');
    assert.equal(result.interfaceLanguage, block === 'core' ? 'mixed' : 'ru');
    assert.equal(result.block, block);
    assert.equal(result.audioSet, currentVoice.audioSet);
    assert.equal(result.pace, pace);
    assert.ok(!JSON.stringify(result).includes('data:audio'));
    assert.equal(result.completed, true);
    assert.equal(result.answers.length, count);
    assert.equal(result.answers[0].questionsMs.length, 1);
    assert.equal(result.answers[0].replays.length, 1);
    assert.equal(result.answers[0].retelling,null);
    assert.equal(result.answers[0].revision,'Уточнение');
    if (tracked) {
      assert.deepEqual([...seen].sort((a,b) => a-b),tracked);
      assert.deepEqual(result.answers.map(r => r.card),[...seen]);
      // Check the actual first round and the one replay, not just the saved key.
      const clips = result.answers.map(row => {
        const card = cards.find(c => c.id === row.card);
        const variant = card.variants[(series + row.card - 2) % card.variants.length];
        assert.equal(row.form,variant.form);
        assert.equal(row.choice,String(variant.key));
        return currentVoice.audio[variant.text];
      });
      assert.deepEqual(await page.evaluate(() => window.played),[...clips,clips[0]]);
      if (block==='roles' && series === 5) assert.equal(result.answers.find(r => r.card === 36).choice,'unsaid');
      if (block==='continuation' && series===1) assert.equal(result.answers.find(r=>r.card===43).choice,'unsaid');
    }
    if (block === 'core') assert.ok(result.trainingMs > 0);
    for (const row of result.answers) {
      assert.equal(row.pleasantness,7);
      assert.equal(row.effort,2);
      assert.equal(row.choiceMatches,true);
      if (row.card === 1) assert.equal(row.momentMatches,true);
      assert.ok(row.first.elapsedMs >= 0 && row.retellingMs >= 0 && row.repairMs >= 0 && row.choiceMs >= 0);
    }
    await page.click('#restart');
    assert.equal(await page.inputValue('#series'),String(series % 30 + 1));
    await page.selectOption('#condition','cold');
    await page.click('#start');
    await page.click('#stop');
    const partial = await downloadResult();
    assert.notEqual(result.attempt,partial.attempt);
    assert.equal(partial.completed,false);
    assert.equal(partial.interfaceLanguage, 'ru');
    assert.deepEqual(partial.answers,[]);
    execFileSync(process.env.PYTHON || 'python', ['-X','utf8','-c',
      'import json, sys; from expr_report import validate; assert all(validate(r) == 0 for r in json.load(sys.stdin))'],
      {cwd:resolve('checks'), input:JSON.stringify([result, partial])});
    assert.deepEqual(errors,[]);
    console.log(block, count, 'blind retellings and separate repairs, no participant files');
    await page.close();
  }
} finally {
  await browser.close();
}
