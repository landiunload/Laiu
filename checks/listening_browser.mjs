// Optional Chrome regression, run from the vault. Test signals stay in memory.
// Never request a microphone or put simulated listener responses in the vault.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const url = pathToFileURL(resolve('Звучание/Проба.html'));
const fixtureSets = JSON.parse(execFileSync(process.env.PYTHON || 'python', ['-X','utf8','-c',`
from test_listening import pcm_fixture, listening_fingerprint, listening_phrases, load_listening_material
import json
def bundle(phrases, pace=None, duplicate=False):
    audio = {w: pcm_fixture([0, i+400, 0], 48000) for i,w in enumerate(phrases)}
    if duplicate:
        audio[phrases[-1]] = audio[phrases[0]]
    data = dict(version=1, phrases=phrases, audio=audio, audioSet=listening_fingerprint(audio, phrases, pace))
    if pace:
        data["pace"] = pace
    return data
sets = {}
for study in ("locations", "desire", "water"):
    phrases = listening_phrases(load_listening_material(study=study)[0])
    sets[study] = dict(normal=bundle(phrases, "natural"), legacy=bundle(phrases),
                       duplicate=bundle(phrases, "natural", True), fast=bundle(phrases, "fast"))
print(json.dumps(sets))
`], {cwd: resolve('checks'), encoding:'utf8'}));

const browser = await chromium.launch({channel:'chrome', headless:true, args:['--mute-audio']});
try {
  const scenarios = Object.keys(fixtureSets).flatMap(study =>
    [[study, 'natural', 1200], [study, 'fast', 360]]);
  for (const [study, pace, width] of scenarios) {
    const fixtures = fixtureSets[study];
    const testCount = study === 'water' ? 16 : 12;
    const page = await browser.newPage({viewport:{width,height:800}});
    const errors = [];
    page.on('pageerror', e => errors.push(e.message));
    page.setDefaultTimeout(5000);
    const upload = async bundle => {
      await page.locator('#bundleFile').setInputFiles({
        name:'test.json', mimeType:'application/json', buffer:Buffer.from(JSON.stringify(bundle)),
      });
      await page.waitForSelector('#openBundle:enabled');
    };
    await page.goto(url.href + '?study=' + study + '&pace=' + pace);
    await page.waitForSelector('#openBundle:enabled');
    await upload(pace === 'fast' ? fixtures.normal : fixtures.fast);
    assert.ok(await page.locator('#start').isDisabled());
    if (pace === 'natural') {
      await upload(fixtures.duplicate);
      assert.match(await page.innerText('#message'), /повторяется/);
      assert.ok(await page.locator('#start').isDisabled());
      await upload(fixtures.normal);
      await upload(fixtures.legacy);
      assert.match(await page.innerText('#about'), /темп не указан/);
    }
    await upload(pace === 'fast' ? fixtures.fast : fixtures.normal);
    const english = pace === 'fast';
    if (english) await page.click('#lang');
    assert.equal(await page.isVisible('.en-trial'), english);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await page.click('#start');
    const intro = new Set(), test = new Set();
    for (let i=0; i<6; i++) {
      if (english) assert.doesNotMatch(await page.innerText('#familiarizationPrompt'), /[а-яё]/i);
      await page.click('#familiarizationPlay');
      await page.waitForSelector('#familiarizationNext:enabled');
      intro.add(await page.getAttribute('#audio','src'));
      await page.click('#familiarizationNext');
    }
    assert.equal(intro.size, 6);
    for (let i=0; i<testCount; i++) {
      if (english) assert.doesNotMatch(await page.innerText('#recognition'), /[а-яё]/i);
      assert.ok(await page.locator('#first').isDisabled());
      await page.click('#play');
      await page.waitForSelector('#first:enabled');
      const clip = await page.getAttribute('#audio','src');
      assert.ok(!intro.has(clip));
      test.add(clip);
      await page.click(i%2 ? '#first' : '#second');
    }
    assert.equal(test.size, testCount);
    for (let i=0; i<8; i++) {
      for (const side of i%2 ? ['A','B'] : ['B','A']) {
        await page.click('#play'+side);
        await page.waitForSelector('#primary'+side+':enabled');
        assert.ok(test.has(await page.getAttribute('#audio','src')));
        await page.selectOption('#primary'+side,'3');
        await page.selectOption('#rating'+side,'4');
      }
      await page.click('#finish');
    }
    await page.waitForSelector('#save:visible');
    const saved = page.waitForEvent('download');
    await page.click('#save');
    const download = await saved;
    assert.equal(download.suggestedFilename().startsWith('EN-'), english);
    const chunks = [];
    for await (const chunk of await download.createReadStream()) chunks.push(chunk);
    await download.delete();
    const result = JSON.parse(Buffer.concat(chunks).toString('utf8'));
    assert.equal(result.study, study);
    assert.equal(result.pace, pace);
    assert.equal(result.audioSet, (pace === 'fast' ? fixtures.fast : fixtures.normal).audioSet);
    execFileSync(process.env.PYTHON || 'python', ['-X','utf8','-c',`
import json, sys
from report_listening import check_result, load_listening_material
result = json.load(sys.stdin)
trial, _ = load_listening_material(study=result["study"])
answers, ratings = check_result(result, trial)
assert len(answers) == ${testCount} and len(ratings) == 16
`], {cwd:resolve('checks'), input:JSON.stringify(result)});
    assert.deepEqual(errors, []);
    console.log(study, pace, '6 separate examples,', testCount, 'test clips, 8 rating pairs');
    await page.close();
  }
} finally {
  await browser.close();
}
