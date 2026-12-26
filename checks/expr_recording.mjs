// Headless regression for switching from a completed voice set to a draft.
// The fake capture path returns a deterministic WAV. No device input or output.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {after, test} from 'node:test';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const sets = JSON.parse(execFileSync(process.env.PYTHON || 'python', ['-X', 'utf8', '-c', `
import json
from expr_report import BLOCKS
from test_listening import pcm_fixture, listening_fingerprint, listening_phrases, load_listening_material

def fixture(phrases):
    def bundle(n, offset):
        clips = phrases[:n]
        audio = {s: pcm_fixture([0, offset+i, 0], 48000) for i, s in enumerate(clips)}
        return dict(version=1, phrases=phrases, audio=audio, audioSet=listening_fingerprint(audio, clips))
    return dict(full=bundle(len(phrases), 500), draft=bundle(1, 200))

print(json.dumps(dict(
    expr=fixture([v["text"] for c in BLOCKS["core"] for v in c["variants"]]),
    plain=fixture(listening_phrases(load_listening_material(study="quantifiers")[0])),
    synthetic=fixture(listening_phrases(load_listening_material()[0])))))
`], {cwd:resolve('checks'), encoding:'utf8'}));

const browser = await chromium.launch({channel:'chrome', headless:true, args:['--mute-audio']});
after(() => browser.close());

async function open(t, kind) {
  const page = await browser.newPage({offline:true});
  const errors = [];
  page.on('pageerror', e => errors.push(e.message));
  t.after(async () => { await page.close(); assert.deepEqual(errors, []); });
  await page.addInitScript(() => {
    Object.defineProperty(navigator, 'mediaDevices', {value:{
      async getUserMedia() { return new MediaStream(); },
    }});
    window.MediaRecorder = class {
      state = 'inactive';
      mimeType = 'audio/wav';
      start() { this.state = 'recording'; }
      stop() {
        this.state = 'inactive';
        const bytes = Uint8Array.from(atob(window.signal.split(',')[1]), c => c.charCodeAt(0));
        this.ondataavailable({data:new Blob([bytes], {type:this.mimeType})});
        this.onstop();
      }
    };
  });
  const url = pathToFileURL(resolve('Звучание', kind === 'expr' ? 'Выразительность.html' : 'Проба.html'));
  url.search = kind === 'expr' ? 'block=core' : kind === 'plain' ? 'study=quantifiers' : '';
  page.setDefaultTimeout(5000);
  await page.goto(url.href);
  await page.waitForSelector('#openBundle:enabled');
  return page;
}

async function upload(page, file) {
  await page.setInputFiles('#bundleFile', {
    name:'voice.json', mimeType:'application/json', buffer:Buffer.from(JSON.stringify(file)),
  });
  await page.waitForFunction(() => !document.getElementById('openBundle').disabled);
}

for (const [kind, {full, draft}] of Object.entries(sets)) {
  test(kind + ' · a valid draft drops the old voice, an invalid file does not', async t => {
    const page = await open(t, kind);
    const label = kind === 'expr' ? '#ready' : '#about';
    const original = await page.textContent(label);
    await upload(page, full);
    const loaded = await page.textContent(label);
    assert.notEqual(loaded, original);
    await upload(page, {...draft, audioSet:'invalid'});
    assert.equal(await page.textContent(label), loaded);
    assert.ok(await page.isEnabled('#start'));
    await upload(page, draft);
    await page.click('#backToIntro');
    assert.equal(await page.isEnabled('#start'), kind === 'synthetic');
    assert.equal(await page.textContent(label), original);
    if (kind === 'synthetic') {
      await page.click('#start');
      await page.click('#play');
      assert.ok(await page.evaluate(() => Object.values(window.laiuListening.audio)
        .includes(document.getElementById('audio').src)));
    } else {
      await upload(page, full);
      assert.equal(await page.textContent(label), loaded);
      assert.ok(await page.isEnabled('#start'));
    }
  });
}

test('EXPR · duplicate take rejected, next distinct take accepted', async t => {
  const page = await open(t, 'expr');
  const {draft, full} = sets.expr;
  await upload(page, draft);
  async function capture(signal) {
    await page.evaluate(value => { window.signal = value; }, signal);
    await page.click('#capture');
    await page.click('#capture');
    await page.waitForSelector('#acceptTake:visible, #message:visible');
  }
  await capture(draft.audio[draft.phrases[0]]);
  assert.ok(await page.isHidden('#acceptTake'));
  assert.match(await page.textContent('#message'), /повторяется/);
  assert.equal(await page.textContent('#recordPhrase'), draft.phrases[1]);
  await capture(full.audio[full.phrases[1]]);
  await page.click('#acceptTake');
  assert.equal(await page.textContent('#recordPhrase'), draft.phrases[2]);
});
