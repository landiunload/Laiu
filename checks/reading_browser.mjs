// End-to-end synthetic choices. Never use these files as data from participants.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {assertWriting} from './lettering.mjs';
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const pageURL = new URL('../Письмо/Чтение.html', import.meta.url).href;
const browser = await chromium.launch({channel:'chrome',headless:true});
try {
  const page = await browser.newPage({offline:true,viewport:{width:360,height:720}});
  const errors = [], runs = [], seen = new Set();
  page.on('pageerror', e => errors.push(e.message));
  page.setDefaultTimeout(5000);
  await page.goto(pageURL);
  await page.waitForSelector('#start:enabled');
  assert.match(await page.innerText('#intro'), /контрольное/);
  assert.doesNotMatch(await page.innerText('#intro'), /Hand/);
  for (let plan=1; plan<=16; plan++) {
    await page.selectOption('#plan', String(plan));
    await page.click('#start');
    assert.ok(await page.isHidden('#intro') && await page.isHidden('#result'));
    assert.doesNotMatch(await page.innerText('#test'), /Hand|Bloom|Flow|Mono/);
    for (let i=0; i<16; i++) {
      await page.waitForSelector('#L:enabled');
      const [font, text, left, right, fits] = await page.evaluate(() => {
        const get = id => document.getElementById(id);
        const prompt = get('prompt');
        return [prompt.style.fontFamily, prompt.textContent, get('L').textContent, get('R').textContent,
          document.documentElement.scrollWidth <= innerWidth && prompt.scrollWidth <= prompt.clientWidth];
      });
      assert.ok(fits, text);
      if (!seen.has(font)) await assertWriting(page,'#prompt',font==='Hand'?font:font+'Narrow');
      seen.add(font);
      assert.ok(left !== right && (text === left || text === right));
      await page.evaluate(id => document.getElementById(id).click(), text === left ? 'L' : 'R');
    }
    assert.equal(await page.textContent('#score'), 'Верно 16 из 16');
    assert.match(await page.innerText('#result'), /Hand — контрольное/);
    if (plan === 1) {
      await page.click('#lang');
      assert.equal(await page.textContent('#score'), 'Correct 16 of 16');
      assert.match(await page.innerText('#result'), /Hand is a control typeface/);
      await page.click('#lang');
      assert.equal(await page.textContent('#score'), 'Верно 16 из 16');
    }
    runs.push(await page.$eval('#save', async a => (await fetch(a.href)).text()));
    await page.click('#again');
  }
  assert.equal(seen.size,4);
  const roman = text => text.replace(/[аэиоупбтквсмнрл]/g, c => 'aeioupbtkvsmnrl'['аэиоупбтквсмнрл'.indexOf(c)]);
  await page.click('#lang');
  assert.match(await page.innerText('#intro'), /Latin/);
  assert.equal(await page.getAttribute('.example','aria-hidden'), 'true');
  const intro = await page.locator('#intro').ariaSnapshot();
  assert.match(intro, /nu · moon\s+nuu · at night/);
  assert.doesNotMatch(intro, /[а-яё]/i);
  assert.doesNotMatch(await page.innerText('#intro'), /Cyrillic/);
  for (const language of ['en','mixed']) {
    await page.selectOption('#plan', '1');
    await page.click('#start');
    for (let i=0; i<16; i++) {
      await page.waitForSelector('#L:enabled');
      const original = await page.textContent('#prompt');
      assert.equal(await page.getAttribute('#stimulus','aria-label'), 'Laiu script sample');
      assert.equal(await page.getAttribute('#prompt','aria-hidden'), 'true');
      assert.doesNotMatch(await page.locator('#test').ariaSnapshot(), /[а-яё]/i);
      assert.match(original, /[а-я]/);
      if (language === 'mixed' && i === 1) {
        await page.click('#lang');
        assert.equal(await page.textContent('#prompt'), original);
        assert.match(await page.textContent('#L'), /[а-я]/);
        assert.match(await page.textContent('#notice'), /вне зачёта/);
        await page.click('#lang');
        assert.equal(await page.textContent('#prompt'), original);
        assert.match(await page.textContent('#notice'), /unscored/);
      }
      const left = await page.textContent('#L'), right = await page.textContent('#R');
      assert.doesNotMatch(left+right, /[а-яё]/i);
      assert.ok(left !== right && [left,right].includes(roman(original)));
      assert.doesNotMatch(await page.innerText('#test'), /Hand|Bloom|Flow|Mono/);
      await page.evaluate(id => document.getElementById(id).click(), roman(original) === left ? 'L' : 'R');
    }
    assert.equal(await page.textContent('#score'), language === 'en' ? 'Correct 16 of 16' : 'Correct 15 of 15');
    await page.click('#lang');
    assert.equal(await page.getAttribute('#save','download'), 'Laiu-reading-1-' + language + '.tsv');
    runs.push(await page.$eval('#save', async a => (await fetch(a.href)).text()));
    await page.click('#again');
    if (language === 'en') await page.click('#lang');
  }
  assert.deepEqual(errors,[]);
  const script = [
    'import sys,json',
    'sys.path.insert(0,"checks")',
    'from reading_results import parse',
    'runs = [parse(tsv.encode()) for tsv in json.load(sys.stdin)]',
    'assert [run.plan for run in runs] == list(range(1,17)) + [1,1]',
    'assert [run.language for run in runs] == ["ru"]*16 + ["en","mixed"]',
    'assert sum(len(run.answers) for run in runs)==288',
    'assert sum(a.interrupted for run in runs for a in run.answers)==1 and runs[-1].answers[1].interrupted',
  ].join('\n');
  const result = spawnSync(process.env.PYTHON || 'python',['-X','utf8','-c',script],{
    cwd:fileURLToPath(new URL('../',import.meta.url)),input:JSON.stringify(runs),encoding:'utf8'});
  assert.equal(result.status,0,result.stderr);
  await page.route('**/LaiuHand.ttf', route => route.abort());
  await page.reload();
  await page.getByText('Не удалось открыть все четыре шрифта.', {exact:false}).waitFor();
  assert.ok(await page.isDisabled('#start'));
  console.log('Чтение · 16 наборов RU, 1 EN и 1 со сменой языка × 16 ответов · браузер и Python · без подмены при пропаже шрифта');
} finally { await browser.close(); }
