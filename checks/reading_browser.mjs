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
  assert.deepEqual(errors,[]);
  const script = [
    'import sys,json',
    'sys.path.insert(0,"checks")',
    'from reading_results import parse',
    'runs = [parse(tsv.encode()) for tsv in json.load(sys.stdin)]',
    'assert [run.plan for run in runs] == list(range(1,17))',
    'assert sum(len(run.answers) for run in runs)==256',
  ].join('\n');
  const result = spawnSync(process.env.PYTHON || 'python',['-X','utf8','-c',script],{
    cwd:fileURLToPath(new URL('../',import.meta.url)),input:JSON.stringify(runs),encoding:'utf8'});
  assert.equal(result.status,0,result.stderr);
  await page.route('**/LaiuHand.ttf', route => route.abort());
  await page.reload();
  await page.getByText('Не удалось открыть все четыре шрифта.', {exact:false}).waitFor();
  assert.ok(await page.isDisabled('#start'));
  console.log('Чтение · 16 наборов × 16 ответов · браузер и Python · без подмены при пропаже шрифта');
} finally { await browser.close(); }
