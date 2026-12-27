// Check the public reader and a synthetic local companion without a personal book.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root = resolve(process.argv[2] || 'docs');
const site = pathToFileURL(resolve(root, 'Книга.html')).href;
const publicURL = 'https://reader.invalid/';
const html = readFileSync(process.argv[3] === '-' ? 0 : resolve(root, 'Книга.html'));
const special = 'Quoted "}" </script><b>plain text</b>';
const sample = {
  variants:[['title','и ки ло','а пи и'],['title','и ки','а пи']],
  english:['Title',special,'Another line'],
  russian:['Заголовок','Первая фраза','Вторая фраза']
};
for (const [i,key] of ['street','home','news'].entries()) {
  sample[key] = {versions:[['у мил и'],['у мил']],en:['Set '+(i+1)],ru:['Группа '+(i+1)]};
}
const build = data => '<script>const d='+JSON.stringify(data)+', extra = 1; window.outside=true;</script>';
const browser = await chromium.launch({channel:'chrome',headless:true});
try {
  const page = await browser.newPage({offline:true,viewport:{width:320,height:736}});
  page.setDefaultTimeout(6000);
  const errors = [];
  let loads = 0;
  page.on('pageerror', e => errors.push(e.message));
  await page.route('**/*', async route => {
    const url = new URL(route.request().url());
    const path = decodeURIComponent(url.pathname);
    if (url.protocol === 'file:' && path.endsWith('/book.local.js')) {
      loads++;
      return route.fulfill({contentType:'text/javascript',body:'window.laiuOpenBook([["и ки ло","и ки","Шаг","Step"]]);'});
    }
    if (url.href.startsWith(site) || url.href.startsWith(publicURL+'index.html')) {
      return route.fulfill({contentType:'text/html; charset=utf-8',body:html});
    }
    const font = path.match(/\/Письмо\/(Laiu(?:Bloom|Flow|Mono)Narrow-Regular\.ttf)$/);
    if (font) return route.fulfill({path:resolve(root,'Письмо',font[1]),contentType:'font/ttf'});
    errors.push('Unexpected request');
    await route.abort();
  });
  const fit = async () => {
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth+1));
  };
  const upload = async raw => {
    await page.setInputFiles('#file',{name:'sample.html',mimeType:'text/html',buffer:Buffer.from(raw)});
    await page.waitForFunction(() => {
      const t = document.querySelector('#status').textContent;
      return !['Читаю файл…','Opening file…'].includes(t);
    });
  };
  const content = id => page.textContent('#'+id);
  await page.goto(publicURL+'index.html?lang=en');
  assert.equal(loads,0);
  assert.equal(await page.isVisible('#empty'),true);
  assert.doesNotMatch(await page.innerText('body'),/[а-яё]/i);
  await fit();
  await upload(build(sample));
  await page.waitForSelector('#reader');
  assert.equal(await content('position'),'Phrase 1 of 5');
  assert.equal(await content('glyph'),'и ки');
  await page.check('#pages');
  assert.equal(await content('glyph'),'и ки а пи у мил у мил у мил');
  assert.equal(await content('source'),special+' Another line Set 1 Set 2 Set 3');
  assert.ok(await page.isDisabled('#next'));
  await fit();
  await page.uncheck('#pages');
  assert.equal(await content('spelling'),'i ki');
  assert.equal(await content('source'),special);
  assert.equal(await page.locator('#source *').count(),0);
  assert.equal(await page.evaluate(() => window.outside),undefined);
  assert.equal(await page.inputValue('#scriptFace'),'FlowNarrow');
  assert.ok(await page.evaluate(async () => {
    await document.fonts.ready;
    return getComputedStyle(document.getElementById('glyph')).fontFamily.startsWith('FlowNarrow') &&
      document.fonts.check('30px FlowNarrow','и ки');
  }));
  await fit();
  await page.click('#full');
  assert.equal(await content('glyph'),'и ки ло');
  await page.uncheck('#original');
  assert.equal(await content('source'),'');
  await page.click('#next');
  assert.equal(await content('position'),'Phrase 2 of 5');
  await page.check('#original');
  await page.click('#lang');
  assert.equal(await content('source'),'Вторая фраза');
  assert.equal(await content('spelling'),'а пи и');
  await page.keyboard.press('ArrowLeft');
  assert.equal(await content('position'),'Фраза 1 из 5');
  await page.fill('#query','u mil');
  assert.equal(await content('matches'),'Совпадение 1 из 3');
  await page.click('#next');
  assert.equal(await content('source'),'Группа 2');
  await page.fill('#query','missing');
  assert.ok(await page.isVisible('#none'));
  await fit();
  await page.click('#clear');
  assert.equal(await content('source'),'Группа 2');
  await page.locator('#place').press('End');
  assert.equal(await content('source'),'Группа 3');
  assert.ok(await page.isDisabled('#next'));
  await page.fill('#query','первая');
  assert.equal(await content('source'),'Первая фраза');
  for (const raw of ['<script>window.outside=true;</script>', 'const d={"bad":', Buffer.from([255]),
                     build({...sample,english:[]}), build({...sample,russian:['A',{},'B']})]) {
    await upload(raw);
    assert.ok(await page.isVisible('#status'));
    assert.equal(await content('source'),'Первая фраза');
  }
  assert.equal(await page.evaluate(() => window.outside),undefined);
  await page.click('#close');
  assert.equal(await content('source'),'');
  assert.equal(await page.inputValue('#query'),'');
  assert.ok(await page.isVisible('#empty'));
  assert.equal(loads,0);
  await page.setViewportSize({width:1150,height:840});
  await page.goto(site+'?lang=ru');
  await page.waitForSelector('#reader');
  assert.equal(loads,1);
  assert.equal(await content('source'),'Шаг');
  await fit();
  await upload(build(sample));
  assert.equal(await content('position'),'Фраза 1 из 5');
  assert.deepEqual(errors,[]);
  console.log('Reader · RU/EN · local and web · import, search, controls, 3 sections, invalid inputs');
} finally { await browser.close(); }
