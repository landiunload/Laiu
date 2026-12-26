// Из корня проекта передать путь к распакованной папке. Не запрашиваем микрофон.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (!process.argv[2]) throw Error('Укажите распакованную папку');
const root = resolve(process.argv[2]);
const manifest = JSON.parse(readFileSync(resolve(root, 'manifest.json'), 'utf8'));
const files = new Set(Object.keys(manifest.sha256).map(name => resolve(root, name)));
const local = name => pathToFileURL(resolve(root, name)).href;
const home = local('index.html');
const browser = await chromium.launch({channel:'chrome', headless:true, args:['--mute-audio']});
try {
  for (const width of [1180, 360]) {
    const context = await browser.newContext({offline:true, viewport:{width, height:820}});
    const errors = [];
    context.on('page', p => p.on('pageerror', err => errors.push(err.message)));
    context.on('requestfailed', req => errors.push(req.url().slice(0, 120)));
    context.on('request', req => {
      const url = req.url();
      if (url.startsWith('data:')) return;
      if (!url.startsWith('file:') || !files.has(fileURLToPath(url))) errors.push(url.slice(0, 120));
    });
    const page = await context.newPage();
    page.setDefaultTimeout(5000);
    const open = async name => {
      await page.goto(home);
      await page.click('a[href="' + name + '"]');
      await page.waitForURL(local(name));
    };
    await page.goto(home);
    await page.evaluate(() => document.fonts.ready);
    assert.ok(await page.evaluate(() => document.fonts.check('44px Hand') &&
      document.documentElement.scrollWidth <= innerWidth));
    await open('Тетрадь.html');
    assert.equal(await page.locator('#lesson option').count(), 9);
    assert.equal(await page.locator('article form').count(), 28);
    assert.equal(await page.locator('#data').evaluate(n => JSON.parse(n.textContent).scenes.length), 100);
    await page.check('#script');
    await page.evaluate(() => document.fonts.ready);
    assert.ok(await page.evaluate(() => document.fonts.check('16px Laiu')));
    await open('Письмо/Проверка.html');
    await page.fill('#phrase', 'а ки эм?');
    assert.equal(await page.innerText('#syntaxTitle'), 'Вопрос');
    await page.click('summary');
    await page.setInputFiles('#terms', resolve(root, 'Корпус/pud-terms.tsv'));
    await page.waitForSelector('#detach:visible');
    assert.match(await page.innerText('#loadState'), /Снятое «вэну» пропущено/);
    const [names] = await Promise.all([
      page.waitForEvent('popup'), page.click('a[href="Имена.html"]'),
    ]);
    await names.fill('#ipa', 'maja', {timeout:5000});
    assert.match(await names.inputValue('#result'), /maja/);
    await names.close();
    await open('Атлас/index.html');
    await page.waitForSelector('#scale:not(:empty)');
    await page.fill('#find','би');
    await page.press('#find','Enter');
    assert.match(await page.textContent('#inspector .head'), /слышать|hear/i);
    await open('Словарь.html');
    await page.fill('#query','вэну');
    assert.match(await page.innerText('#detail'), /PUD · снято/);
    await open('Звучание/Проба.html');
    await page.waitForSelector('#start:enabled');
    assert.match(await page.innerText('#about'), /синтетический/);
    const links = await page.locator('#studyLinks a').evaluateAll(nodes => nodes.map(n => n.href));
    await page.click('#start');
    await page.click('#play');
    await page.waitForSelector('#first:enabled');
    assert.ok(await page.evaluate(() => document.getElementById('audio').duration > 0));
    // Проверяем запросы динамических сценариев, не отправляя ни одного ответа.
    if (width === 1180) {
      assert.equal(new Set(links.map(url => new URL(url).searchParams.get('study'))).size, 16);
      let withAudio = 0;
      for (const url of links) {
        await page.goto(url);
        await page.waitForSelector('#openBundle:enabled');
        if (await page.isEnabled('#start')) withAudio++;
      }
      assert.equal(withAudio, 8);
    }
    await open('Корпус/Источник.txt');
    assert.match(await page.innerText('body'), /Вишно[\s\S]*CC BY-SA 3\.0/);
    assert.deepEqual(errors, []);
    console.log(width, 'px · все разделы открылись локально, звук воспроизведён');
    await context.close();
  }
} finally {
  await browser.close();
}
