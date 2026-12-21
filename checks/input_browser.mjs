// Optional headless test from the project root. Never touch the system clipboard.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const url = pathToFileURL(resolve('Письмо/Проверка.html')).href;
const browser = await chromium.launch({channel:'chrome', headless:true});
try {
  for (const width of [1180, 360]) {
    const page = await browser.newPage({offline:true, viewport:{width, height:820}});
    const errors = [];
    page.on('pageerror', err => errors.push(err.message));
    page.on('request', req => { if (!req.url().startsWith('file:')) errors.push(req.url()); });
    await page.addInitScript(() => {
      Object.defineProperty(navigator, 'clipboard', {value:{
        async writeText(text) {
          if (window.rejectCopy) throw Error();
          window.copied = text;
        },
      }});
    });
    page.setDefaultTimeout(5000);
    await page.goto(url);
    const input = page.locator('#phrase');
    const words = await page.evaluate(() => Object.keys(window.LAIU.words));
    assert.equal(words.length, 830);
    const read = () => input.evaluate(el => el.value.slice(el.selectionStart, el.selectionEnd));
    const fit = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
    assert.ok(await fit());
    for (const font of ['Hand', 'Compact', 'Script']) {
      await page.selectOption('#font', font);
      assert.ok(await page.evaluate(async font => {
        await document.fonts.ready;
        return [...document.fonts].some(f => f.family === font && f.status === 'loaded');
      }, font));
      for (let n=0; n<words.length; n+=240) {
        const batch = words.slice(n,n+240);
        const text = batch.join(' ');
        await input.fill(text);
        assert.equal(await page.textContent('#writing'), text);
        assert.equal(await page.locator('#writing .glyph').count(), batch.length);
        await page.click('#copy');
        assert.equal(await page.evaluate(() => window.copied), text);
      }
    }
    const original = 'И  ки ‹Dáňa [daːna]›.\nии та тэ у ки эм.';
    await input.fill(original);
    await page.locator('#items button').filter({hasText:/^ии$/u}).click();
    assert.equal(await read(), 'ии');
    await page.locator('#keys button').filter({hasText:/^а$/u}).click();
    assert.equal(await input.inputValue(), original.replace('ии', 'а'));
    await page.selectOption('#sample', {index:2});
    await page.click('#restore');
    assert.equal(await input.inputValue(), original.replace('ии', 'а'));
    await page.click('#clear');
    assert.equal(await input.inputValue(), '');
    await page.click('#restore');
    await page.evaluate(() => {window.rejectCopy=true;});
    await page.click('#copy');
    assert.equal(await read(), await input.inputValue());
    await page.click('summary');
    await page.setInputFiles('#terms', resolve('Корпус/pud-terms.tsv'));
    await page.waitForFunction(() => !document.getElementById('detach').hidden);
    await input.fill('вэну тумо коасам');
    const labels = () => page.innerText('#items');
    assert.match(await labels(), /Архивное значение PUD «возраст» снято/);
    assert.match(await labels(), /устало/);
    assert.match(await labels(), /орудия труда/);
    assert.match(await labels(), /год/);
    const upload = text => page.setInputFiles('#terms', {
      name:'probe.tsv', mimeType:'text/tab-separated-values', buffer:Buffer.from(text),
    });
    await upload('не те данные');
    await page.waitForFunction(() => document.getElementById('loadState').textContent.includes('не подключён'));
    assert.match(await labels(), /год/);
    await upload('форма\tзначение\nтипу\t<img src=x onerror=alert(1)>');
    await input.fill('типу');
    await page.waitForFunction(() => document.getElementById('items').textContent.includes('<img'));
    assert.equal(await page.locator('img').count(), 0);
    await page.click('#detach');
    assert.doesNotMatch(await labels(), /<img/);
    await input.fill('ииии. эт. «и та тэ у ки эм»');
    await page.check('#speech');
    assert.match(await labels(), /Вопрос внутри/);
    assert.equal(await page.locator('#items .error').count(), 2);
    await input.fill('и'.repeat(4097));
    assert.match(await page.textContent('#fatal'), /4096/);
    assert.equal((await input.inputValue()).length, 4097);
    await input.fill('а'.repeat(400));
    assert.ok(await fit());
    assert.deepEqual(errors, []);
    await page.close();
  }
  console.log('Без сети, 1180 и 360 px, три шрифта, 830 форм, выделение и копирование через заглушку, отказы и TSV.');
} finally {
  await browser.close();
}
