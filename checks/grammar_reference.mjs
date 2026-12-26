// Открыть локальную статическую страницу без сервера и доступа к сети.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (!process.argv[2]) throw Error('Укажите путь к справочнику HTML');
const file = pathToFileURL(process.argv[2]).href;
const browser = await chromium.launch({channel:'chrome', headless:true, args:['--mute-audio']});
try {
  for (const width of [1180, 360]) {
    const page = await browser.newPage({offline:true, viewport:{width, height:820}});
    const errors = [];
    page.setDefaultTimeout(4000);
    page.on('pageerror', err => errors.push(err.message));
    page.on('request', req => {
      if (req.url().split('#')[0] !== file) errors.push(req.url());
    });
    await page.goto(file);
    const query = page.locator('#query');
    const visible = () => page.locator('article:visible').evaluateAll(nodes => nodes.map(n => n.id));
    const fits = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
    const target = async id => {
      await page.waitForURL(file + '#' + id);
      await page.waitForFunction(id => {
        const rect = document.getElementById(id).getBoundingClientRect();
        return rect.top >= document.getElementById('tools').getBoundingClientRect().bottom - 2
          && rect.top < innerHeight;
      }, id);
    };
    assert.equal((await visible()).length, 45);
    assert.equal(await page.locator('#empty').isVisible(), false);
    assert.equal(await page.locator('.form').count(), 138);
    assert.ok(await fits());
    await query.fill('И   ли лип КИ.');
    assert.deepEqual(await visible(), ['ability']);
    await query.press('Enter');
    await target('ability');
    await page.check('#words-ability');
    assert.deepEqual(await page.locator('#ability dl').first().locator('dt').allTextContents(),
      ['и', 'ли', 'лип', 'ки']);
    assert.equal(await page.locator('#ability dl:visible').count(), 2);
    await page.click('#ability summary');
    assert.match(await page.innerText('#ability details'), /Вторую/);
    await page.click('#ability .source');
    await target('src-ability');
    await page.click('#src-ability a');
    await target('ability');
    await query.fill('отрицание');
    assert((await visible()).includes('quantity'));
    await query.fill('эм эт');
    assert((await visible()).includes('nested'));
    await query.fill('тэ … эт');
    assert((await visible()).includes('fear'));
    await query.fill('самый тихий морской прибой');
    assert.deepEqual(await visible(), []);
    assert(await page.locator('#empty').isVisible());
    await page.click('#reset');
    assert.equal((await visible()).length, 45);
    await query.fill('нонки');
    assert.deepEqual(await visible(), ['short-phase']);
    await page.check('#words-short-phase');
    assert.match(await page.innerText('#short-phase'), /Краткая запись · перестать идти/);
    assert.ok(await fits());
    await query.fill('');
    assert.equal((await visible()).length, 45);
    await page.selectOption('#mode','rule');
    assert.equal((await visible()).length, 43);
    await page.selectOption('#mode','trial');
    assert.deepEqual(await visible(), ['experiment-only','experiment-feelings']);
    if (width < 850) await page.click('#toc summary');
    await page.click('nav a[href="#experiment-feelings"]');
    await target('experiment-feelings');
    await page.check('#words-experiment-feelings');
    assert.ok(await fits());
    await page.click('#experiment-feelings .up');
    await page.waitForSelector('#toc nav:visible');
    await page.selectOption('#mode','all');
    // Check every quote and every single word. Long vowels must remain distinct.
    const failures = await page.evaluate(() => {
      const bad = [];
      const field = document.getElementById('query');
      const rows = [...document.querySelectorAll('article')].map(a => ({
        a, forms:[...a.querySelectorAll('.form')].map(el => el.textContent),
        words:[...a.querySelectorAll('dt')].map(el => el.textContent)
      }));
      const find = value => {
        field.value = value;
        field.dispatchEvent(new Event('input'));
        return rows.filter(r=>!r.a.hidden).map(r=>r.a.id).join(',');
      };
      const compare = source => {
        const expected = find(source);
        const latin = window.laiuRoman(source);
        const ipa = latin.replaceAll('e','ɛ').replaceAll('r','ɾ');
        const long = ipa.replace(/([aɛiou])\1/g,'$1ː');
        for (const term of new Set([latin,ipa,long])) {
          if (find(term) !== expected) bad.push([source,term]);
        }
      };
      for (const {a,forms} of rows) {
        for (const form of forms) {
          find(form);
          if (a.hidden) bad.push(form);
          compare(form);
        }
      }
      for (const word of new Set(rows.flatMap(r => r.words))) {
        find(word);
        for (const {a,words} of rows) if (a.hidden === words.includes(word)) bad.push([word,a.id]);
        compare(word);
      }
      find('');
      return bad;
    });
    assert.deepEqual(failures, []);
    const examples = page.locator('.form,dt,q,mark');
    const original = await examples.allTextContents();
    const forms = page.locator('article .form');
    const source = await forms.allTextContents();
    const reading = () => page.locator('#ability .reading').first().ariaSnapshot();
    assert.match(await reading(),/text: и ли лип ки/);
    const latin = await page.evaluate(lines=>lines.map(window.laiuRoman),source);
    assert.deepEqual(await forms.evaluateAll(nodes=>nodes.map(el=>el.dataset.utterance)),source);
    const untranslated = await page.evaluate(() => {
      const missing = new Set();
      const check = s => {
        if (/[а-яё]/i.test(s) && window.laiuTranslate(s) === s) missing.add(s.trim());
      };
      for (const el of document.querySelectorAll('title,body *')) {
        if (el.closest('script,style,[translate=no],.form,dt,q,mark')) continue;
        for (const child of el.childNodes) if (child.nodeType === 3) check(child.data);
        for (const attr of ['aria-label','placeholder','title','data-tags']) {
          if (el.hasAttribute(attr)) check(el.getAttribute(attr));
        }
      }
      return [...missing];
    });
    assert.deepEqual(untranslated, []);
    await page.click('#lang');
    assert.equal(await page.title(), 'Laiu reference');
    assert.equal(await page.innerText('#count'), '45 of 45');
    assert.equal(await query.getAttribute('placeholder'), 'Rule, word or phrase');
    assert.match(await page.textContent('#ability .check p'), /The second/);
    assert.deepEqual(await forms.allTextContents(), source);
    assert.deepEqual(await page.locator('.keyboard').allTextContents(), latin);
    assert.equal(await page.locator('.keyboard:visible').count(),138);
    assert.equal(await page.locator('.form[aria-hidden=true]').count(),138);
    assert.doesNotMatch(await reading(),/[а-яё]/i);
    assert.match(await reading(),/text: i li lip ki/);
    assert.match(await reading(),/button "Listen · i li lip ki/);
    assert.equal(await page.textContent('#ability .keyboard'),'i li lip ki');
    assert.equal(await page.textContent('#src-ability q'),'i li lip ki');
    assert.deepEqual(await page.locator('#ability dl').first().locator('dt').allTextContents(),
      ['i','li','lip','ki']);
    await page.uncheck('#script');
    assert.equal(await page.locator('.keyboard:visible').count(),0);
    assert.equal(await page.locator('.form[aria-hidden=true]').count(),0);
    assert.match(await reading(),/mark: lip/);
    assert.deepEqual(await forms.allTextContents(), latin);
    assert.equal(await page.textContent('#ability mark'),'li');
    assert.deepEqual(await forms.evaluateAll(nodes=>nodes.map(el=>el.dataset.utterance)),source);
    const leftovers = await page.evaluate(()=>{
      // The global language switch names its destination in that language.
      const text = [...document.querySelectorAll('body *')].filter(el=>!el.closest('script,style,noscript,#lang'));
      return text.flatMap(el=>[el.title,el.getAttribute('aria-label'),el.getAttribute('placeholder'),
        ...[...el.childNodes].filter(c=>c.nodeType===3).map(c=>c.data)]).filter(s=>s&&/[а-яё]/i.test(s)).slice(0,5);
    });
    assert.deepEqual(leftovers,[]);
    await query.fill('I LI LIP KI.');
    assert.deepEqual(await visible(),['ability']);
    await query.fill('tɛ … ɛt');
    assert((await visible()).includes('fear'));
    await query.fill('[kiːv]');
    assert.ok((await visible()).length>0);
    await page.check('#script');
    assert.deepEqual(await forms.allTextContents(),source);
    for (const term of ['ability','способность']) {
      await query.fill(term);
      assert.deepEqual(await visible(), ['ability','modal','timing']);
      assert.equal(await page.innerText('#count'), '3 of 45');
    }
    await query.fill('и ли лип ки');
    assert.deepEqual(await visible(), ['ability']);
    await query.fill('nothing to match here');
    assert.equal(await page.innerText('#empty h2'), 'No matches');
    await page.click('#reset');
    assert.ok(await fits());
    await query.fill('negation');
    assert((await visible()).includes('quantity'));
    await page.click('#lang');
    assert.equal(await page.title(), 'Справочник Laiu');
    assert((await visible()).includes('quantity'));
    assert.deepEqual(await examples.allTextContents(), original);
    assert.deepEqual(errors, []);
    console.log(width, 'px · поиск, фильтры, цитаты, переходы и ответы проверены');
    await page.close();
  }
  const staticPage = await browser.newPage({offline:true, javaScriptEnabled:false, viewport:{width:360,height:740}});
  await staticPage.goto(file);
  assert.equal(await staticPage.locator('#tools').isVisible(), false);
  assert.equal(await staticPage.locator('article:visible').count(), 45);
  await staticPage.check('#words-nested');
  assert.equal(await staticPage.locator('#nested .words:visible').count(), 2);
  await staticPage.click('#nested summary');
  assert(await staticPage.locator('#nested details p').isVisible());
  console.log('Без JavaScript · статьи, разбор и самопроверка доступны');
} finally {
  await browser.close();
}
