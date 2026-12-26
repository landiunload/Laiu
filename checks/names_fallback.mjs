// Из корня проекта — node checks/names_fallback.mjs
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {after, test} from 'node:test';
import {assertWriting} from './lettering.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const browser = await chromium.launch({channel: 'chrome', headless: true});
after(() => browser.close());

for (const mode of ['обычная загрузка', 'нет данных Extended', 'отказ шрифта Extended']) {
  test(mode, async t => {
    const page = await browser.newPage();
    t.after(() => page.close());
    const errors = [];
    page.on('pageerror', error => errors.push(error.message));
    if (mode === 'нет данных Extended') {
      await page.addInitScript(() => Object.defineProperty(window, 'laiuExtended', {set() {}}));
    } else if (mode === 'отказ шрифта Extended') {
      await page.addInitScript(() => {
        const load = FontFace.prototype.load;
        FontFace.prototype.load = function() {
          if (this.family.includes('Extended')) return Promise.reject(Error('Extended недоступен'));
          return load.call(this);
        };
      });
    }
    await page.goto(new URL('../Письмо/Имена.html', import.meta.url).href);
    const normal = mode === 'обычная загрузка';
    if (normal) await page.waitForFunction(() => [...document.fonts].some(f => f.family.includes('Extended')));
    const first = '#extended-result .extended-letter:first-child';
    await page.fill('#name', 'Гая');
    await page.fill('#ipa', normal ? '[g]' : '[ɡ]');
    assert.ok(await page.isVisible('#extended-preview'), 'Доступен образец Bloom');
    await assertWriting(page, first, 'BloomNarrow', 1);
    assert.equal(await page.isDisabled('#ipaFace option[value="extended"]'), !normal);
    if (normal) {
      const {glyphs, joined} = await page.evaluate(() => {
        const {glyphs, joined} = window.laiuExtended;
        return {glyphs, joined};
      });
      const all = [...glyphs, ...joined, 'g'];
      await page.fill('#ipa', all.join(' '));
      assert.deepEqual(await page.locator('#extended-result .extended-letter').allTextContents(), all);
    }
    await page.selectOption('#ipaFace', 'mono');
    const ipa = 'gɡat͡ʃt͜ʃãq';
    await page.fill('#ipa', '[' + ipa + ']');
    assert.equal(await page.inputValue('#ipaFace'), 'mono');
    await assertWriting(page, first, 'MonoNarrow', 1);
    assert.deepEqual(await page.locator('#extended-result .extended-letter').allTextContents(),
      ['g', 'ɡ', 'a', 't͡ʃ', 't͜ʃ']);
    if (normal) {
      await page.selectOption('#ipaFace', 'extended');
      await assertWriting(page, '#extended-result .extended-letter:nth-child(2)', 'Extended', 1);
    }
    assert.equal(await page.textContent('#extended-result'), ipa);
    assert.equal(await page.inputValue('#result'), '‹Гая [' + ipa + ']›');
    for (const invalid of ['', 'ãq', '[g]]']) {
      await page.fill('#ipa', invalid);
      assert.ok(await page.isHidden('#extended-preview'));
    }
    assert.equal(await page.inputValue('#result'), '');
    assert.ok(await page.isDisabled('#copy'));
    assert.deepEqual(errors, []);
  });
}
