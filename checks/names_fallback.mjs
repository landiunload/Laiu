// Из корня проекта — node checks/names_fallback.mjs
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {after, test} from 'node:test';
import {assertWriting} from './lettering.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const browser = await chromium.launch({channel: 'chrome', headless: true});
after(() => browser.close());

// The page must cover the entire former repertoire without loading its font.
const reference = readFileSync(new URL('../Письмо/Расширение.js', import.meta.url), 'utf8');
const {glyphs, joined} = JSON.parse(reference.slice(reference.indexOf('{'), reference.lastIndexOf('}') + 1));
const all = [...glyphs, ...joined, 'g'];
const faces = {bloom:'BloomNarrow', mono:'MonoNarrow'};
for (const absent of [[], ['bloom'], ['mono'], ['bloom','mono']]) {
  test(absent.length ? 'Отказ ' + absent.join(', ') : 'Оба шрифта Studio', async t => {
    const page = await browser.newPage({viewport:{width:360,height:795}});
    t.after(() => page.close());
    const errors = [];
    page.on('pageerror', error => errors.push(error.message));
    for (const id of absent) await page.route('**/Laiu' + faces[id] + '-Regular.ttf', route => route.abort());
    await page.goto(new URL('../Письмо/Имена.html', import.meta.url).href);
    assert.deepEqual(await page.locator('#ipaFace option').allTextContents(), [
      'Печатный · Bloom Narrow', 'Табличный · Mono Narrow',
    ]);
    assert.ok(await page.evaluate(() => !window.laiuExtended && ![...document.fonts].some(f => f.family.includes('Extended'))));
    await page.fill('#name', 'Гая');
    const selector = '#extended-result .extended-letter';
    for (const [id, family] of Object.entries(faces)) {
      await page.fill('#ipa', all.join(' '));
      await page.selectOption('#ipaFace', id);
      assert.equal(await page.inputValue('#ipaFace'), id);
      assert.ok(await page.isVisible('#extended-preview'));
      assert.deepEqual(await page.locator(selector).allTextContents(), all);
      await page.evaluate(() => document.fonts.ready);
      if (absent.includes(id)) {
        const cdp = await page.context().newCDPSession(page);
        await cdp.send('DOM.enable');
        await cdp.send('CSS.enable');
        const {root} = await cdp.send('DOM.getDocument');
        const {nodeId} = await cdp.send('DOM.querySelector', {nodeId:root.nodeId, selector});
        const {fonts} = await cdp.send('CSS.getPlatformFontsForNode', {nodeId});
        assert.ok(fonts.length && fonts.every(f => !f.isCustomFont));
        await cdp.detach();
      } else {
        await assertWriting(page, '#extended-result', family, all.length);
      }
      const ipa = 'gɡat͡ʃt͜ʃãq';
      await page.fill('#ipa', '[' + ipa + ']');
      assert.deepEqual(await page.locator(selector).allTextContents(), ['g', 'ɡ', 'a', 't͡ʃ', 't͜ʃ']);
      assert.equal(await page.textContent('#extended-result'), ipa);
      assert.equal(await page.inputValue('#result'), '‹Гая [' + ipa + ']›');
    }
    await page.click('#lang');
    assert.equal(await page.textContent('h1'), 'Names in Laiu');
    assert.equal(await page.getAttribute('#ipaChart img', 'src'), 'Имена.svg#en');
    assert.equal(await page.getAttribute('#ipaChart a', 'href'), 'Имена.svg#en');
    assert.equal(await page.inputValue('#result'), '‹Гая [gɡat͡ʃt͜ʃãq]›');
    const spelling = await page.inputValue('#ipa');
    for (const [query, expected] of [
      ['stress',['ˈ','ˌ']],['PRIMARY STRESS',['ˈ']],['secondary stress',['ˌ']],
      ['schwa',['ə']],['tap',['ɾ']],['flap',['ɾ']],['length',['ː']],
      ['glottal stop',['ʔ']],['syllable boundary',['.']],['rising tone',['˩˥']],
      ['palatalization',['ʲ']],['aspiration',['ʰ']],['tie bar',['◌͡']],
      ['velar nasal',['ŋ']],['voiced th',['ð']],['th',['θ','ð']],['ng',['ŋ']],
      ['ʔ',['ʔ']],['гортанная смычка',['ʔ']],['ударение',['ˈ','ˌ']],['шва',['ə']],
      ['definitely absent',[]],
    ]) {
      await page.fill('#search', query);
      assert.deepEqual(await page.locator('#groups button').allTextContents(),expected,query);
      assert.equal(await page.isVisible('#noSounds'),!expected.length);
    }
    assert.equal(await page.inputValue('#ipa'),spelling);
    assert.equal(await page.getAttribute('#extended-result','aria-hidden'), 'true');
    await page.fill('#search', 'sh');
    const sound = page.locator('#groups button').first();
    assert.equal(await sound.getAttribute('aria-label'), 'Insert ʃ');
    await sound.click();
    assert.match(await page.textContent('#sound-tip'), /English sh/);
    await page.click('#lang');
    assert.match(await page.textContent('#sound-tip'), /английского sh/);
    assert.equal(await page.getAttribute('#ipaChart img', 'src'), 'Имена.svg');
    assert.equal(await page.getAttribute('#ipaChart a', 'href'), 'Имена.svg');
    for (const invalid of ['', 'ãq', '[g]]']) {
      await page.fill('#ipa', invalid);
      assert.ok(await page.isHidden('#extended-preview'));
    }
    assert.equal(await page.inputValue('#result'), '');
    assert.ok(await page.isDisabled('#copy'));
    assert.deepEqual(errors, []);
  });
}
