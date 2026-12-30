// Exercise Lia independently with the course keyboard and the real offline voice bank.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root = resolve(process.argv[2] || 'docs');
const lesson = pathToFileURL(resolve(root, 'Неделя.html')).href;
const browser = await chromium.launch({channel: 'chrome', headless: true});
try {
  for (const lang of ['ru', 'en']) {
    const errors = [];
    const page = await browser.newPage({offline: true, viewport: {width: 320, height: 850}});
    page.setDefaultTimeout(7500);
    page.on('pageerror', err => errors.push(err.message));
    page.on('request', req => { if (/^https?:/.test(req.url())) errors.push(req.url()); });
    // The lesson owns the dialogue and its audio. Keep its actual layout and
    // remount the published component with observers for speech and completion.
    await page.goto(lesson + '?lang=' + lang + '#pal');
    const main = page.locator('#pal');
    assert.equal(await main.getByRole('button').innerText(), lang === 'ru' ? 'Позвать Лию' : 'Talk to Lia');
    await main.evaluate(area => {
      const en = document.documentElement.lang === 'en';
      const pal = window.LaiuPal;
      window.log = {done:0, played:[], end:''};
      for (const clip of pal.clips) {
        if (!window.laiuClips[clip]) throw Error('Missing audio ' + clip);
      }
      pal.mount(area, {
        en, form: en ? window.laiuRoman : String,
        done() { window.log.done++; },
        say(line) {
          window.log.played.push(line);
          if (window.log.played.length === 1) window.laiuVoice.playBlind(line, state => {window.log.end = state;});
        }
      });
    });
    const input = main.locator('input');
    const send = async line => { await input.fill(line); await input.press('Enter'); };
    const latest = () => page.evaluate(() => window.log.played.at(-1));
    const reset = main.getByRole('button', {name: lang === 'ru' ? 'Начать заново' : 'Start over'});
    assert.deepEqual(await page.evaluate(() => window.log.played), []);
    await main.getByRole('button').click();
    await page.waitForFunction(() => window.log.end !== '');
    assert.equal(await page.evaluate(() => window.log.end), 'ended');
    const hello = 'мали, эмкуа ки лу?';
    assert.equal(await latest(), hello);
    await send('male, mo rolu mit to.');
    assert.equal(await latest(), hello);
    await send('ли.');
    assert.equal(await latest(), 'малэ, мо ролу мит то.');
    assert.equal(await input.inputValue(), 'ли.');
    assert.equal(await main.locator('li').count(), 0);
    await main.locator('form summary').click();
    await main.locator('form details button').first().click();
    assert.equal(await input.inputValue(), lang === 'en' ? 'tiv.' : 'тив.');
    await input.press('Enter');
    await send('ЛА, малэ!');
    assert.equal(await latest(), 'эмлу ила ки лу?');
    await send('NU');
    assert.match(await main.getByRole('status').innerText(), lang === 'en' ? /moon/ : /луна/);
    await send('NUU.');
    await send('li, malu.');
    assert.equal(await latest(), 'малу.');
    assert.equal(await main.locator('li').count(), 4);
    if (lang === 'en') assert.doesNotMatch(await main.innerText(), /[а-яё]/iu);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));

    // Walk every branch by way of the UI, not by inspecting the implementation.
    const paths = await main.evaluate(area => {
      const button = area.lastElementChild;
      const ask = (expected, answer) => {
        if (window.log.played.at(-1) !== expected) throw Error('Expected ' + expected);
        if (!answer) return;
        area.querySelector('input').value = answer;
        area.querySelector('form').requestSubmit();
      };
      let count = 0;
      for (const place of ['тив','или','там']) {
        for (const join of place === 'там' ? [false] : [true,false]) {
          for (const back of join ? [false] : [false,true]) {
            const times = back ? ['лулу','нуу','тумлэ','тумлу'] : join ? ['лулу','нуу'] : [''];
            for (const time of times) {
              for (const drink of [true,false]) {
                button.click();
                if (area.querySelector('li')) throw Error('Previous plan leaked');
                ask('мали, эмкуа ки лу?', 'и ки лу куа ' + place);
                if (place !== 'там') ask('и тал ки лан а эм?', join ? 'а тал ки лан и' : 'ли');
                if (!join) ask('а роки лу эм?', back ? 'и роки лу' : 'и ли роки лу');
                if (time) ask(join ? 'эмлу ила ки лу?' : 'эмлу а роки лу?', time);
                ask('а ми ил эм?', drink ? 'и ми ил' : 'и ли ми ил');
                ask(drink ? 'и му лу ил куа а.' : 'малу.');
                area.querySelector('form').requestSubmit();
                if (window.log.done !== 1 + ++count) throw Error('Incorrect completion count');
              }
            }
          }
        }
      }
      return count;
    });
    assert.equal(paths, 38);
    await reset.click();
    assert.equal(await latest(), hello);
    assert.deepEqual(errors, []);
    await page.close();
  }
} finally {
  await browser.close();
}
console.log('Lia · 38 walking plans in both languages, offline audio, repair and boundaries');
