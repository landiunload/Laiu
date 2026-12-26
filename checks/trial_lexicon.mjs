// Optional headless test against the file built by trial_lexicon.py --html.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (!process.argv[2]) throw Error('Укажите путь к собранному файлу');
const url = pathToFileURL(resolve(process.argv[2])).href;
const browser = await chromium.launch({channel:'chrome', headless:true});
try {
  for (const width of [1180, 360]) {
    const page = await browser.newPage({offline:true,viewport:{width,height:820}});
    const errors = [];
    page.on('pageerror', err => errors.push(err.message));
    page.on('request', req => { if (req.url() !== url) errors.push(req.url()); });
    page.setDefaultTimeout(5000);
    await page.goto(url);
    const query = page.locator('#query');
    const card = () => page.textContent('#detail');
    const title = () => page.textContent('#detail h2');
    const fit = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
    const initial = await title();
    assert.ok(initial && await fit());
    await page.click('#next');
    assert.notEqual(await title(),initial);
    await page.click('#prev');
    assert.equal(await title(),initial);
    await query.fill('ВЭНУ');
    assert.equal(await title(),'вэну');
    assert.match(await card(),/PUD · снято/);
    assert.match(await card(),/устало/);
    assert.match(await card(),/Заменённые строки PUD/);
    assert.match(await card(),/В новой редакции формы нет/);
    assert.equal(await page.locator('#detail details[open]').count(),0);
    assert.equal(await page.textContent('#detail .sentence'),'о мит ло вэну.');
    await query.fill('делать инъекцию?');
    assert.equal(await title(),'сивэ');
    assert.equal(await page.textContent('#detail .sentence'),'эмир сивэ лу?');
    await query.fill('сивэив');
    assert.match(await card(),/Пример отложен/);
    assert.equal(await page.locator('#detail .sentence').count(),0);
    await page.click('#reset');
    await page.selectOption('#check','counter');
    assert.equal(await title(),'пумэвэ');
    assert.match(await card(),/Контрпример/);
    await page.click('#reset');
    assert.ok(await fit());
    await query.fill('рамис');
    assert.equal(await title(),'рамис');
    const active = page.locator('#detail details[open] .row').filter({hasText:'738 · w01146099'});
    assert.equal(await active.count(),1);
    assert.match(await active.textContent(), /редакция · ядро/);
    const links = await active.locator('a').evaluateAll(nodes=>nodes.map(a=>decodeURI(a.href)));
    assert.ok(links.some(link=>link.endsWith('/Корпус/pud-binding.tsv#L3')));
    assert.ok(links.some(link=>link.endsWith('/Корпус/pud-back-binding.tsv#L3')));
    assert.equal(await page.locator('#detail details:not([open]) .row').filter({hasText:'738 · w01146099'}).count(),3);
    assert.ok(await fit());
    await query.fill('рядом с');
    await page.selectOption('#source','EXPR');
    assert.equal(await title(),'лэмэ');
    await page.getByRole('button',{name:'лав',exact:true}).click();
    assert.equal(await title(),'лав');
    assert.match(await card(),/Реплика 002Б/);
    assert.match(await card(),/отдельно и в паре/);
    await query.fill('мику');
    assert.match(await card(),/Вариант для сравнения · вииу/);
    await page.click('#reset');
    await page.selectOption('#check','atlas');
    await query.fill('мури');
    assert.equal(await title(),'мури');
    assert.match(await card(),/Атлас · канон/);
    assert.match(await card(),/PUD · расширение/);
    assert.ok(await fit());
    await query.fill('слова нет в списке');
    assert.match(await card(),/Ничего не найдено/);
    await page.click('#reset');
    await page.selectOption('#check','revised');
    assert.match(await card(),/редакция/);
    assert.ok(await fit());
    await page.click('#reset');
    await query.fill('нЭпо');
    assert.equal(await title(),'нэпо');
    await query.fill('сул');
    assert.match(await card(),/сули → сул и/);
    assert.ok(await fit());
    const rendered = await page.evaluate(() => {
      let count = 0;
      const input = document.getElementById('query');
      const data = JSON.parse(document.getElementById('data').textContent);
      for (const w of Object.keys(data.entries)) {
        input.value = w;
        input.dispatchEvent(new Event('input'));
        if (document.querySelector('#detail h2').textContent !== w) throw Error(w);
        if (Array.from(document.querySelectorAll('#detail a')).some(a => !a.href.startsWith('https://github.com/landiunload/Laiu/blob/main/'))) throw Error(w);
        if (document.getElementById('detail').textContent.includes('undefined')) throw Error(w);
        const e = data.entries[w];
        const pairs = data.comparisons.filter(([keys])=>keys.includes(w)).flatMap(([,a,b])=>[a,b]);
        const expected = [...pairs,e.example?.[0], e.usage?.text].filter(Boolean);
        for (const selector of ['.sentence','blockquote']) {
          const texts = Array.from(document.querySelectorAll('#detail '+selector), n=>n.textContent);
          if (JSON.stringify(texts)!==JSON.stringify(expected)) throw Error(selector+' '+w);
        }
        count++;
      }
      return count;
    });
    assert.equal(rendered,1679);
    await query.fill('рамис');
    await page.click('#lang');
    assert.equal(await title(),'ramis');
    assert.deepEqual(await active.locator('a').evaluateAll(nodes=>nodes.map(a=>decodeURI(a.href))),links);
    assert.match(await active.textContent(), /Corpus\/pud-binding\.tsv:3/);
    await query.fill('[vɛ.nu]');
    assert.equal(await title(),'venu');
    assert.equal(await page.textContent('#detail blockquote'),'o mit lo venu.');
    assert.equal(await page.textContent('#detail .sentence'),'о мит ло вэну.');
    await query.fill('/ɾa.mis/');
    assert.equal(await title(),'ramis');
    await query.fill('puː.von');
    assert.equal(await title(),'puuvon');
    await query.fill('puvon');
    assert.equal(await title(),'puvon');
    await page.click('#byEar');
    assert.equal(await page.inputValue('#check'),'byEar');
    assert.equal(await page.locator('#items button').count(),15);
    assert.equal(await page.locator('details.compare[open]').count(),1);
    assert.ok(await fit());
    await page.click('#byEar');
    assert.equal(await page.inputValue('#check'),'');
    await query.fill('mirek');
    await page.click('#byEar');
    assert.equal(await title(),'mirek');
    assert.equal(await query.inputValue(),'mirek');
    assert.doesNotMatch(await card(),/Needs a contrast in real speech/i);
    const first = page.locator('.compare .pair').first();
    assert.deepEqual(await first.locator('blockquote').allTextContents(),
      ['i mukos lo mirek.', 'i mukos lo ka mirek.']);
    assert.equal(await first.locator('.listen:visible').count(),2);
    assert.ok(await first.locator('details p').isHidden());
    await first.locator('summary').click();
    assert.match(await first.innerText(), /I was selling a bond/);
    await page.click('#lang');
    assert.match(await first.innerText(), /я продавал на рынке облигацию/);
    assert.doesNotMatch(await card(), /Нужен контраст в живой фразе/);
    await page.click('#byEar');
    assert.equal(await query.inputValue(),'mirek');
    await page.click('#lang');
    assert.ok(await fit());
    await query.fill('leme');
    await page.getByRole('button',{name:'lav',exact:true}).click();
    assert.equal(await title(),'lav');
    assert.equal(await query.inputValue(),'lav');
    assert.ok(await fit());
    if (width === 1180) {
      const read = await page.evaluate(async () => {
        const q = document.getElementById('query'), detail = document.getElementById('detail');
        const data = JSON.parse(document.getElementById('data').textContent);
        const words = Object.keys(data.entries);
        for (const w of words) {
          const entry = data.entries[w], latin = window.laiuRoman(w);
          for (const term of new Set([latin, entry.sound])) {
            q.value = term;
            q.dispatchEvent(new Event('input'));
            if (detail.querySelector('h2').textContent !== latin) throw Error(term+' → '+w);
          }
          await Promise.resolve();
          const pairs = data.comparisons.filter(([keys])=>keys.includes(w)).flatMap(([,a,b])=>[a,b]);
          const spoken = [w,...pairs,entry.example?.[0],entry.usage?.text].filter(Boolean);
          const controls = Array.from(detail.querySelectorAll('.native + button.listen'),
            b=>b.previousElementSibling.dataset.utterance);
          if (JSON.stringify(controls)!==JSON.stringify(spoken) ||
              detail.querySelectorAll('[data-utterance]').length!==spoken.length) throw Error('audio '+w);
          const examples = spoken.slice(1).map(window.laiuRoman);
          const lines = Array.from(detail.querySelectorAll('blockquote'),p=>p.textContent);
          if (JSON.stringify(lines)!==JSON.stringify(examples)) throw Error('examples '+w);
          for (const el of document.querySelectorAll('main *:not(.native)')) {
            for (const n of el.childNodes) if (n.nodeType===3 && /[а-яё]/i.test(n.data)) throw Error(w+' · '+n.data);
            for (const attr of ['title','aria-label']) if (/[а-яё]/i.test(el.getAttribute(attr))) throw Error(w+' · '+attr);
          }
        }
        return words.length;
      });
      assert.equal(read,rendered);
    }
    await query.fill('venu');
    await page.click('#lang');
    assert.equal(await title(),'вэну');
    assert.equal(await page.textContent('#detail blockquote'),'о мит ло вэну.');
    assert.deepEqual(errors,[]);
    console.log(width,rendered,'карточек · без сети');
    await page.close();
  }
} finally {
  await browser.close();
}
