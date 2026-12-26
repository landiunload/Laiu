// Передайте пути к собранным страницам «Пересказ» и «Реплики» в этом порядке.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (process.argv.length !== 4) throw Error('Укажите пути к Пересказ.html и Реплики.html');
const browser = await chromium.launch({channel:'chrome',headless:true});
try {
  for (const [file,name,count] of [[process.argv[2],'answers',1000],[process.argv[3],'usage',117]]) {
    const page = await browser.newPage({offline:true,viewport:{width:320,height:668}});
    page.setDefaultTimeout(5000);
    const errors = [];
    page.on('pageerror',err=>errors.push(err.message));
    await page.goto(pathToFileURL(file).href+'?lang=en');
    const [code,form] = await page.evaluate(()=>JSON.parse(document.getElementById('data').textContent).items[0]);
    assert.equal(await page.textContent('#sample'),form);
    await page.click('#sample button');
    await page.fill('#answer','My own words.');
    const hint = await page.textContent('#gloss');
    assert.doesNotMatch(hint,/[а-яё]/i);
    await page.uncheck('#native');
    assert.equal(await page.textContent('#sample'),await page.evaluate(s=>window.laiuRoman(s),form));
    assert.equal(await page.textContent('#gloss'),hint);
    await page.click('#lang');
    assert.equal(await page.textContent('#sample'),form);
    await page.click('#lang');
    assert.equal(await page.textContent('#gloss'),hint);
    assert.equal(await page.inputValue('#answer'),'My own words.');
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));

    const [download] = await Promise.all([page.waitForEvent('download'),page.click('#save')]);
    assert.equal(download.suggestedFilename(),'Laiu-'+name+'-EN-1.tsv');
    const buffer = readFileSync(await download.path());
    assert.deepEqual(buffer.toString('utf8').trim().split(/\r?\n/),
      ['code\tform\treading',[code,form,'My own words.'].join('\t')]);
    await page.reload();
    await page.setInputFiles('#file',{name:'data.tsv',mimeType:'text/tab-separated-values',buffer});
    await page.waitForFunction(()=>document.querySelector('#step').textContent==='Message 2');
    await page.click('#prev');
    assert.equal(await page.inputValue('#answer'),'My own words.');
    await page.uncheck('#native');
    const totals = await page.evaluate(async () => {
      const {items,words} = JSON.parse(document.getElementById('data').textContent);
      const sample = document.getElementById('sample'), hint = document.getElementById('gloss');
      const native = document.getElementById('native'), seen = new Set();
      for (const [i,[code,item]] of items.entries()) {
        if (i) document.getElementById('next').click();
        if (sample.textContent!==window.laiuRoman(item)) throw Error(code+' · Latin');
        native.click();
        if (sample.textContent!==item) throw Error(code+' · Laiu');
        for (const b of sample.querySelectorAll('button')) {
          const word = b.textContent, reading = window.laiuRoman(word);
          if (b.getAttribute('aria-label')!==reading) throw Error(code+' · '+reading);
          if (seen.has(word)) continue;
          seen.add(word);
          b.click();
          await Promise.resolve();
          const expected = reading+' — '+window.laiuTranslate(words[word]);
          if (hint.textContent!==expected || /[а-яё]/i.test(hint.textContent)) throw Error(code+' · '+hint.textContent);
        }
        native.click();
      }
      return {items:items.length,keys:Object.keys(words).length,checked:seen.size};
    });
    assert.equal(totals.items,count);
    assert.equal(totals.checked,totals.keys);
    assert.deepEqual(errors,[]);
    console.log(name,totals.items,'сообщений ·',totals.checked,'подсказок · TSV');
    await page.close();
  }
} finally {
  await browser.close();
}
