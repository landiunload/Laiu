// One argument tests the current reader. Two test the original pair of handouts.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (![3,4].includes(process.argv.length)) throw Error('Укажите Пересказ.html или обе исходные страницы');
async function independent(browser,file) {
  const page=await browser.newPage({offline:true,viewport:{width:320,height:710}});
  const url=pathToFileURL(file).href, errors=[];
  page.setDefaultTimeout(7500);
  page.on('pageerror',err=>errors.push(err.message));
  page.on('request',req=>{if (!req.url().startsWith(url) && !req.url().startsWith('data:')) errors.push(req.url());});
  await page.goto(url+'?lang=en#solo');
  assert.equal(await page.inputValue('#rangeSelect'),'solo');
  assert.equal(await page.locator('#group option').count(),20);
  await page.click('#practice summary');
  assert.match(await page.innerText('#coverage'),/633.*69.*298/);
  assert.doesNotMatch(await page.innerText('body'),/[а-яё]/i);
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
  for (const invalid of [' ', '=2', ' @a', '-3']) {
    await page.fill('#answer',invalid);
    assert.ok(await page.isDisabled('#checkAttempt'));
    assert.equal(await page.isVisible('#invalid'),!!invalid.trim());
  }
  await page.fill('#answer','My first reading.');
  await page.click('#lang');
  assert.equal(await page.inputValue('#answer'),'My first reading.');
  assert.ok(await page.isHidden('#fragment'));
  await page.click('#checkAttempt');
  assert.ok(await page.isVisible('#reading'));
  assert.ok(await page.locator('#answer').evaluate(el=>el.readOnly));
  await page.click('#lang');
  assert.doesNotMatch(await page.innerText('body'),/[а-яё]/i);
  await page.click('#sample button');
  assert.match(await page.innerText('#scopeHint'),/Atlas/);
  await page.click('#next');
  const inspected=await page.evaluate(()=>{
    const codes=[items[focused[0]][0]];
    for (let k=1;k<97;k++) {
      if (!$('guide').hidden || !$('gloss').hidden || !$('extras').hidden || !$('fragment').hidden ||
          !$('reading').hidden || $('meaning').textContent || !$('checkAttempt').disabled ||
          $('sample').querySelector('button:not(:disabled)') || !$('compareNumbers').hidden)
        throw Error('Early hint at '+k);
      const code=items[at][0];
      if (!hints[code] || [...$('sample').querySelectorAll('button')].some(w=>scope[w.dataset.form]!=='standard'))
        throw Error('Incorrect selection at '+k);
      codes.push(code);
      $('answer').value='Attempt '+k;
      $('answer').dispatchEvent(new Event('input'));
      $('checkAttempt').click();
      if ($('meaning').textContent!==' — '+hints[code].en || $('extras').querySelector('button'))
        throw Error('Wrong meaning or extra words at '+k);
      $('next').click();
    }
    return new Set(codes).size;
  });
  assert.equal(inspected,97);
  assert.ok(await page.isDisabled('#next'));
  assert.ok(await page.isDisabled('#gap'));
  assert.equal(await page.getAttribute('#progress','max'),'2');
  const [fileDownload]=await Promise.all([page.waitForEvent('download'),page.click('#save')]);
  const buffer=readFileSync(await fileDownload.path());
  assert.equal(buffer.toString('utf8').trim().split('\n').length,98);
  await page.reload();
  await page.setInputFiles('#file',{name:'data.tsv',mimeType:'text/tab-separated-values',buffer});
  await page.waitForFunction(()=>document.getElementById('notice').textContent.includes('97'));
  assert.equal(await page.inputValue('#rangeSelect'),'solo');
  assert.equal(await page.inputValue('#answer'),'My first reading.');
  assert.ok(await page.isVisible('#repeat'));
  assert.ok(await page.isHidden('#reading'));
  await page.selectOption('#rangeSelect','phrases');
  assert.ok(await page.isVisible('#fragment'));
  await page.selectOption('#rangeSelect','own');
  assert.ok(await page.isHidden('#fragment'));
  await page.goto(url+'?lang=ru#own');
  const counts=await page.evaluate(async()=>{
    const ordinary=new Set(['лэм','тумлэ','пум','тэпу']);
    let remaining=0, glossaryFree=0, noteFree=0;
    for (let n=0;n<1000;n++) {
      if (at!==n || !$('gloss').hidden || !$('fragment').hidden) throw Error('Bad prompt '+n);
      const cue=items[at][0];
      $('answer').value='Своими словами';
      $('answer').dispatchEvent(new Event('input'));
      $('checkAttempt').click();
      const use=new Set();
      for (const button of $('sample').querySelectorAll('button')) {
        const w=button.dataset.form;
        if (scope[w]==='standard') continue;
        button.click();
        if (ordinary.has(w)) {
          if ($('scopeHint').textContent!=='Слово из Атласа' || $('gloss').textContent!==w+' — '+practice.ordinary[w])
            throw Error('Redundant note '+w);
        } else {
          if ($('gloss').textContent!==w+' — '+words[w]) throw Error('Missing context '+w);
          use.add(w);
        }
      }
      const extras=[...$('extras').querySelectorAll('button')].map(e=>e.textContent);
      if (extras.join()!==[...use].join()) throw Error('Wrong list of additional words '+n);
      remaining+=extras.length;
      if (!extras.length) {
        glossaryFree++;
        if (!hints[cue]) noteFree++;
      }
      if (hints[cue] && $('meaning').textContent!==' — '+hints[cue].ru) throw Error('Missing hint '+n);
      $('next').click();
    }
    return {remaining,glossaryFree,noteFree};
  });
  assert.deepEqual(counts,{remaining:1287,glossaryFree:341,noteFree:226});
  assert.ok(await page.isDisabled('#next'));
  assert.ok(await page.isVisible('#credit'));
  await page.click('#lang');
  await page.evaluate(async()=>{
    for (const [w,word] of Object.entries(practice.ordinary)) {
      display(items.findIndex(([,form])=>form.split(/[\s.,?]/).includes(w)));
      const el=$('sample').querySelector('[data-form="'+w+'"]');
      el.click();
      await Promise.resolve();
      const expected=laiuRoman(w)+' — '+laiuTranslate(word);
      if ($('gloss').textContent!==expected || /[а-яё]/i.test(expected)) throw Error('Wrong English gloss '+w);
    }
    display(0);
    $('extras').querySelector('button').click();
  });
  assert.doesNotMatch(await page.innerText('body'),/[а-яё]/i);
  assert.match(await page.innerText('#scopeHint'),/reading|text/);
  assert.deepEqual(errors,[]);
  await page.close();
  console.log('Independent reading · 97 blind prompts · 1,000 checked · RU/EN · local TSV');
}
const browser = await chromium.launch({channel:'chrome',headless:true});
try {
  if (process.argv.length===3) await independent(browser,process.argv[2]);
  else for (const [file,name,count] of [[process.argv[2],'answers',1000],[process.argv[3],'usage',117]]) {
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
