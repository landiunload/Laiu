// From project root: node checks/core_input.mjs [path to the release root].
// Without an argument use only the generated files in a fresh temporary folder.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {copyFileSync, mkdtempSync, mkdirSync, rmSync, writeFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {tmpdir} from 'node:os';
import {dirname, resolve, sep} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {assertWriting} from './lettering.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const python = process.env.PYTHON || (process.platform === 'win32' ? 'py' : 'python3');
const kit = process.argv[2];
const runner = fileURLToPath(new URL('./test_core_input.py', import.meta.url));
const {files, cases} = JSON.parse(execFileSync(python,
  ['-X', 'utf8', runner, '--manifest', ...(kit ? ['--existing'] : [])],
  {encoding:'utf8', maxBuffer:16*1024*1024, windowsHide:true}));
const temp = kit ? null : mkdtempSync(resolve(tmpdir(), 'laiu-input-'));
const root = resolve(kit || temp);
const url = name => pathToFileURL(resolve(root, name)).href;
const entry = url('Письмо/Проверка.html');
const errors = [];
let browser;

async function audit(lang) {
  const page = await browser.newPage({offline:true,viewport:{width:lang === 'en' ? 360 : 1160,height:840}});
  page.setDefaultTimeout(7500);
  page.on('pageerror', err => errors.push(err.message));
  page.on('requestfailed', req => errors.push(req.url()));
  page.on('request', req => {
    if (!req.url().startsWith('file:') && !req.url().startsWith('data:')) errors.push(req.url());
  });
  const locale = '?lang=' + lang;
  const en = lang === 'en';
  const phrase = page.locator('#phrase');
  const status = () => page.getAttribute('#syntaxTitle','data-state');
  const input = async text => phrase.fill(en ? await page.evaluate(x => window.laiuRoman(x), text) : text);
  const links = await (async () => {
    await page.goto(url('Справочник.html') + locale);
    return page.locator('a[href*="#example="]').evaluateAll(nodes => nodes.map(n => n.href));
  })();
  assert.equal(links.length, 134);
  // A fresh tab is the reference's target. A hash change on a tab in use
  // intentionally must not overwrite an unfinished edit.
  let groups = 0;
  for (const [i, href] of links.entries()) {
    const target = new URL(href);
    assert.equal(target.origin + target.pathname, new URL(entry).origin + new URL(entry).pathname);
    if (en) assert.equal(target.searchParams.get('lang'),'en');
    assert.equal(decodeURIComponent(target.hash.slice('#example='.length)), cases.quotes[i]);
    target.searchParams.set('case',i);
    await page.goto(target.href);
    const row = await page.evaluate(text => ({
      value:document.getElementById('phrase').value,
      expected:window.laiuLocal(text),
      state:document.getElementById('syntaxTitle').dataset.state,
      errors:document.querySelectorAll('#items .error').length,
      visible:document.getElementById('syntaxPanel').innerText
    }), cases.quotes[i]);
    assert.equal(row.value, row.expected, cases.quotes[i]);
    assert.equal(row.errors, 0, cases.quotes[i]);
    assert.ok(['ok','group'].includes(row.state), cases.quotes[i] + ' ' + row.visible);
    if (en) assert.doesNotMatch(row.visible, /[а-яё]/iu);
    if (row.state === 'group') groups++;
  }
  assert.equal(groups,24);

  await page.addInitScript(() => {
    window.inputTrials = {'вэну':['TALK','unexpected']};
    window.inputJoint = ['мэу','нэм'];
    window.unexpectedReaders = 0;
    const reader = {prepare(){window.unexpectedReaders++;}};
    window.inputRestrict = window.inputFeelings = reader;
    Object.defineProperty(navigator,'clipboard',{value:{async writeText(text){window.copied = text;}}});
  });
  await page.goto(entry+locale+'&experiments=1&dialogue=true&pud=1#example='+encodeURIComponent('вэну.'));
  assert.equal(await status(),'outside');
  assert.equal(await page.locator('#items .error').count(),1);
  assert.equal(await page.locator('input[type=file],#experiments,#dialogue,#terms,.trial').count(),0);
  assert.deepEqual(await page.evaluate(() => {
    const stock = window.LAIU.words;
    const parser = inputCheck.prepare(stock,window.inputTrials,new Map([['вэну','unexpected']]));
    return [Object.keys(stock).length, Object.keys(inputCheck).sort(), Object.keys(inputLinks),
      Object.keys(inputSyntax).sort(), parser('вэну.')[0].source ?? null,
      Object.keys(stock).filter(w => parser(w)[0].source !== 'Атлас')];
  }),[2136,['alphabet','nickname','prepare','refusal'],['prepare'],['prepare','readBoundOwner'],null,[]]);

  // The address and exclamation must survive the suggestion and its replay.
  await input('арун, ила бис наа на мил наа!');
  assert.equal(await page.innerText('#syntax p b'), en ? 'arun, ila bis mil naa!' : 'арун, ила бис мил наа!');
  await input('арун, ила бис мил наа!');
  assert.equal(await page.innerText('#syntax > b'), en ? 'arun, ila bis naa na mil naa!' : 'арун, ила бис наа на мил наа!');
  if (en) assert.doesNotMatch(await page.innerText('#syntax'), /[а-яё]/iu);

  // A dictionary match alone cannot license a shortcut or disambiguate сул.
  assert.deepEqual(await page.evaluate(() => {
    const stock = LAIU.words, check = inputCheck.prepare(stock), compact = inputShort.prepare(stock);
    return [!!compact(check('и ал мав')), !!compact(check('ва мав ну')),
      !!compact(check('и кавэ мав')), !!compact(check('а току мав')),
      compact.suggestions(check('и ри ааму кавэ')).length,
      check('и пи тэпоум сул').at(-1).source === 'Грамматика'];
  }), [true,true,false,false,0,false]);
  for (const sample of ['и ри ааму кавэ','туми сэ пи','и пи ам туми','и ри нал кавэ а',
                        'ир тэ тэр пи тумо эт','и пи кити киранри','им и пи тумо, и ки',
                        'эли тэ а ки лу на о ки лу эт','эли а ки лу на эли о ки лу',
                        'и мэло тэ а ки эт.', 'ну ри ва ин там.']) {
    await input(sample);
    assert.equal(await status(),sample.startsWith('ир ') ? 'group' : 'ok',sample);
    if (en) assert.doesNotMatch(await page.innerText('#syntaxPanel'), /[а-яё]/iu);
  }
  for (const sample of ['и кавэ мав','кавэ мэмиам куа а','и пи тумо сул']) {
    await input(sample);
    assert.equal(await status(), 'outside', sample);
    if (en) assert.doesNotMatch(await page.innerText('#syntaxPanel'), /[а-яё]/iu);
  }

  const result = await page.evaluate(async ({dialogues,extra,cards,newWords,precise}) => {
    const el = document.getElementById('phrase'), title = document.getElementById('syntaxTitle');
    const bad = [], untranslated = [], mapLinks = [];
    let direct = 0, contextual = 0, fragment = 0;
    async function enter(text) {
      el.value = window.laiuRoman && document.documentElement.lang === 'en' ? window.laiuRoman(text) : text;
      el.dispatchEvent(new Event('input'));
      await Promise.resolve();
      if (document.querySelector('#items .error') || document.getElementById('fatal').textContent)
        bad.push(['words',text]);
    }
    function english(text) {
      if (document.documentElement.lang !== 'en') return;
      for (const n of document.querySelectorAll('#syntaxPanel,#totals,#items')) {
        const labels = [...n.querySelectorAll('[title],[aria-label]')].map(t=>t.title+' '+t.ariaLabel);
        if (/[а-яё]/iu.test([n.innerText,...labels].join(' '))) untranslated.push(text);
      }
    }
    for (const text of [...dialogues,...extra]) {
      await enter(text);
      const single = document.querySelector('[data-context="single"]');
      if (single) {
        if (title.dataset.state !== 'outside') bad.push(['implicit listener',text]);
        single.click();
        await Promise.resolve();
        contextual++;
      } else if (title.dataset.state === 'group') fragment++;
      else direct++;
      if (title.dataset.state !== 'ok' && !(title.dataset.state === 'group' && !single))
        bad.push(['syntax',text,title.innerText]);
      english(text);
    }
    for (const word of [...newWords,...precise]) {
      await enter(word);
      if (!document.querySelector('#items a') || !window.LAIU.en[word]) bad.push(['entry',word]);
      english(word);
    }
    for (const [i,pair] of cards.entries()) for (const [j,text] of pair.entries()) {
      await enter(text);
      const link = document.querySelector('#syntax a');
      const path = link && new URL(link.href);
      if (path) mapLinks.push([text, path.href]);
      if (!path || !decodeURIComponent(path.pathname).endsWith('/Письмо/Мысль.html') ||
          path.searchParams.get('card') !== String(i+1) || path.searchParams.get('side') !== 'ab'[j] ||
          (document.documentElement.lang === 'en' && path.searchParams.get('lang') !== 'en') ||
          title.dataset.state !== 'ok') bad.push(['map',text,link?.href]);
      english(text);
    }
    return {direct,contextual,fragment,bad,untranslated,mapLinks,unexpectedReaders:window.unexpectedReaders};
  },cases);
  const {mapLinks,...counts} = result;
  assert.deepEqual(counts, {direct:162,contextual:49,fragment:23,bad:[],untranslated:[],unexpectedReaders:0});
  assert.equal(mapLinks.length,20);

  // Unsupported by this checker. A refusal here makes no claim that a form
  // is ungrammatical. The map can illustrate a pattern without validating it.
  for (const text of ['сулсии.', 'мирэк.', 'эмбо о?', 'эмбо ии?', 'эмбо ар ло?',
      'и мит тэ у му ил куа а бу эт.',
      'эмас эн пар эла пар?', 'и мит мэра лэм ну куа а эм?', 'ла, малэ?',
      'и нэм ло. лэлэ и ли нэм лу.', 'ти ри воу. а пи ти?', 'ла. ну ри сим на ариам ри.']) {
    await input(text);
    assert.equal(await status(),'outside',text);
  }
  await input('и тэпо тэ а пи эт.');
  assert.equal(await status(),'ok');
  assert.equal(await page.locator('#syntax a').count(),1);
  await input('и тэпо ло ка куа.');
  assert.equal(await status(),'outside');
  assert.match(await page.textContent('#syntax'),en ? /an example with this word/ : /пример с таким словом/);
  await input('тумло и ки.');
  assert.equal(await status(),'ok');
  await input('а ми тэ и мит мэра куа а лэм ну эт эм?');
  assert.match(await page.textContent('#syntax'),en ? /question about desire/ : /Вопрос о желании/);
  await input('и мит лу мэра куа а лэм ну эм?');
  assert.match(await page.textContent('#syntax'),en ? /in the future/ : /о будущем рассказе/);
  await input('и мит мэра куа а лэм ну эм?');
  assert.match(await page.textContent('#syntax'),en ? /checks the topic/ : /уточняет тему/);
  await page.locator('#syntax .roles button').filter({hasText:en ? 'lem nu' : 'лэм ну'}).first().click();
  assert.equal(await phrase.evaluate(el=>el.value.slice(el.selectionStart,el.selectionEnd)),en?'lem nu':'лэм ну');
  await page.selectOption('#font','FlowNarrow');
  await assertWriting(page,'#writing .glyph','FlowNarrow',1);
  await page.click('#copy');
  const saved = await phrase.inputValue();
  assert.equal(await page.evaluate(()=>window.copied), saved);
  await page.evaluate(()=>{location.hash='example=и';});
  assert.equal(await phrase.inputValue(),saved);
  await page.click('#clear');
  assert.equal(await phrase.inputValue(),'');
  await page.click('#restore');
  assert.equal(await phrase.inputValue(),saved);
  await page.click('#lang');
  assert.equal(await phrase.inputValue(),saved);
  assert.equal(await status(),'ok');
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth));
  await page.goto(entry+locale+'#example=%zz');
  assert.equal(await phrase.inputValue(),en?'ii ta te a ki em.':'ии та тэ а ки эм.');
  await page.goto(url('Письмо/Имена.html')+locale);
  if (en) assert.equal(await page.title(),'Names in Laiu');
  if (kit) for (const [text,href] of mapLinks) {
    await page.goto(href);
    assert.equal(await page.getAttribute('html','lang'),lang);
    assert.equal(await page.getAttribute('#narration [data-utterance]','data-utterance'),text);
  }
  await page.close();
  console.log(lang+' · 134 reference links, 234 turns, 20 map links, 2136 forms');
}

try {
  if (temp) for (const [name, content] of Object.entries(files)) {
    const path = resolve(root, name);
    assert.ok(path.startsWith(root+sep));
    mkdirSync(dirname(path),{recursive:true});
    if (content === null) copyFileSync(resolve(dirname(runner), '..', name),path);
    else writeFileSync(path,content,{flag:'wx'});
  }
  browser = await chromium.launch({channel:'chrome',headless:true});
  for (const lang of ['ru','en']) await audit(lang);
  assert.deepEqual(errors,[]);
} finally {
  await browser?.close();
  if (temp && dirname(temp) === resolve(tmpdir()) && temp.startsWith(resolve(tmpdir(), 'laiu-input-')))
    rmSync(temp,{recursive:true,force:true});
}
