// Из корня проекта передать путь к распакованной папке. Не запрашиваем микрофон.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {assertWriting, checkFaces} from './lettering.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (!process.argv[2]) throw Error('Укажите распакованную папку');
const root = resolve(process.argv[2]);
const manifest = JSON.parse(readFileSync(resolve(root, 'manifest.json'), 'utf8'));
const files = new Set(Object.keys(manifest.sha256).map(name => resolve(root, name)));
const local = name => pathToFileURL(resolve(root, name)).href;
const home = local('index.html');

async function checkLanguages(browser) {
  const pages = Array.from(files).filter(f => f.endsWith('.html'));
  assert.equal(pages.length,14);
  const context = await browser.newContext({offline:true,viewport:{width:320,height:740}});
  const page = await context.newPage();
  page.setDefaultTimeout(5000);
  const problems = [];
  page.on('pageerror', e => problems.push(e.message));
  page.on('console', e => { if (e.type()==='error') problems.push(e.text().slice(0,200)); });
  for (const file of pages) {
    await page.goto(local(file)+'?lang=en');
    await page.evaluate(() => document.fonts.ready);
    const enTitle = await page.title();
    assert.doesNotMatch(enTitle,/[А-Яа-я]/);
    assert.equal(await page.locator('html').getAttribute('lang'),'en',file);
    assert.equal(await page.innerText('#lang'),'RU');
    assert.equal(await page.locator('#lang').getAttribute('title'),'Switch to Russian');
    // Files keep their original names. Inspect spoken text and accessible names.
    const speech = (await page.locator('body').ariaSnapshot()).split('\n')
      .filter(line=>!line.includes('- /url: '));
    assert.deepEqual(speech.filter(line=>/[а-яё]/i.test(line)),[],file);
    assert.equal(await page.evaluate(()=>getComputedStyle(document.body).backgroundColor),'rgb(250, 248, 242)');
    for (const wide of [false,true]) {
      // Exercise a wider system font and larger default text, even on Windows.
      const style = wide && await page.addStyleTag({content:
        'html{font-size:18px!important;--sans:Verdana,system-ui!important;--display:Georgia,serif!important}'});
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth<=innerWidth ? [] :
        Array.from(document.querySelectorAll('body *')).filter(el=>el.getBoundingClientRect().right>innerWidth)
          .slice(0,5).map(el=>el.tagName+'#'+el.id+'.'+el.className));
      assert.deepEqual(overflow,[],file+' · wide='+wide);
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),file);
      if (style) await style.evaluate(el=>el.remove());
    }
    if (local(file)!==home) {
      const link = page.locator('.laiu-bar a,#kitHome');
      assert.equal(await link.innerText(),'All sections',file);
      assert.equal(await link.evaluate(a=>a.href),home+'?lang=en');
    }
    if (file.endsWith('Словарь.html')) {
      await page.fill('#query','cloud');
      assert.match(await page.innerText('#detail'),/PUD · trial/);
      assert.match(await page.innerText('#detail'),/white cloud/i);
    }
    if (file.endsWith('Пересказ.html')) {
      await page.fill('#answer','Я иду. My own words.');
      await page.click('#sample button');
      assert.doesNotMatch(await page.innerText('#gloss'),/[гджзйфхцчшщъыьюяё]/i);
    }
    await page.click('#lang');
    assert.equal(await page.locator('html').getAttribute('lang'),'ru');
    assert.notEqual(await page.title(),enTitle,file);
    if (file.endsWith('Пересказ.html')) assert.equal(await page.inputValue('#answer'),'Я иду. My own words.');
    await page.click('#lang');
    assert.equal(await page.title(),enTitle);
  }
  await page.goto(home+'?lang=ru');
  await assertWriting(page,'#tryFlow i','FlowNarrow');
  await page.click('#tryFlow');
  await assertWriting(page,'section > div:nth-child(2) span','FlowNarrow',5);
  await page.click('#lang');
  await page.click('.map');
  await page.waitForSelector('#scale:not(:empty)');
  assert.equal(await page.locator('html').getAttribute('lang'),'en');
  await page.click('#handwriting');
  await assertWriting(page,'#inspector .head .glyph','FlowNarrow');
  await page.click('#kitHome');
  await page.waitForURL(home+'?lang=en');
  assert.equal(await page.innerText('#lang'),'RU');
  assert.deepEqual(problems,[]);
  await context.close();
  console.log('RU ↔ EN · 14 страниц · 320 px · Flow Narrow на обложке и в Атласе');
}

async function checkPronunciation(browser) {
  const page = await browser.newPage({offline:true,viewport:{width:360,height:720}});
  page.setDefaultTimeout(7500);
  const errors = [];
  page.on('pageerror', e => errors.push(e.message));
  // Observe real playback, including failures, without using the output device.
  await page.addInitScript(() => {
    window.heard = [];
    window.Audio = class extends window.Audio {
      constructor(...args) {
        super(...args);
        window.clip = this;
        this.addEventListener('playing', () => window.heard.push([this.duration,this.currentSrc]));
      }
    };
  });
  const checked = new Set();
  for (const [file, count] of [['index.html',2],['Атлас/index.html',1],['Тетрадь.html',72],
      ['Справочник.html',138],['Словарь.html',2]]) {
    await page.goto(local(file)+'?lang=en#мэли');
    const buttons = page.locator('button.listen');
    const first = page.locator('button.listen:visible').first();
    await first.waitFor();
    assert.equal(await buttons.count(),count,file);
    assert.deepEqual(await page.evaluate(()=>window.heard),[]);
    assert.match(await first.getAttribute('aria-label'),/^Listen · [a-z ,.?!]+ · synthetic voice$/);
    if (file==='Атлас/index.html') assert.match(await first.getAttribute('title'),/· meli ·/);
    await first.click();
    await page.waitForFunction(()=>window.heard.length===1);
    assert(await page.evaluate(()=>heard[0][0]>0 && heard[0][1] ===
      'data:audio/mpeg;base64,'+laiuClips[document.querySelector('button.listen').previousElementSibling.dataset.utterance]));
    if (file==='index.html') {
      await buttons.last().click();
      await page.waitForFunction(()=>window.heard.length===2);
      const gap = await page.evaluate(()=>heard[1][0]-heard[0][0]);
      assert(gap>0.08 && gap<0.14);
    }
    await page.keyboard.press('Escape');
    assert(await page.evaluate(()=>clip.paused));
    assert.equal(await page.locator('.listen[aria-pressed=true]').count(),0);
    await page.click('#lang');
    assert.match(await first.getAttribute('title'),/^Слушать · [а-я ,.?!]+ · синтез речи$/);
    if (file==='Словарь.html') {
      await page.click('#lang');
      await page.click('#byEar');
      await page.fill('#query','mirek');
      const sample = page.locator('.compare .listen').first();
      await sample.click();
      await page.waitForFunction(()=>window.heard.length===2);
      assert.equal(await sample.getAttribute('aria-pressed'),'true');
      await page.click('.compare > summary');
      assert.equal(await sample.getAttribute('aria-pressed'),'false');
      assert(await page.evaluate(()=>clip.paused));
    }
    const decoded = await page.evaluate(async done => {
      const known = new Set(done);
      const keys = Object.keys(window.laiuClips).filter(line=>!known.has(line));
      const context = new OfflineAudioContext(1,1,22050);
      for (let i=0;i<keys.length;i+=8) {
        await Promise.all(keys.slice(i,i+8).map(async line=>{
          const bytes = Uint8Array.from(atob(laiuClips[line]),c=>c.charCodeAt(0));
          const audio = await context.decodeAudioData(bytes.buffer);
          if (audio.numberOfChannels!==1 || audio.duration<0.08 || audio.duration>18 ||
              !audio.getChannelData(0).some(x=>Math.abs(x)>0.01)) throw Error('Invalid audio for '+line);
        }));
      }
      return keys;
    },Array.from(checked));
    for (const key of decoded) checked.add(key);
  }
  assert.equal(checked.size,3064);
  for (const trial of ['Пересказ.html','Реплики.html','Звучание/Выразительность.html',
      'Звучание/Проба.html','Письмо/Чтение.html']) {
    await page.goto(local(trial)+'?lang=en');
    assert(await page.evaluate(()=>!window.laiuClips && !document.querySelector('button.listen')),trial);
  }
  assert.deepEqual(errors,[]);
  await page.close();
  console.log(checked.size,'озвученных форм и фраз · без сети · воспроизведение на пяти страницах');
}

async function retelling(page, open) {
  await open('Пересказ.html');
  await checkFaces(page,'#sample button');
  assert.equal(await page.locator('#group option').count(),200);
  assert.equal(await page.locator('#save').isDisabled(),true);
  await page.locator('#sample button').first().click();
  assert.match(await page.textContent('#gloss'),/ — /);
  const first = await page.textContent('#sample');
  await page.uncheck('#native');
  assert.equal(await page.textContent('#sample'),first);
  await page.fill('#answer', 'Первая строка\nи вторая.');
  await page.click('#next');
  await page.fill('#answer','Второй ответ.');
  await page.selectOption('#group','199');
  assert.equal(await page.textContent('#step'),'Сообщение 996');
  for (let i=0;i<4;i++) await page.click('#next');
  assert.ok(await page.isDisabled('#next'));
  await page.fill('#answer','Ещё нужна подсказка.');
  const [file] = await Promise.all([page.waitForEvent('download'),page.click('#save')]);
  const buffer = readFileSync(await file.path());
  const [header,a,b,c] = buffer.toString('utf8').trim().split(/\r?\n/);
  assert.equal(header,'code\tform\treading');
  assert.equal(a.split('\t')[1],first);
  assert.equal(a.split('\t')[2],'Первая строка и вторая.');
  assert.match(c,/Ещё нужна подсказка\.$/);
  const restore = async (data,expected) => {
    await page.setInputFiles('#file',{name:'ответы.tsv',mimeType:'text/tab-separated-values',buffer:data});
    await page.waitForFunction(value=>document.getElementById('notice').textContent.includes(value),expected);
  };
  await page.reload();
  for (const prefix of ['-', '+', '=', '@']) {
    const invalid = b.replace('Второй ответ.', prefix+' Не знаю');
    await restore(Buffer.from([header,a,invalid].join('\n')),'ответ');
    assert.match(await page.textContent('#notice'),/Файл не применён/);
    assert.ok(await page.isDisabled('#save'));
    assert.equal(await page.inputValue('#answer'),'');
    await page.reload();
  }
  await restore(Buffer.from([header,a,b,b].join('\n')),'Файл не применён');
  assert.ok(await page.isDisabled('#save'));
  await restore(buffer,'Прочитано ответов из файла — 3');
  assert.equal(await page.textContent('#step'),'Сообщение 3');
  await page.click('#prev');
  await page.fill('#answer','Новая трактовка.');
  await restore(buffer,'отличается');
  assert.equal(await page.inputValue('#answer'),'Новая трактовка.');
  await page.click('#prev');
  assert.equal(await page.inputValue('#answer'),'Первая строка и вторая.');
  await page.reload();
  await page.click('footer details summary');
  const old = await page.evaluate(()=>[...earlier].map(([code,{form,current}])=>({
    legacy: [code, form, 'Старый ответ.'].join('\t'),
    fresh: [...items[index.get(current)], 'Новый ответ.'].join('\t'),
    number: index.get(current)+1
  })));
  assert.equal(old.length,2);
  const packet = (...rows)=>Buffer.from([header,a,...rows].join('\n'));
  await restore(packet(old[0].legacy),'Файл не применён');
  assert.ok(await page.isDisabled('#save'));
  await page.check('#allowOld');
  for (const bad of [[old[0].legacy,old[0].fresh], [old[0].legacy,old[0].legacy],
      [old[0].legacy.replace('тил тил лу','тил лу тил')], [old[1].legacy.replace('Старый','=')]]) {
    await page.evaluate(()=>document.getElementById('notice').textContent='');
    await restore(packet(...bad),'Файл не применён');
    assert.ok(await page.isDisabled('#save'));
  }
  await restore(packet(...old.map(x=>x.legacy)),'Изменились задания');
  assert.equal(await page.textContent('#step'),'Сообщение '+old[0].number);
  assert.equal(await page.inputValue('#answer'),'');
  assert.match(await page.textContent('#saved'),/1 из 1000/);
  const [clean] = await Promise.all([page.waitForEvent('download'),page.click('#save')]);
  assert.equal(readFileSync(await clean.path()).toString('utf8').trim(),[header,a].join('\n'));
  await page.fill('#answer','Действующий ответ.');
  await restore(packet(...old.map(x=>x.legacy)),'Изменились задания');
  assert.equal(await page.textContent('#step'),'Сообщение '+old[1].number);
  assert.match(await page.textContent('#saved'),/2 из 1000/);
  await open('Реплики.html');
  assert.ok(await page.isHidden('#resumeOld'));
  await checkFaces(page,'#sample button');
  assert.equal(await page.locator('#group option').count(),24);
  await restore(buffer,'Файл не применён');
  assert.ok(await page.isDisabled('#save'));
  await page.selectOption('#group','23');
  assert.equal(await page.textContent('#count'),'Готово 0 из 2');
  await page.click('#next');
  assert.equal(await page.textContent('#step'),'Сообщение 117');
  assert.ok(await page.isDisabled('#next'));
  await page.fill('#answer','Нужен контекст.');
  const [trial] = await Promise.all([page.waitForEvent('download'),page.click('#save')]);
  assert.equal(trial.suggestedFilename(),'Laiu-usage-1.tsv');
  await page.reload();
  await restore(readFileSync(await trial.path()),'Прочитано ответов из файла — 1');
  await page.selectOption('#group','23');
  await page.click('#next');
  assert.equal(await page.inputValue('#answer'),'Нужен контекст.');
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth));
}

async function expression(page, open) {
  const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  await open('Письмо/Мысль.html');
  assert.equal(await page.innerText('header small'), 'Laiu · EXPR · Эксперимент');
  assert.equal(await page.locator('#card option:enabled').count(), 10);
  const graph = await page.inputValue('#json');
  assert.equal(JSON.parse(graph).length, 4);
  assert.equal(await page.textContent('#phrase'), 'и лэ мэу на нэм тэ а роки лу эт');
  await page.click('#full');
  assert.equal((await page.textContent('#phrase')).split('а роки лу').length - 1, 2);
  assert.equal(await page.inputValue('#json'), graph);
  await page.click('#less');
  assert.ok(await page.isDisabled('#practice'));
  await page.click('#all');
  await page.click('#b');
  assert.match(await page.textContent('#phrase'), /а ли роки лу/);
  await page.check('#script');
  await page.evaluate(() => document.fonts.ready);
  await assertWriting(page,'#phrase');
  await fits(page);

  await open('Звучание/Выразительность.html');
  assert.equal(await page.innerText('header small'), 'Laiu · EXPR · Эксперимент');
  await page.click('#intro summary');
  const [guide] = await Promise.all([
    page.waitForEvent('popup'), page.click('a[href="Ведущему.html"]'),
  ]);
  await guide.waitForSelector('dt', {timeout:5000});
  assert.equal(await guide.locator('li').count(), 6);
  assert.match(await guide.innerText('body'), /Не используйте ударение/);
  await fits(guide);
  await guide.close();
  for (const [id, topics, recordings] of [
    ['core',3,11], ['frames',8,16], ['all',11,27], ['edges',9,36], ['cuts',2,11], ['length',5,21],
    ['speech',8,21], ['roles',5,25], ['continuation',4,12], ['first',5,15],
  ]) {
    await page.click('#' + id);
    await page.waitForSelector('#' + id + '[aria-current=page]');
    await page.waitForSelector('#openBundle:enabled');
    assert.equal(await page.innerText('#counter'), 'Тем — ' + topics + ' · Записей — ' + recordings);
    assert.ok(await page.isDisabled('#start'));
    await fits(page);
  }
  await page.click('#cuts');
  await page.waitForSelector('#cuts[aria-current=page]');
  // Тестовые сигналы живут только в этой вкладке. Доступа к устройствам нет.
  await page.evaluate(() => {
    let frequency = 300;
    Object.defineProperty(navigator, 'mediaDevices', {value:{
      async getUserMedia() {
        const ctx = new AudioContext();
        const tone = ctx.createOscillator(), dest = ctx.createMediaStreamDestination();
        tone.frequency.value = frequency += 40;
        tone.connect(dest);
        tone.start();
        await ctx.resume();
        window.testTrack = dest.stream.getAudioTracks()[0];
        window.testContext = ctx;
        return dest.stream;
      },
    }});
  });
  await page.click('#recordVoice');
  for (let i=1; i<=11; i++) {
    await page.click('#capture');
    await page.waitForFunction(() => window.testTrack?.readyState === 'live' && window.testContext.currentTime > .32);
    await page.click('#capture');
    await page.waitForSelector('#acceptTake:visible');
    assert.equal(await page.evaluate(() => window.testTrack.readyState), 'ended');
    await page.evaluate(() => window.testContext.close());
    await page.click('#acceptTake');
    assert.equal(await page.innerText('#recordProgress'), 'Готово ' + i + ' из 11');
    assert.ok(await page.isEnabled('#downloadBundle'));
    assert.equal(await page.isVisible('#useBundle'), i === 11);
  }
  await page.click('#useBundle');
  await page.click('#start');
  await page.click('#play');
  await page.waitForSelector('#rate:visible');
  assert.ok(await page.isHidden('#choice'));
  await fits(page);
}

const browser = await chromium.launch({channel:'chrome', headless:true, args:['--mute-audio']});
try {
  await checkLanguages(browser);
  await checkPronunciation(browser);
  for (const width of [1180, 360]) {
    const context = await browser.newContext({offline:true, viewport:{width, height:820}});
    const errors = [];
    context.on('page', p => p.on('pageerror', err => errors.push(err.message)));
    context.on('requestfailed', req => errors.push([req.failure()?.errorText, decodeURI(req.url()).slice(-180)]));
    context.on('request', req => {
      const url = req.url();
      if (url.startsWith('data:')) return;
      if (!url.startsWith('file:') || !files.has(fileURLToPath(url))) errors.push(url.slice(0, 120));
    });
    const page = await context.newPage();
    page.setDefaultTimeout(5000);
    const open = async name => {
      await page.evaluate(() => document.fonts.ready);
      await page.goto(home);
      await page.evaluate(() => document.fonts.ready);
      await page.click('a[href="' + name + '"]');
      await page.waitForURL(local(name));
    };
    await page.goto(home);
    await page.evaluate(() => document.fonts.ready);
    assert.match(await page.innerText('header'),/Studio 1\.331/);
    assert.match(manifest.edition, /^[0-9a-f]{12}$/);
    assert.equal(await page.textContent('header #edition'), manifest.edition);
    assert.ok(await page.isVisible('header #edition'));
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await checkFaces(page,'section > div:nth-child(2) span',5);
    await expression(page, open);
    await retelling(page,open);
    await open('Письмо/Чтение.html');
    await page.selectOption('#plan', '1');
    await page.click('#start');
    const seen = new Set();
    for (let i=0; i<16; i++) {
      await page.waitForSelector('#L:enabled');
      const font = await page.$eval('#prompt', e => e.style.fontFamily);
      if (!seen.has(font)) await assertWriting(page, '#prompt', font === 'Hand' ? font : font + 'Narrow');
      seen.add(font);
      assert.equal(await page.textContent('#step'), 'Фраза ' + (i+1) + ' из 16');
      const match = await page.evaluate(() => {
        const label = id => document.getElementById(id).textContent;
        return ['L','R'].filter(id => label(id) === label('prompt'));
      });
      assert.equal(match.length, 1);
      if (i===2) await page.evaluate(() => window.dispatchEvent(new Event('blur')));
      await page.click(i===1 ? '#unknown' : '#' + match[0]);
    }
    assert.equal(seen.size, 4);
    assert.equal(await page.textContent('#score'), 'Верно 14 из 15');
    const waiting = page.waitForEvent('download');
    await page.click('#save');
    const download = await waiting;
    const tsv = readFileSync(await download.path(), 'utf8');
    await download.delete();
    const rows = tsv.trim().split('\n').slice(1).map(s => s.split('\t'));
    assert.equal(rows.length, 16);
    assert.equal(rows[1][7], '?');
    assert.equal(rows[2][9], '1');
    await page.click('#again');
    assert.equal(await page.inputValue('#plan'), '2');
    assert.equal(await page.getAttribute('#save','href'), null);
    await open('Тетрадь.html');
    assert.equal(await page.locator('#lesson option').count(), 9);
    assert.equal(await page.locator('article form').count(), 32);
    assert.equal(await page.locator('#data').evaluate(n => JSON.parse(n.textContent).scenes.length), 100);
    await page.check('#script');
    await page.evaluate(() => document.fonts.ready);
    await checkFaces(page,'h1 span',4);
    await assertWriting(page,'.talk code');
    await page.goto(home);
    await page.click('a[href="Тетрадь.html#dialogues"]');
    await page.waitForSelector('#quiz:visible');
    assert.equal(await page.inputValue('#role'),'3');
    await page.fill('#scene','60');
    await assertWriting(page,'#turns code');
    assert.equal(await page.textContent('#debrief'),'');
    await page.getByRole('button',{name:'Не знаю',exact:true}).click();
    assert.match(await page.innerText('#debrief'),/было страшно/i);
    await page.click('#unanswered');
    assert.equal(await page.inputValue('#scene'),'61');
    assert.equal(await page.textContent('#debrief'),'');
    await open('Справочник.html');
    assert.equal(await page.locator('article').count(), 45);
    const quotes = await page.locator('article .form').evaluateAll(nodes =>
      nodes.map(n => [n.closest('article').id, n.textContent]));
    const destinations = await page.locator('article a.parse').evaluateAll(nodes =>
      nodes.map(n => [n.closest('article').id, decodeURIComponent(n.hash.slice('#example='.length))]));
    assert.deepEqual(destinations, quotes);
    for (const [id, state] of [['relative','ok'],['experiment-only','outside'],['digits','group']]) {
      const link = page.locator('#' + id + ' a.parse').first();
      const [editor] = await Promise.all([page.waitForEvent('popup'),link.click()]);
      await editor.waitForSelector('#syntaxTitle[data-state]');
      assert.equal(await editor.inputValue('#phrase'), quotes.find(q => q[0] === id)[1]);
      assert.equal(await editor.getAttribute('#syntaxTitle','data-state'),state);
      assert.equal(await editor.isChecked('#experiments'),false);
      await editor.close();
    }
    await page.fill('#query','и ли лип ки');
    await page.waitForSelector('article#ability:visible');
    await checkFaces(page,'#ability .form');
    assert.equal(await page.locator('article:visible').count(), 1);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await open('Письмо/Проверка.html');
    const readGuide = rows => page.evaluate(inputs => {
      const field = document.getElementById('phrase');
      return inputs.map(([id,text]) => {
        field.value = text;
        field.dispatchEvent(new Event('input'));
        const title = document.getElementById('syntaxTitle');
        return [id,text,title.dataset.state,title.textContent,document.getElementById('fatal').textContent,
          document.querySelectorAll('#items .error').length,document.querySelectorAll('#syntax .roles button').length];
      });
    }, rows);
    const readings = await readGuide(quotes);
    assert.equal(readings.length,138);
    assert.deepEqual(readings.filter(r => r[4] || r[5]),[]);
    const groups = new Set([19,20,57,58,59,80,89,90,91,96,97,98,99,102,103,104,105,108,115,116,131,132,133,134]);
    readings.forEach(([id,text,status,, , ,buttons], i) => {
      const expected = id.startsWith('experiment-') ? 'outside' : groups.has(i+1) ? 'group' : 'ok';
      assert.equal(status, expected, text);
      if (expected !== 'outside') assert.ok(buttons > 0, text);
    });
    const contractions = readings.filter(r => r[0].startsWith('short-'));
    assert.equal(contractions.length,18);
    assert.equal(contractions.filter(r => r[2] === 'ok').length,14);
    assert.equal(contractions.filter(r => r[2] === 'group').length,4);
    assert.equal(readings.filter(r => r[2] === 'ok').length,110);
    assert.equal(readings.filter(r => r[2] === 'group').length,24);
    await page.check('#experiments');
    const enabled = await readGuide(quotes);
    assert.deepEqual(enabled.slice(0,134),readings.slice(0,134));
    assert.deepEqual(enabled.slice(134).filter(r => r[2] !== 'trial' || r[4] || r[5] || !r[6]),[]);
    await page.uncheck('#experiments');
    assert.equal(await page.getAttribute('#syntaxTitle','data-state'),'outside');
    assert.ok(readings.some(([,s,status]) => s === 'а бис мон сули эм?' && status === 'ok'));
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
    await assertWriting(names, '#extended-result .extended-letter');
    await names.fill('#ipa', 't͡ʃ');
    await names.selectOption('#ipaFace', 'mono');
    await assertWriting(names, '#extended-result .extended-letter','MonoNarrow',1);
    assert.match(await names.inputValue('#result'), /t͡ʃ/);
    await names.click('#ipaChart summary');
    await names.locator('#ipaChart img').evaluate(img=>img.decode());
    assert(await names.locator('#ipaChart img').evaluate(img=>
      img.naturalWidth===720 && img.width>0 && img.getBoundingClientRect().right<=innerWidth));
    assert.match(await names.inputValue('#result'), /t͡ʃ/);
    await names.close();
    await open('Атлас/index.html');
    await page.waitForSelector('#scale:not(:empty)');
    assert.equal(await page.locator('#font option[value="Compact"]').count(),0);
    await page.selectOption('#font','FlowNarrow');
    await assertWriting(page,'#inspector .head .glyph','FlowNarrow');
    await page.reload();
    assert.equal(await page.inputValue('#font'),'FlowNarrow');
    await page.fill('#find','би');
    await page.press('#find','Enter');
    assert.match(await page.textContent('#inspector .head'), /слышать|hear/i);
    await page.selectOption('#font','BloomNarrow');
    assert.equal(await page.inputValue('#font'),'BloomNarrow');
    assert.deepEqual(await page.locator('#font option').evaluateAll(options=>options.map(o=>o.value)),
      ['BloomNarrow','FlowNarrow','MonoNarrow']);
    await assertWriting(page,'#inspector .head .glyph','BloomNarrow');
    assert.match(await page.textContent('#inspector .head'), /слышать|hear/i);
    await open('Словарь.html');
    await page.fill('#query','вэну');
    await checkFaces(page,'#detail .native',4);
    await checkFaces(page,'#detail .sentence');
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
    console.log(width, 'px · все разделы работают локально, в EXPR записан и воспроизведён тестовый набор');
    await context.close();
  }
} finally {
  await browser.close();
}
