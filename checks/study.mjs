// Optional offline check of a workbook built by study.py --html.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {checkFaces} from './lettering.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (!process.argv[2]) throw Error('Укажите путь к тетради');
const url = pathToFileURL(resolve(process.argv[2])).href;

async function alphabet(page) {
  return page.locator('#l1 img').evaluate(async image => {
    await image.decode();
    const canvas = document.createElement('canvas');
    canvas.width = image.naturalWidth;
    const crop = (top,height) => {
      canvas.height = height;
      canvas.getContext('2d').drawImage(image,0,-top);
      return canvas.toDataURL();
    };
    return {heading:crop(0,103),letters:crop(113,425),fragment:new URL(image.src).hash};
  });
}

async function checkEnglish(page) {
  const examples = page.locator('article code');
  const original = await examples.allTextContents();
  const russian = await alphabet(page);
  assert.equal(russian.fragment,'');
  const firstLine = () => page.locator('#l1 .talk').first().ariaSnapshot();
  await page.selectOption('#lesson',{index:0});
  assert.match(await firstLine(),/code: мали\.(?:\n|$)/);
  await page.selectOption('#lesson',{index:8});
  await page.fill('#a9в','и роки лу.');
  await page.click('#lang');
  assert.equal(await page.title(),'Laiu Workbook');
  const english = await alphabet(page);
  assert.equal(english.fragment,'#en');
  assert.ok(english.heading !== russian.heading, 'The alphabet headings must switch languages');
  assert.ok(english.letters === russian.letters, 'The fifteen letter forms must stay the same');
  assert.equal(await page.inputValue('#a9в'),'и роки лу.');
  assert.deepEqual(await examples.allTextContents(),original);
  assert.equal(await page.locator('#l1 .talk code').first().getAttribute('data-keyboard'),'mali.');
  await page.selectOption('#lesson',{index:0});
  assert.match(await firstLine(),/code: mali\.(?:\n|$)/);
  assert.match(await firstLine(),/button "Listen · mali\./);
  const firstLesson = await page.locator('#l1').ariaSnapshot();
  assert.doesNotMatch(firstLesson,/[а-яё]/i);
  assert.match(firstLesson,/code: kua/);
  await page.uncheck('#script');
  assert.match(await firstLine(),/code: mali\.(?:\n|$)/);
  const transcription = await examples.allTextContents();
  assert.deepEqual(transcription,original.map(text=>text.replace(/[аэиоупбтквсмнрл]/g,
    letter=>'aeioupbtkvsmnrl'['аэиоупбтквсмнрл'.indexOf(letter)])));
  await page.check('#script');
  assert.deepEqual(await examples.allTextContents(),original);
  assert.ok((await page.locator('#l1 code').allTextContents()).includes('к'));
  assert.match(await page.textContent('#l3'),/And и ли ролу ки лу эм\? can be shortened/);
  assert.doesNotMatch(await page.textContent('#l3'),/`/);
  assert.equal(await page.getAttribute('#meaning','placeholder'),'Try “hear”');
  const report = await page.evaluate(async () => {
    const $ = id => document.getElementById(id);
    const {keys,scenes,questions,words} = JSON.parse($('data').textContent);
    const check = (condition,label) => { if (!condition) throw Error(label); };
    const translation = source => {
      const english = window.laiuTranslate(source);
      check(english !== source && /[a-z]/i.test(english),source);
      return english;
    };
    const fit = () => check(document.documentElement.scrollWidth <= innerWidth,'Overflow');
    const tab = id => document.querySelector('[aria-controls="'+id+'"]').click();
    tab('book');
    // Keep individual Laiu letters, forms and phonetic examples in Cyrillic.
    // A Russian paragraph or an untranslated exercise prompt is a regression.
    const walker = document.createTreeWalker($('book'),NodeFilter.SHOW_TEXT);
    for (let text=walker.nextNode();text;text=walker.nextNode()) {
      if (!text.parentElement.closest('code,[translate=no]') && /[гдёжзйфхцчшщъыьюя]/i.test(text.data))
        check(/[a-z]/i.test(text.data),text.data);
    }
    for (const [label,[wanted,meaning]] of Object.entries(keys)) {
      $('lesson').selectedIndex = Number(label.slice(0,-1))-1;
      $('lesson').dispatchEvent(new Event('change'));
      const form = $('q'+label), output = form.querySelector('output');
      form.querySelector('.key').click();
      await Promise.resolve();
      check(output.textContent===window.laiuRoman(wanted)+' — '+translation(meaning),label+' key');
      $('a'+label).value = wanted;
      form.requestSubmit();
      await Promise.resolve();
      check(output.textContent==='Match · '+translation(meaning),label+' answer');
      $('a'+label).value = window.laiuRoman(wanted);
      form.requestSubmit();
      await Promise.resolve();
      check(output.textContent==='Match · '+translation(meaning),label+' Latin answer');
      fit();
    }
    tab('play');
    for (const [i,scene] of scenes.entries()) {
      $('scene').value=i+1;
      const role = async value => {
        $('role').value=value;
        $('role').dispatchEvent(new Event('change'));
        await Promise.resolve();
        fit();
      };
      await role('2');
      for (const [j,[line,meaning,trial,note]] of scene.entries()) {
        const turn = $('turns').children[j];
        check(turn.querySelector('code').textContent===line,'line '+i);
        check(turn.querySelector('p').textContent==='Meaning · '+translation(meaning),'turn '+i);
        if (trial) check(turn.querySelector('.tag').textContent==='Trial form · awaiting review','trial '+i);
        if (note) check(turn.querySelector('aside').textContent===translation(note),'note '+i);
      }
      await role('3');
      const [task,correct,other,why] = questions[i].map(translation);
      const buttons = [...$('options').querySelectorAll('button')];
      check($('task').textContent===task && correct!==other,'question '+i);
      check(buttons.some(b=>b.textContent===other),'alternative '+i);
      buttons.find(b=>b.textContent===correct).click();
      await Promise.resolve();
      check($('debrief').textContent.includes(why) &&
        scene.every(t=>$('debrief').textContent.includes(translation(t[1]))),'feedback '+i);
      fit();
    }
    tab('dict');
    $('scope').selectedIndex=2;
    $('scope').dispatchEvent(new Event('change'));
    for (let i=0;i<Object.keys(words).length && !$('more').hidden;i+=24) $('more').click();
    await Promise.resolve();
    const entries = [...$('results').children];
    check(entries.length===Object.keys(words).length,'dictionary length');
    for (const entry of entries) {
      const word = entry.querySelector('code').textContent;
      const [meaning,group,base,detail] = words[word];
      check(entry.querySelector(':scope > span').textContent===translation(meaning),word);
      check(entry.querySelector('small').textContent.startsWith(translation(group)),group);
      if (base) check(entry.querySelector('small [translate=no]').textContent===window.laiuRoman(base),base);
      if (detail) {
        const explanation = entry.querySelector('small').lastElementChild.textContent;
        const lettersOnly = /^[аэиоупбтквсмнрл +]+$/.test(detail);
        check(explanation===(lettersOnly?window.laiuRoman(detail):translation(detail)),detail);
      }
    }
    return [$('score').textContent,$('progress').textContent,$('found').textContent];
  });
  assert.deepEqual(report,['Matches · 32 of 32','Completed 100 of 100 · Correct 100 · Unsure 0','Showing 851 of 851']);
  await page.evaluate(() => {
    const $ = id => document.getElementById(id);
    for (const word of Object.keys(JSON.parse($('data').textContent).words)) {
      const latin=window.laiuRoman(word);
      if(window.laiuInput(latin)!==word) throw Error(latin);
      $('meaning').value=latin;
      $('meaning').dispatchEvent(new Event('input'));
      if($('results').querySelector('code')?.textContent!==word)throw Error('Search '+latin);
    }
    if(window.laiuInput('‹Mali› mɛli ɾen aа bi')!=='‹Mali› мэли рэн aа би')throw Error('Mixed spelling');
  });
  await page.fill('#meaning','mɛli');
  assert.equal(await page.locator('#results code').first().textContent(),'мэли');
  const found = await page.locator('#results p').first().ariaSnapshot();
  assert.doesNotMatch(found,/[а-яё]/i);
  assert.match(found,/code: meli/);
  for (const term of ['hear','Слышать']) {
    await page.fill('#meaning',term);
    assert.ok((await page.locator('#results code').allTextContents()).includes('би'));
  }
  await page.click('#lang');
  assert.equal(await page.title(),'Тетрадь Laiu');
  assert.ok((await alphabet(page)).heading === russian.heading);
  assert.equal(await page.inputValue('#meaning'),'Слышать');
  assert.match(await page.textContent('#progress'),/100 из 100 · Верно 100/);
  await page.fill('#meaning','hear');
  assert.ok((await page.locator('#results code').allTextContents()).includes('би'));
}

const browser = await chromium.launch({channel:'chrome', headless:true});
try {
  for (const width of [1180, 360]) {
    const page = await browser.newPage({offline:true,viewport:{width,height:820}});
    const errors = [];
    page.on('pageerror', err => errors.push(err.message));
    page.on('request', req => { if (req.url() !== url && !req.url().startsWith('data:')) errors.push(req.url()); });
    page.setDefaultTimeout(4500);
    await page.goto(url);
    const check = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
    const tab = name => page.click('[aria-controls="'+name+'"]');
    const data = await page.locator('#data').evaluate(n => JSON.parse(n.textContent));
    assert.ok(await page.locator('img').evaluate(n => n.complete && n.naturalWidth>0));
    await page.check('#script');
    await page.evaluate(() => document.fonts.ready);
    await checkFaces(page,'h1 span',4);
    for (let i=0;i<9;i++) {
      await page.selectOption('#lesson',{index:i});
      assert.ok(await check());
    }
    await page.uncheck('#script');
    await page.selectOption('#lesson',{index:1});
    for (const [value,part] of [['','запиши'],['а ки эм?','долготу'],['аа ки эм','знак'],['а а ки эм?','границы'],['аа ки лу?','слово']]) {
      await page.fill('#a2а',value);
      await page.click('#q2а button:first-of-type');
      assert.ok((await page.innerText('#q2а output')).includes(part));
    }
    await page.click('#q2а .key');
    assert.match(await page.innerText('#q2а output'), /аа ки эм\?/);
    assert.match(await page.innerText('#score'), /0 из 32/);
    for (const [key,[answer]] of Object.entries(data.keys)) {
      await page.selectOption('#lesson',{index:Number(key.slice(0,-1))-1});
      await page.fill('#a'+key,' '+answer.toUpperCase().replaceAll(' ','  ')+' ');
      await page.press('#a'+key,'Enter');
      assert.ok(await page.isVisible('#q'+key+' output.ok'),key);
      assert.ok(await check());
    }
    assert.match(await page.innerText('#score'),/32 из 32/);
    await page.fill('#a9в','и');
    assert.match(await page.innerText('#score'),/31 из 32/);
    await page.click('#continue');
    assert.ok(await page.isVisible('#play'));
    for (let i=0;i<100;i++) {
      await page.fill('#scene',String(i+1));
      const [a,b] = data.scenes[i];
      assert.deepEqual(await page.locator('.turn code').allTextContents(),[a[0],b[0]]);
      assert.equal(await page.locator('.turn .tag').count(),Number(a[2])+Number(b[2]));
      assert.equal(await page.locator('.turn code:visible').count(),1);
      assert.ok(await check());
    }
    for (const value of ['','0','1.5','101']) {
      await page.fill('#scene',value);
      assert.equal(await page.locator('.turn').count(),0);
    }
    await page.fill('#scene','60');
    await page.selectOption('#role',{index:1});
    await page.locator('.turn summary').last().click();
    assert.match(await page.innerText('#turns'),/и нэм ло\. лэлэ и ли нэм\./);
    await page.click('#after');
    assert.equal(await page.locator('.turn details[open]').count(),0);
    await page.click('#before');
    await page.selectOption('#role',{index:2});
    assert.equal(await page.locator('.turn code:visible').count(),2);
    await page.selectOption('#role','3');
    await page.check('#script');
    await checkFaces(page,'#turns .turn code');
    assert.equal(await page.textContent('#task'),data.questions[59][0]);
    assert.equal(await page.locator('#turns details').count(),0);
    await page.click('#trialScene');
    assert.equal(await page.inputValue('#scene'),'68');
    await page.fill('#scene','100');
    await page.click('#trialScene');
    assert.equal(await page.inputValue('#scene'),'2');
    await page.fill('#scene','0');
    assert.ok(await page.isHidden('#quiz'));
    assert.equal(await page.textContent('#debrief'),'');
    await page.fill('#scene','1');
    await page.getByRole('button',{name:'Не знаю',exact:true}).click();
    assert.ok((await page.textContent('#debrief')).includes(data.questions[0][3]));
    await page.click('#unanswered');
    assert.equal(await page.inputValue('#scene'),'2');
    const coverage = await page.evaluate(() => {
      const {questions,scenes} = JSON.parse(document.getElementById('data').textContent);
      const field = document.getElementById('scene');
      const quiz = document.getElementById('quiz');
      const feedback = document.getElementById('debrief');
      let n = 0;
      for (let i=1;i<scenes.length;i++) {
        field.value=String(i+1);
        field.dispatchEvent(new Event('input'));
        const [q,right,wrong,why] = questions[i];
        const buttons = Array.from(quiz.querySelectorAll('#options button'));
        if (document.getElementById('task').textContent !== q || buttons.length !== 3 ||
            buttons.some(b=>b.disabled || b.className) || feedback.textContent ||
            document.querySelectorAll('#turns code').length!==2 || document.querySelector('#turns details'))
          throw Error('Перед выбором '+i);
        const chosen = i%2 ? wrong : right;
        buttons.find(b=>b.textContent===chosen).click();
        if (!feedback.textContent.includes(why) || !scenes[i].every(row=>feedback.textContent.includes(row[1])) ||
            quiz.querySelector('.right').textContent !== right || quiz.querySelector('.selected').textContent !== chosen ||
            quiz.querySelector('#options button:enabled') || document.documentElement.scrollWidth>innerWidth)
          throw Error('После выбора '+i);
        n++;
      }
      return n;
    });
    assert.equal(coverage,99);
    assert.match(await page.textContent('#progress'), /100 из 100 · Верно 49 · Не знаю 1/);
    assert.ok(await page.isDisabled('#unanswered'));
    await page.selectOption('#role','0');
    assert.ok(await page.isHidden('#quiz'));
    assert.equal(await page.textContent('#debrief'),'');
    await page.selectOption('#role','3');
    assert.equal(await page.locator('#options button:enabled').count(),0);
    await page.uncheck('#script');
    await tab('dict');
    assert.match(await page.innerText('#found'), /24 из 830/);
    await page.click('#more');
    assert.match(await page.innerText('#found'), /48 из 830/);
    await page.fill('#meaning','Слышать');
    assert.ok((await page.locator('#results code').allTextContents()).includes('би'));
    await page.fill('#meaning','мэс');
    assert.ok(!(await page.locator('#results code').allTextContents()).includes('мэс'));
    await page.selectOption('#scope',{index:1});
    assert.equal(await page.locator('#results code').first().textContent(),'мэс');
    await page.fill('#meaning','');
    assert.match(await page.innerText('#found'),/16 из 16/);
    await page.selectOption('#scope',{index:3});
    assert.deepEqual((await page.locator('#results code').allTextContents()).sort(), ['ирман','мав','нонки','рунки','сул']);
    await page.fill('#meaning','нонки');
    assert.match(await page.innerText('#results'), /нэо ки/);
    assert.ok(await check());
    await tab('book');
    assert.equal(await page.inputValue('#a9в'),'и');
    await page.reload();
    assert.match(await page.innerText('#score'), /0 из 32/);
    await tab('play');
    await page.selectOption('#role','3');
    assert.match(await page.innerText('#progress'), /0 из 100/);
    await tab('book');
    await page.selectOption('#lesson',{index:8});
    await checkEnglish(page);
    assert.deepEqual(errors,[]);
    console.log(width,'offline, lessons, exercises, roles, trial labels, dictionary');
    await page.close();
  }
} finally { await browser.close(); }
