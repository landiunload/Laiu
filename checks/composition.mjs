import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const python=process.env.PYTHON || (process.platform==='win32'?'py':'python3');
const fixture=fileURLToPath(new URL('./test_core_input.py',import.meta.url));
const decks=JSON.parse(execFileSync(python,['-X','utf8',fixture,'--grammar'],{windowsHide:true}));
const entry=pathToFileURL(resolve(process.argv[2] || 'docs','Письмо/Проверка.html')).href;
// Each row counts full readings, groups, confirmed addressees and refusals.
// A silent change in any one of these categories must also fail the test.
const profiles={
  'Грамматика':[172,31,8,12],
  'Вложенные предложения':[41,10,0,7],
  'Числа':[4,34,0,4],
  'Стандарт Laiu':[11,2,1,2],
  'Учебник Laiu':[106,21,0,0],
  'Аспекты глагола':[57,3,1,2],
  'Залоги':[66,2,12,7],
  'Модальность':[115,98,9,11],
  'Наречия':[100,7,0,4],
  'Сравнительная степень':[16,19,0,0],
  'Подчинительные союзы':[65,9,0,5],
  'Вопросительные слова':[174,12,18,17],
  'Обладание и передача':[59,32,6,12],
  'Чувства и короткая речь':[101,12,32,12],
  'lesson':[99,70,0,3],
  'precise':[14,0,0,0],
  'keys':[23,8,0,0],
  'dialogues':[132,22,46,0]
};
for (const [k,p] of Object.entries(profiles)) assert.equal(decks[k].length,p.reduce((a,b)=>a+b),k);
// Check the examples used to explain unsafe joins, incomplete frames and
// invalid numbers too. None of these may count as a successful sentence.
const excluded={
  'Грамматика':['ка ам','ло ка','ки ру','ки иру','ру ки','ру уки','ки ти','ки и','мит куа','ил а','лэ мил','наа на'],
  'Вложенные предложения':['эт эт','пи ло','ин тэр','куа тэр','тэр кати','тэр кити','мэн о,'],
  'Числа':['тэр кити','кати катим','ит нэ','кати тэл нэ'],
  'Стандарт Laiu':['тум о','ма лэ'],
  'Аспекты глагола':['и рунки','ирун ки'],
  'Залоги':['мил ло','ло о','рэн у','рэн и','пи и','кэ ил','ло ка'],
  'Модальность':['пи ур','бис мэли','мил о','мил ло','ро лу ро','ролу ро','ми ми',
    'тэ мил эт лэ','ми лэ','тэ мил ло эт','лэ эт'],
  'Наречия':['ки нар','ки ин ар','сим мав','ки ин'],
  'Подчинительные союзы':['ран пи ну','нат о','на то','эли ли','луа ар'],
  'Вопросительные слова':['ролу эм?','лу ролу эм?','лу ролу эм','ролу эм','ли ролу эм','лэ ролу эм',
    'му му','лу ли ролу эм','лу ли ролу эм?','му му эм','му лэ му эм','ки ло','ки лэ',
    'ки лу ин тив','ли роки','ки куа тив','ки ин'],
  'Обладание и передача':['му ло ка','ил а','си и','сул ин','сули ин','мон сул',
    'нулун, мил мон сул эм?','ирам мил са сул.','мил мон сул эм?','мил мон сулсии эм?','кэ ил','кэ ло ка'],
  'Чувства и короткая речь':['би ас и','бис и','ла. на эм?','вимун, на мил.','нулун, на мэло.',
    'вимун, на мил','на мэло.','ли. на эм?','на эм?','мэу мэу','мэу роки','мэуур оки'],
  lesson:['к','тэ','эт']
};
for (const [k,rows] of Object.entries(excluded))
  for (const t of rows) assert.ok(decks[k].includes(t),k+' '+t);

const invalid=['а ки ин тив. у ки ин тив. ки ки эм?','эмкуа а му лу ил куа и?',
  'и сэ пи рэн и','а сэ пи рэн а','а сэ пи ас и эн там','у мут наа ки','и пи и',
  'и мэло тэ эт','и тэ пи на ки эт тив','ир тэ а пи тэр кити эт','и ки нар.','и ки ви.',
  'и ки лэпо.','и пи ам','и пи ам ирам','и ли ли','и нэм ло. лэлэ и ли нэм лу.',
  'и му лу ил куа а, им а.','и мут а','и сум тэ ил эт бу.','и пи тумо сул',
  'и ки куа тив лу ло.','и ки ло ка куа тив лу.','и ки виу ло.'];
const required=['и ми ил, малу.','и му ло ил куа а. лу ролу эм?',
  'и на а ки','эмкивэ а ки ло ин тив?','и ки ааму сиу','и нум ил виу',
  'у ко там алу на сиу','луви и ки ло ка куа там','и ки ин тив вилу','там сэ ко рэн а ин тив',
  'у пи ас и эн там','а сэ пи рэн и эн там','а сэ пи эн там','и сум тэ ил на вус эт бу.',
  'и му лу ил куа а, им а ми.','ила ки лу ин тив, им а ми.','оту тэ о мит ло ка эт, у ки ло ка.',
  'уу мут наа ки','эмир мут а но?','и китивэ мэру ло кативэ ки ка куа тив',
  'ам ир пи ло ти. лу ролу эм? ли.','ли ам ир пи ти эм?','ам ир ролу пи лу ти эм?',
  'ам ир пи лу пи ти эм?','и пи ам туми эм?','ам ир пи ас иам там эм?',
  'иам там сэ пи рэн ам ир эм?','ам ир ко там наау эм?'];
const listener=['нулун, мо вэл и.','нулун, мил мон сули эм?','эмкуа а ки лу? эмкуа ки лу?',
  'эмкуа бу ролу му лу ил?','эмкуа ролу му лу ил бу?','эмэн кэ ло ка ил?',
  'мо ки куа тив','ли лип ки эм?','лип ли ки эм?','би ас и эм?','бис и эм?','ки ло ка тив эм?'];
const pairs=[
  ['имэ пи лу ар на имэ пи лу ну на имэ ро лу тив на имэ мэло лу там.','имэ тэ пи лу ар на ну на ро тив на мэло там эт.'],
  ['и ри лик.','и лик.'],['и ки лику.','и ки лик.']
];
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];
try {
  for (const lang of ['ru','en']) {
    const page=await browser.newPage({offline:true,viewport:{width:lang==='ru'?1180:360,height:800}});
    page.on('pageerror',err=>errors.push(err.message));
    await page.goto(entry+'?lang='+lang);
    const results=await page.evaluate(async ({decks,excluded,invalid,required,listener,pairs,lang})=>{
      const en=lang==='en', display=t=>en?window.laiuRoman(t):t;
      const el=document.querySelector('#phrase'), title=document.querySelector('#syntaxTitle');
      const box=document.querySelector('#syntax');
      const failures=[], counts={};
      const fail=(t,reason)=>failures.push([t,reason,title.dataset.state,box.innerText.slice(0,85)]);
      async function read(t) {
        el.value=display(t);
        el.dispatchEvent(new Event('input'));
        await Promise.resolve();
        const c=box.querySelector('[data-context="single"]');
        if (c) {
          if (title.dataset.state!=='outside') fail(t,'implicit context');
          c.click();
          await Promise.resolve();
        }
        const state=title.dataset.state;
        if (c && state!=='ok') fail(t,'context');
        if (en && /[а-яё]/iu.test(document.querySelector('#syntaxPanel').innerText)) fail(t,'translation');
        if (['ok','group'].includes(state) && document.querySelector('#items .error')) fail(t,'word');
        return c?'listener':state;
      }
      const beats=t=>(t.match(/[аиоуэ]/gu)||[]).length;
      let spoken=0, saved=0, shorter=0;
      for (const [key,rows] of Object.entries(decks)) {
        const tally=counts[key]={};
        for (const t of rows) {
          const outcome=await read(t);
          tally[outcome]=(tally[outcome]||0)+1;
          const negative=excluded[key]?.includes(t);
          if (!!negative===['ok','group','listener'].includes(outcome)) fail(t,key);
          if (key!=='dialogues' || en) continue;
          spoken+=beats(t);
          const short=box.querySelector('p > b')?.textContent;
          if (!short || !box.innerText.includes('Можно короче')) continue;
          if (beats(t)<=beats(short) || await read(short)!=='ok' ||
              !box.innerText.includes(t.replace(/[.!?]$/u,''))) fail(t,'restore '+short);
          saved+=beats(t)-beats(short);
          shorter++;
        }
      }
      if (await read('ирун')!=='ok') fail('ирун','standalone address');
      for (const t of invalid)
        if (!['outside','check'].includes(await read(t))) fail(t,'false positive');
      for (const t of listener) if (await read(t)!=='listener') fail(t,'confirm listener');
      for (const t of required) if (await read(t)!=='ok') fail(t,'missing');
      await read('там сэ ко рэн а ин тив');
      if (!box.innerText.includes(en?'Patient':'Объект действия') ||
          box.innerText.includes(en?'Actor':'Действующее лицо')) fail('passive','roles');
      await read('и китивэ мэру ло кативэ ки ка куа тив');
      if (!box.innerText.includes(en?'Dependent action count':'Число зависимых действий')) fail('count','scope');
      for (const [full,brief] of pairs) {
        if (await read(full)!=='ok' || !box.innerText.includes(display(brief))) fail(full,'suggest');
        if (await read(brief)!=='ok' || !box.innerText.includes(display(full))) fail(brief,'restore');
      }
      return {counts,failures,spoken,saved,shorter};
    },{decks,excluded,invalid,required,listener,pairs,lang});
    const actual=Object.fromEntries(Object.keys(decks).map(name=>[name,
      ['ok','group','listener','outside'].map(state=>results.counts[name][state] || 0)]));
    assert.deepEqual(results.failures.slice(0,12),[]);
    assert.deepEqual(errors,[]);
    assert.deepEqual(actual,profiles);
    if (lang==='ru') assert.deepEqual([results.spoken,results.saved,results.shorter],[912,4,2]);
    console.log(lang,Object.values(decks).flat().length,'examples, roles, context and spoken alternatives');
    await page.close();
  }
} finally { await browser.close(); }
