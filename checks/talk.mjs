import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {execFileSync} from 'node:child_process';
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root=resolve(process.argv[2]||'docs');
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];

// The text fields exist before the deferred script fills them. Wait for the
// destination's scripts before reading either the dialogue or its context.
async function openExample(page, selector) {
  const link=page.locator(selector);
  const target=await link.evaluate(a=>a.href);
  await link.click();
  await page.waitForURL(target,{waitUntil:'domcontentloaded'});
}

const checks=[
  ['а ки лу эм? аа ки лу эм?','роки.',null],
  ['а ки лу эм?','тиа ки.','и тиа ки лу.'],
  ['а ки лу эм?','ли нэо ру куа там.','и ли нэо ру лу куа там.'],
  ['эмбо аа ри? эмбо а ри?','тив.',null],
  ['эмкуа а ки лу? эмкуа авэ ки ло?','тив.',null],
  ['эмкуа а ки лу? эмкуа а му ил?','куа о.',null],
  ['а мил и эм?','','ла, вимун.',null],
  ['а мил и эм? а мэло лу и эм?','ла, малу.',null],
  ['а ли мил и эм?','ли, вимун.','и мил а, вимун.'],
  ['эмэн а кэ ил?','эн о.','и кэ ил эн о.'],
  ['эмки ти а пи?','3 ти.','и пи коти ти.'],
  ['эмкивэ а ки ло ин тив?','китивэ.','и китивэ ки ло ин тив.'],
  ['и ки лу эм?','ру.','а ру лу.'],
  ['а мил сии эм?','ли.','и ли мил сии.'],
  ['эмбо а ри?','тив, нулун.','и ри ин тив, нулун.'],
  ['эмки ир пи ти?','кити ир.','кити ир пи ти.'],
  ['а ки лу эм?','ки ло.','и ки ло.'],
  ['о ки лу эм?','ли роки.','о ли роки лу.'],
  ['а ки лу куа тив эм?','ки лу ин тив.','и ки лу ин тив.'],
  ['а ки лу эм?','','ки.',null],
  ['эмбо а ри?','ли, малу.',null],
  ['эмкивэ а ки ло ин тив?','кити.',null],
  ['эмкуа а ки лу?','тив.','и ки лу куа тив.'],
  ['эмбо а ри?','тив.','и ри ин тив.'],
  ['эмэн ки?','тив.','и ки эн тив.'],
  ['эмкуа му лу ил?','а.','и му лу ил куа а.'],
  ['эмэн кэ ло ка ил?','у.','и кэ ло ка ил эн у.'],
  ['эмас а пи?','ну.','и пи ну.'],
  ['эмки ари а пи?','кити.','и пи кити ари.'],
  ['эмир ми ву?','ила.','ила ми ву.'],
  ['эмас а ми нум?','ил.','и ми нум ил.'],
  ['эмлу а роки лу?','лулу.','и роки лу лулу.'],
  ['а ли ки лу куа тив лим?','ли.','и ки лу куа тив.'],
  ['а лип ли ки эм?','ли.','и ли лип ли ки.'],
  ['ро мон сули эм?','ла.','и ро мон сула.'],
  ['а мил и эм?','ла.','и мил а.'],
  ['эмти а вэл и?','мулому.','и вэл а мулому.'],
  ['эмти а вэл и?','нутану.',null],
  ['эмти а вэл и?','му ло му.',null],
  ['а ки эм?','ли, малу.','и ли ки, малу.'],
  ['эмбо а ри? эмкуа а ки лу?','куа тив.','и ки лу куа тив.'],
  ['эмбо а ри? эмкуа а ки лу?','тив.',null],
  ['эмкуа а ки лу? эмкуа а ки ло?','куа тив.',null],
  ['эмкуа а ки лу?','эн тив.',null],
  ['а ми ил эм? а ми ву эм?','ла.',null],
  ['эмбо а ри?','ла.',null],
  ['ии мил ну эм?','ла.',null],
  ['а му лу ил бу куа и эм?','ли.',null],
  ['эмлу а ки лу?','лоло.',null],
  ['эмкуа а ки лу?','','тив.',null],
  ['эмкуа а ки лу?','малу.','тив.',null],
  ['эмкуа а ки лу?','аноио.','тив.',null],
];
const scenes=JSON.parse(execFileSync(process.env.PYTHON || 'python',['-X','utf8','-c',
  "import json,sys;sys.path.insert(0,'checks');import core_dialogues,study;print(json.dumps([[[row[0] for row in s] for s in deck] for deck in [core_dialogues.build()[0],study.build(core=True)[1]['scenes']]]))"],{windowsHide:true}));
try {
  for(const lang of ['ru','en']){
    const page=await browser.newPage({offline:true,viewport:{width:lang==='en'?350:1110,height:800}});
    page.on('pageerror',err=>errors.push(err.message));
    await page.goto(pathToFileURL(resolve(root,'Письмо/Проверка.html')).href+'?lang='+lang+'&conversation=1');
    assert.equal(await page.locator('#talkMode').count(),1,'missing conversation controls');
    assert.equal(await page.locator('#talkMode').inputValue(),'two');
    assert.equal(await page.locator('#syntax .turn').count(),4,'opening conversation should have four turns');
    const result=await page.evaluate(async ({checks,scenes,lang})=>{
      const display=s=>lang==='en'?window.laiuRoman(s):s;
      const el=document.querySelector('#phrase'), title=document.querySelector('#syntaxTitle'), box=document.querySelector('#syntax');
      async function enter(text){
        el.value=display(text);el.dispatchEvent(new Event('input'));
        await Promise.resolve();
        const turns=[...box.querySelectorAll('.turn')];
        if(lang==='en' && /[а-яё]/iu.test(box.innerText)) throw Error('English '+box.innerText.slice(0,320));
        return turns;
      }
      const wrong=[];
      for(const row of checks){
        const answer=row.at(-1), input=row.slice(0,-1).join('\n');
        const turns=await enter(input);
        const actual=turns.at(-1)?.querySelector('[data-expanded]')?.innerText || null;
        if(!turns.length || (!answer && turns.at(-1)?.dataset.reading==='ok' ) || actual!==(answer && display(answer))) wrong.push([input,answer,actual]);
      }
      for(const pair of [['а мо но.','ла.'],['эмкуа а ки лу?','и ки ло куа тив.']]){
        const reply=(await enter(pair.join('\n'))).at(-1);
        if(reply.dataset.reading!=='ok' || reply.querySelector('[data-expanded]')) wrong.push(pair);
      }
      for(const [question,full,reduced] of [['эмас а ми нум?','и ми нум нэпу.','нэпу.'],
        ['а ки лу эм?','и роки лу.','роки.'],
        ['а ки лу эм?','и ли нэо ру лу куа там.','ли нэо ру куа там.'],
        ['эмэн а му лу ил куа о?','и му лу ил эн у куа о.','у.'],
        ['эмкуа а му лу ил эн о?','и му лу ил эн о куа у.','у.'],
        ['эмки ир пи ти?','кити ир пи ти.','кити.'],
        ['эмки ти а пи?','и пи коти ти.','коти.'],
        ['эмкивэ а ки ло ин тив?','и китивэ ки ло ин тив.','китивэ.'],
        ['эмас а нум?','и нум мупу.','мупу.'],
        ['эмас а пи?','и пи мулом пува.','мулом пува.'],
        ['эмас а пи?','и пи кити пува.','кити пува.'],
        ['а мо ки куа и.','ла, и ки куа а.','ла, ки.'],
        ['арун, эмти а вэл лу и?','и вэл лу а ратэс, вимун!','ратэс, вимун!'],
        ['эмти а ки лу?','и ки лу сиу.','сиу.'],
        ['и тал ру куа а эм?','ла, а тал ру куа и.','ла, тал.'],
        ['пувалун, и тал ки куа а эм?','ла, вимун, а тал ки куа и!','ла, вимун, тал!'],
        ['арун, мо роки куа и.','ла, пипулун, и роки куа а.','ла, пипулун, роки.'],
        ['пи коур эм?','ла, коур ри ин тив.','ла, коур ин тив.'],
        ['вимун, пи вумипо эм?','ла, вумипо ри сим!','ла, вумипо сим!'],
        ['эмбо пулэ ри?','пулэ ри ба сэпату.','ба сэпату.'],
        ['эмбо вэс ри?','вэс ри ин сув.','сув.'],
        ['эмбо а ри?','и ри ин тив, нулун.','тив, нулун.'],
        ['эмбо а ри?','нулун, и ри ин тив.','нулун, тив.']]) {
        const original=question+'\n'+full;
        const t=await enter(original);
        const choice=t.at(-1)?.querySelector('[data-saved]')?.innerText;
        if(choice!==display(reduced)) {wrong.push([question,full,reduced,choice]);continue;}
        box.querySelector('.use-short').click();
        await Promise.resolve();
        const restored=box.querySelector('.turn:last-child [data-expanded]')?.innerText;
        if(restored!==display(full)) wrong.push([original,restored]);
        document.getElementById('restore').click();
        if(el.value!==display(original)) wrong.push(['undo',original]);
      }
      const expected=(yes,msg)=>{if(!yes) throw Error(lang+' '+msg);};
      const mode=document.getElementById('talkMode');
      mode.value='story';mode.dispatchEvent(new Event('change'));
      for(const [text,ru,en,w] of [
        ['и пи ли ам ти.','Отрицание количества','Quantity negation','ли'],
        ['и ли пи нэ ти.','Отрицание действия','Action negation','ли'],
        ['тумло и ки.','День','Day','тумло'],
        ['лулу и ли роки.','Время события','Event time','лулу'],
        ['и пи сии.','Себя','Self','сии'],
        ['ии пи наа.','Друг друга','Each other','наа'],
        ['и му нэпу куа а. и му ил куа а.','Получатель','Recipient','куа'],
        ['и та тэ а ки эм эт эм?','Внутренний вопрос','Embedded question','эм'],
        ['и та тэ а пи ли ам ти эт.','Отрицание количества','Quantity negation','ли'],
      ]){
        const t=await enter(text);
        const roles=[...box.querySelectorAll('.roles button')].filter(b=>
          b.firstChild.innerText===(lang==='en'?en:ru) && b.lastChild.innerText===display(w));
        expected(t[0]?.dataset.reading==='ok' && roles.length===(w==='куа'?2:1),text+' '+box.innerText);
        roles[0].click();
        expected(el.value.slice(el.selectionStart,el.selectionEnd)===display(w),'selection '+text);
      }
      for(const left of ['о ки ло куа тив.', 'о ки ло тив.']){
        const [t]=await enter(left+' ли роки лу. и лик.');
        expected(t.dataset.reading==='ok' && [...t.querySelectorAll('[data-expanded]')].some(b=>b.innerText===display('о ли роки лу.')),'story');
      }
      const narrative='о ки ло. о нум нэпу. о пи мулом пува.';
      await enter(narrative);
      expected(!box.querySelector('.use-short'),'confirm identity before shortening');
      const hero=document.getElementById('sameReferent');
      expected(!!hero,'missing co-reference control');
      hero.click();
      await Promise.resolve();
      box.querySelector('.use-short').click();
      expected(el.value===display('о ки ло. нум нэпу. пи мулом пува.'),'story edit '+el.value);
      expected(box.querySelectorAll('[data-expanded]').length===2,'linked subjects');
      for(const left of ['и ки ло.', 'о ки куа а.', 'о ки эм?', 'о ки.\n','о ки. «а».']){
        const t=await enter(left+' ли роки лу.');
        expected(t.at(-1).dataset.reading!=='ok' && !t.at(-1).querySelector('[data-expanded]'),left);
      }
      const [quote]=await enter('и нум нэпу. и тули тэ «и ли ки лу?» эт. и нум мупу.');
      expected(quote.dataset.reading==='outside' && quote.querySelectorAll(':scope > .line').length===3 &&
        quote.querySelectorAll(':scope > .line > .roles').length===3 && quote.querySelector('.quoted .turn')?.dataset.reading==='outside','quote boundaries');
      expected((await enter('и ки.\n'.repeat(64))).length===64,'64');
      expected(!(await enter('и ки.\n'.repeat(65))).length && title.dataset.state==='outside','65');
      expected((await enter('а ки эм?\nла.')).at(-1).dataset.reading==='context','story switches');
      mode.value='two';mode.dispatchEvent(new Event('change'));
      const original='— Эмас а нум?\n— И нум нэпу.';
      await enter(original);
      box.querySelector('.use-short').click();
      expected(el.value===display('— Эмас а нум?\n— Нэпу.'),'caps or dash '+el.value);
      document.getElementById('restore').click();
      expected(el.value===display(original),'undo case');
      for(const form of ['коти','3']){
        const [q,a]=await enter('эмки ти а пи?\n'+form+' ти.');
        expected(q && a && box.querySelector('.scene-total b').innerText==='8 → 7' &&
          a.querySelector('[data-saved]')?.innerText===display(form+'.'),'counting numbers');
      }
      // Insertions keep the writer’s original spelling, including IPA.
      for(const greeting of ['мали, ‹Dana›.', '‹m-m›, мали, ‹Dana›.', 'мэли ‹Dana›!']){
        const [t]=await enter(greeting);
        expected(t?.dataset.reading==='ok' && t.innerText.includes('Dana'),greeting+' '+t?.innerText);
      }
      const named=['мэли ‹Dana [da.na]›, эмкуа а ки лу?', 'и ки лу куа тив.'];
      await enter(named.join('\n'));
      expected(!!box.querySelector('.use-short'),'named greeting');
      box.querySelector('.use-short').click();
      expected(el.value===display(named[0]+'\nтив.'),'keep name and IPA');
      for(const greeting of ['мали, ‹›.', 'мали, ‹Dana.', 'мали, ‹Dana› пи.','мали, «Dana».']){
        expected((await enter(greeting))[0]?.dataset.reading!=='ok',greeting);
      }
      el.value=display('мали, ')+'‹Дана [ˈdana]›.';
      el.dispatchEvent(new Event('input'));
      await Promise.resolve();
      expected(box.querySelector('.turn')?.innerText.includes('‹Дана [ˈdana]›'),'verbatim insertion');
      const place=document.getElementById('samePlace');
      if((await enter('а ри лу тоу эм?\nла.')).at(-1).dataset.reading!=='context') wrong.push('place');
      place.click();
      const totals=[];
      for(const deck of scenes){
        let restored=0, spoken=0, saved=0, choices=0, context=0, outside=0;
        for(const [i,pair] of deck.entries()){
          const t=await enter(pair.join('\n'));
          if (t.length!==2) throw Error('pair '+pair);
          for(const [j,turn] of t.entries()){
            const state=turn.dataset.reading;
            if(state==='outside') {outside++;wrong.push([i+1,pair[j],state]);}
            if(state==='context') context++;
            if(turn.querySelector('[data-expanded]')) restored++;
            spoken+=(pair[j].match(/[аиоуэ]/gu)||[]).length;
            const candidate=turn.querySelector('[data-saved]');
            if(candidate) { saved+=Number(candidate.dataset.saved); choices++; }
          }
          if(box.querySelector('.use-short')){
            box.querySelector('.use-short').click();
            await Promise.resolve();
            if([...box.querySelectorAll('.turn')].some(t=>t.dataset.reading!=='ok')) wrong.push(pair);
            document.getElementById('restore').click();
            if(el.value!==display(pair.join('\n'))) wrong.push(['undo',i+1]);
          }
        }
        totals.push({restored,spoken,saved,choices,context,outside});
      }
      return {totals,wrong};
    },{checks,scenes,lang});
    console.log(lang,result.totals,result.wrong.slice(0,12));
    assert.deepEqual(result.wrong,[]);
    assert.deepEqual(result.totals,[
      {restored:94,spoken:912,saved:103,choices:57,context:0,outside:0},
      {restored:102,spoken:1110,saved:128,choices:68,context:0,outside:0}
    ]);
    await page.goto(pathToFileURL(resolve(root,'index.html')).href+'?lang='+lang);
    await page.locator('a[href$="#conversation"]').click();
    // The HTML select initially says “plain”. Deferred readers apply
    // the requested mode before load, even on a slow first visit.
    await page.waitForURL(/#conversation$/u, {waitUntil:'load'});
    assert.equal(await page.locator('#talkMode').inputValue(),'two');
    assert.equal(await page.locator('#syntax .turn').count(),4);
    assert.ok(await page.locator('#syntax .use-short').isVisible());
    await page.goto(pathToFileURL(resolve(root,'Краткость.html')).href+'?lang='+lang+'#conversation');
    const samples=await page.locator('#conversation .exchange').evaluateAll(cards=>cards.map(c=>[
      c.querySelector('a').href,...[...c.querySelectorAll('[data-utterance]')].map(e=>e.textContent)]));
    assert.equal(samples.length,28);
    for(const [url,ask,full,short] of samples) {
      await page.goto('about:blank');
      await page.goto(url);
      assert.equal(await page.locator('#phrase').inputValue(),ask+'\n'+full);
      await page.locator('.use-short').click();
      assert.equal(await page.locator('#phrase').inputValue(),ask+'\n'+short);
      await page.locator('#restore').click();
      assert.equal(await page.locator('#phrase').inputValue(),ask+'\n'+full);
    }
    await page.goto(pathToFileURL(resolve(root,'index.html')).href+'?lang='+lang);
    await page.locator('a[href$="#speakers"]').click();
    await page.waitForURL(/#speakers$/u, {waitUntil:'load'});
    assert.equal(await page.locator('#talkMode').inputValue(),'group');
    const input=page.locator('#phrase'), scene=page.locator('#syntax');
    const original=await input.inputValue();
    assert.equal(await scene.locator('.names').count(),4);
    await scene.locator('.use-short').click();
    assert.equal(await scene.locator('.turn-link').count(),2);
    assert.ok((await input.inputValue()).startsWith('Mia → Lia: '));
    await scene.locator('.turn-link').last().click();
    assert.ok(await scene.locator('.turn').nth(2).evaluate(e=>e===document.activeElement));
    await page.locator('#restore').click();
    assert.equal(await input.inputValue(),original);
    await page.locator('#quoteSample').click();
    assert.equal(await page.locator('#syntaxTitle').getAttribute('data-state'),'ok');
    assert.equal(await scene.locator('.quoted').count(),3);
    const inner=scene.locator('.quoted .quoted .roles button').last();
    const label=await inner.locator('b,span').last().innerText();
    await inner.click();
    assert.equal(await input.evaluate(e=>e.value.slice(e.selectionStart,e.selectionEnd)),label);
    const issues=await page.evaluate(async lang=>{
      const display=s=>lang==='en'?window.laiuRoman(s):s;
      const el=document.querySelector('#phrase'), box=document.querySelector('#syntax');
      const issue=[];
      document.querySelector('#samePlace').click();
      async function trial(text,state,answer=null) {
        el.value=display(text);el.dispatchEvent(new Event('input'));
        await Promise.resolve();
        const turns=[...box.querySelectorAll(':scope > .turn')];
        const last=turns.at(-1), actual=last?.dataset.reading||'limit';
        const expansion=last?.querySelector(':scope > .line > [data-expanded]')?.innerText || null;
        if(actual!==state || expansion!==(answer&&display(answer))) issue.push([text.slice(0,95),actual,expansion]);
        if(lang==='en' && /[а-яё]/iu.test(box.innerText)) issue.push(['en',box.innerText.slice(-120)]);
      }
      const ask='Mia -> Lia: ', ans='\nLia → Mia: ';
      for(const name of ['мэли ‹Lia›, ','‹Lia›, ','мали, ‹Lia›. ','‹Lia [lia]›, '])
        await trial('Mia: '+name+'эмкуа а ки лу?'+ans+'тив.','ok','и ки лу куа тив.');
      await trial('Mia → Rin: ‹Lia›, эмкуа а ки лу?','context');
      await trial('Mia → Rin: ‹Lia›, эмкуа а ки лу?\nRin → Mia: тив.','context');
      await trial('Mia: а ки лу эм?','context');
      await trial('Mia: вимун, и ки, пувалун.','context');
      await trial('Mia → Lia: мупси… ‹Rin›, а мил и эм?','context');
      await trial(ask+'эмас а пи?'+ans+'ви ари, пувалун.','ok','и пи ви ари, пувалун.');
      await trial(ask+'а мил и эм?'+ans+'вим сули, ла, вимун.','ok','вим сули, и мил а, вимун.');
      await trial('Mia: а ки лу эм?\nRin: ла.','context');
      await trial(ask+'а ки лу эм?\nRin → Dana: а мил и эм?'+ans+'ла.','ok','и ки лу.');
      await trial(ask+'а ки лу эм?\nRin → Lia: а мил и эм?'+ans+'ла.','context');
      await trial(ask+'эмбо а ри?\nRin → Dana: и ки.»'+ans+'тив.','ok','и ри ин тив.');
      await trial(ask+'и мит тэ «— Rin → Dana: а ки эм?\n— Dana → Rin: ла.» эт.','ok');
      await trial(ask+'эмбо а мит тэ «о ки.» эт? эмбо а ри?'+ans+'тив.','context');
      await trial(ask+'эмбо а мит куа и тэ «у мит тэ «и ки.» эт.» эт?\nRin → Lia: и ки.'+ans+'ин там.',
        'ok','и мит куа а тэ «у мит тэ «и ки.» эт.» эт ин там.');
      await trial(ask+'эмбо а ри?\n'+ask+'эмбо о мит тэ «у ки.» эт?'+ans+'ин там.','context');
      await trial(ask+'эмки ти а пи?\n'+ask+'эмас о пи?'+ans+'коти ти.','context');
      await trial(ask+'эмбо а ри? эмкуа а му лу ил?'+ans+'лэм ил, куа у. и ри ин там.'+ans+'ин тив.','context');
      await trial(ask+'и мит тэ «о ки эм?» эт. а ки эм?'+ans+'ла.','ok','и ки.');
      await trial(ask+'пи ло ар эм?'+ans+'ли, ну.','ok','ли, и пи ло ну.');
      await trial(ask+'эмкуа пунат лу?'+ans+'тунис.','ok','и пунат лу куа тунис.');
      for(const q of ['эмас и мит ил?', 'эмас а пи ви вэви?', 'эмас и мит тэ а пи эт?',
          'эмбо и ри ин там?', 'эмбо и мит тэ «и пи.» эт ин там?']) await trial(ask+q,'outside');
      await trial(ask+'а ки лу эм?\n'+ans+'ла.','context');
      await trial('Mia: мэли ‹Lia›, а мит тэ «и ки лу.» эт эм?'+ans+'ли.','ok','и ли мит тэ «и ки лу.» эт.');
      await trial(ask+'и мит тэ «и ки.» эт на о мит тэ «о ки.» эт.','ok');
      for(const quote of ['«у мит тэ „и ки лу.“ эт.»','“и ки лу.”','"и ки лу."','«Lia: и мит: „и ки.“»'])
        await trial(ask+'а мит тэ '+quote+' эт эм?'+ans+'ла.','ok','и мит тэ '+quote+' эт.');
      await trial(ask+'и мит тэ «у мит тэ „и ки лу.» эт.“ эт.','outside');
      await trial(ask+'а мит ло тэ «и ки лу.» эт эм?'+ans+'ла.','ok','и мит ло тэ «и ки лу.» эт.');
      await trial(ask+'а мит куа и тэ «и ки лу.» эт эм?'+ans+'ли.','ok','и ли мит куа а тэ «и ки лу.» эт.');
      await trial(ask+'а ли мит тэ «а ки лу эм?» эт эм?'+ans+'ли.','ok','и мит тэ «а ки лу эм?» эт.');
      await trial(ask+'а мит ло: «и ки лу.» эм?'+ans+'ла.','ok','и мит ло: «и ки лу.».');
      await trial(ask+'а мит тэ «а ки лу эм?» эт.'+ans+'ла.','context');
      await trial(ask+'а мит тэ «и ки лу.» эт эм? а пи эм?'+ans+'ла.','context');
      await trial(ask+'а мит тэ «и ки лу.» эт эм?\nRin → Mia: ла.','context');
      await trial(ask+'и мит тэ «Rin → Dana: а ки лу эм?\nDana → Rin: ла.» эт. о тули тэ «у мит тэ «и мил а.» эт.» эт.','ok');
      await trial(ask+'и мит тэ «— а ки лу эм?\n— ла.» эт.','ok');
      await trial(ask+'а ри тоу эм?'+ans+'ла.','ok','и ри тоу.');
      await trial(ask+'и мит тэ «— а ри тоу эм?\n— ла.» эт.','context');
      for(const s of ['и мит тэ «» эт.','и мит тэ «аноио.» эт.', 'о тули тэ «и мит тэ «и ки лу.» эт.',
          'и мит куа а тэ «о ки.» эт куа у.', 'и мит куа а тэ «о ки.» эт тэ у ру эт.',
          'и мит тэ «о ки.» эт куа а тэ о ру эт.', 'эмас и мит тэ «о ки.» эт?',
          'и мит куа а лэм ил тэ «о ки.» эт лэм ил.']) await trial(ask+s,'outside');
      const wrap=n=>'«'.repeat(n)+'и ки.'+'»'.repeat(n);
      await trial(ask+wrap(8),'ok');
      if(document.documentElement.scrollWidth>innerWidth) issue.push('overflow');
      await trial(ask+wrap(9),'outside');
      await trial(ask+'«'+'и ки. '.repeat(63)+'»','ok');
      await trial(ask+'«'+'и ки. '.repeat(64)+'»','limit');
      return issue;
    },lang);
    assert.deepEqual(issues,[]);
    const groupCost=await page.evaluate(async ({lang,pairs})=>{
      const el=document.querySelector('#phrase'), box=document.querySelector('#syntax');
      const place=document.getElementById('samePlace'), counts=[];
      for(const common of [false,true]) {
        if(place.checked!==common) place.click();
        let total=0,saved=0;
        const clarify=[];
        for(const [i,[q,a]] of pairs.entries()) {
          const s='Mia → Lia: '+q+'\nLia → Mia: '+a;
          el.value=lang==='en'?window.laiuRoman(s):s;
          el.dispatchEvent(new Event('input'));
          await Promise.resolve();
          const turns=[...box.querySelectorAll(':scope > .turn')];
          if(turns.length!==2 || turns.some(t=>t.dataset.reading==='outside')) throw Error(s);
          if(turns.some(t=>t.dataset.reading==='context')) clarify.push(i+1);
          total+=Number(box.querySelector('.scene-total b').innerText.split(' ')[0]);
          for(const node of box.querySelectorAll('[data-saved]')) saved+=Number(node.dataset.saved);
        }
        counts.push([total,saved,clarify]);
      }
      return counts;
    },{lang,pairs:scenes[0]});
    assert.deepEqual(groupCost,[[912,94,[9,58]],[912,103,[]]]);
    // A reference crosses intervening replies but never a change of scene.
    await page.goto(pathToFileURL(resolve(root,'Краткость.html')).href+'?lang='+lang+'#topics');
    assert.equal(await page.locator('#topics .listen').count(),5);
    assert.equal(await page.locator('#topics .cap b').innerText(),'8 → 4');
    await openExample(page,'#topics a');
    assert.equal(await page.locator('#talkMode').inputValue(),'group');
    const roman=text=>page.evaluate(s=>document.documentElement.lang==='en'?window.laiuRoman(s):s,text);
    const opening='Mia → Lia: эмбо а пи ло ви вэви?\nRin → Lia: эмас а ми?\nLia → Rin: мэлут.';
    const final='\nLia → Mia: ';
    const spoken=await roman(opening+final+'лэм вэви, тив.');
    assert.equal(await input.inputValue(),spoken);
    const last=scene.locator(':scope > .turn').last();
    const words='и пи ло ви вэви ин тив.';
    assert.equal(await last.locator('.restored').innerText(),await roman(words));
    assert.equal(await scene.locator('.scene-total b').innerText(),'18');
    await last.locator('.turn-link').click();
    assert.ok(await scene.locator('.turn').first().evaluate(t=>t===document.activeElement));
    await last.locator('.anchor button').click();
    assert.equal(await input.evaluate(e=>e.value.slice(e.selectionStart,e.selectionEnd)),await roman('лэм вэви,'));
    await input.fill(await roman(opening+final+'нулун, лэм вэви, '+words));
    assert.equal(await last.locator('[data-saved]').innerText(),await roman('нулун, лэм вэви, тив.'));
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),await roman(opening+final+'нулун, лэм вэви, тив.'));
    await input.fill(await roman(opening));
    await scene.locator('.reply-to').first().click();
    assert.equal(await input.inputValue(),await roman(opening+final+'#1 '));
    assert.equal(await last.getAttribute('data-reading'),'context');
    await input.pressSequentially(await roman('тив.'));
    assert.equal(await last.locator('.restored').innerText(),await roman(words));
    assert.equal(await scene.locator('.scene-total b').innerText(),'15');
    await last.locator('.speak-topic').click();
    assert.equal(await input.inputValue(),spoken);
    assert.equal(await scene.locator('.scene-total b').innerText(),'18');
    assert.equal(await last.locator('.restored').innerText(),await roman(words));
    await page.locator('#restore').click();
    assert.equal(await input.inputValue(),await roman(opening+final+'#1 тив.'));
    await page.locator('#returnSample').click();
    assert.equal(await last.locator('.speak-topic').count(),1);
    await page.goto(pathToFileURL(resolve(root,'Краткость.html')).href+'?lang='+lang+'#implicit');
    assert.equal(await page.locator('#implicit .listen').count(),1);
    assert.equal(await page.locator('#implicit .cap b').innerText(),'8 → 2');
    await openExample(page,'#implicit a');
    assert.equal(await input.inputValue(),await roman(opening+final+'ин тив.'));
    assert.equal(await last.locator('.restored').innerText(),await roman(words));
    assert.equal(await scene.locator('.scene-total b').innerText(),'16');
    await last.locator('.turn-link').click();
    assert.ok(await scene.locator('.turn').first().evaluate(t=>t===document.activeElement));
    await input.fill(await roman(opening+final+words));
    assert.equal(await scene.locator('.scene-total b').innerText(),'22 → 16');
    assert.equal(await last.locator('[data-saved]').innerText(),await roman('ин тив.'));
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),await roman(opening+final+'ин тив.'));
    assert.equal(await last.locator('.restored').innerText(),await roman(words));
    await page.locator('#restore').click();
    assert.equal(await input.inputValue(),await roman(opening+final+words));
    await page.goto(pathToFileURL(resolve(root,'Краткость.html')).href+'?lang='+lang+'#threads');
    assert.equal(await page.locator('#threads .listen').count(),5);
    assert.equal(await page.locator('#threads .cap b').innerText(),'22 → 18');
    await openExample(page,'#threads a');
    assert.equal(await scene.locator('.scene-total b').innerText(),'18');
    const answers=last.locator(':scope > .line');
    const twoQuestions=scene.locator(':scope > .turn').first().locator(':scope > .line');
    for(const [i,text] of ['тумлу и ки.','и ри ин там.'].entries()){
      assert.equal(await answers.nth(i).locator('.restored').innerText(),await roman(text));
      await answers.nth(i).locator('.part-link').click();
      assert.ok(await twoQuestions.nth(1-i).evaluate(el=>el===document.activeElement));
    }
    const restoredPair=await input.inputValue();
    await input.fill(restoredPair.replace(await roman('тумлу. ин там.'),await roman('тумлу и ки. и ри ин там.')));
    assert.equal(await scene.locator('.scene-total b').innerText(),'22 → 18');
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),restoredPair);
    assert.equal(await last.locator('.part-link').count(),2);
    if(lang==='en') assert.doesNotMatch(await scene.innerText(),/[а-яё]/iu);
    await page.goto(pathToFileURL(resolve(root,'Краткость.html')).href+'?lang='+lang+'#setting');
    assert.equal(await page.locator('#setting .listen').count(),6);
    assert.deepEqual(await page.locator('#setting .turn b').allTextContents().then(s=>s.slice(-3)),['34','28','24']);
    await openExample(page,'#setting a');
    const site=page.locator('#fixedSites'), focus=page.locator('#fixedFocus');
    assert.ok(await site.isChecked() && await focus.isChecked());
    assert.equal(await scene.locator('.scene-total b').innerText(),'24');
    const market=await input.inputValue();
    const marketFull=market.replace(await roman('то. тоу.'),await roman('и ми мулом пува. и нум нэпу ин мэпон.'));
    for(const [i,text] of ['и ми мулом пува.','и нум нэпу ин мэпон.'].entries()){
      assert.equal(await answers.nth(i).locator('.restored').innerText(),await roman(text));
      await answers.nth(i).locator('.cue-link').click();
      assert.ok(await scene.locator(':scope > .turn').nth(1-i).evaluate(el=>el===document.activeElement));
    }
    await input.fill(marketFull);
    assert.equal(await scene.locator('.scene-total b').innerText(),'34 → 24');
    await focus.uncheck();
    assert.equal(await scene.locator('.scene-total b').innerText(),'34 → 27');
    await site.uncheck();
    assert.equal(await scene.locator('.scene-total b').innerText(),'34 → 28');
    await focus.check();await site.check();
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),market);
    await site.uncheck();
    assert.equal(await last.locator('.cue-link').count(),1);
    await site.check();
    await input.fill(market.replace(await roman('и ри ин мэпон.'),await roman('и ри ло ин мэпон.')));
    assert.equal(await last.getAttribute('data-reading'),'context');
    if(lang==='en') assert.doesNotMatch(await page.innerText('#talkControls')+await scene.innerText(),/[а-яё]/iu);
    await page.goto(pathToFileURL(resolve(root,'Краткость.html')).href+'?lang='+lang+'#recall');
    await page.locator('#recallExample summary').click();
    await openExample(page,'#recallExample a');
    assert.equal(await scene.locator('.scene-total b').innerText(),'28 → 15');
    assert.equal(await page.inputValue('#past'),'');
    await scene.locator('.use-short').click();
    const chat=await input.inputValue();
    assert.match(chat,/Lia → Mia: (?:нэпу|nepu)\.\nMia → Lia: (?:лу ролу эм|lu rolu em)\?/);
    assert.deepEqual(await scene.locator('.restored').allTextContents(),
      await Promise.all(['ила нум ло нэпу ин тив.','ила ролу нум лу нэпу ин тив эм?','ила ролу нум лу нэпу ин тив.'].map(roman)));
    assert.match(await scene.locator('.memory-link').innerText(),/ 2$/);
    if(lang==='en') assert.doesNotMatch(await scene.innerText(),/[а-яё]/iu);
    await scene.locator('.memory-link').click();
    assert.ok(await scene.locator(':scope > .turn').nth(1).evaluate(el=>el===document.activeElement));
    await input.fill(chat.split('\n').slice(0,2).join('\n')+'\nMia → Lia: #2 '+await roman('ли.')+'\nLia → Mia: '+await roman('лу ролу эм?'));
    assert.equal(await scene.locator('.memory-link').count(),0);
    assert.equal(await last.getAttribute('data-reading'),'context');
    await page.goto(pathToFileURL(resolve(root,'Краткость.html')).href+'?lang='+lang+'#memory');
    assert.equal(await page.locator('#memory .listen').count(),7);
    assert.deepEqual(await page.locator('#memory .turn b').allTextContents(),['8','9','11','4','6','7','1']);
    await openExample(page,'#memory a');
    const past=page.locator('#past'), linkBack=scene.locator('.memory-link');
    const events=await past.inputValue(), tea=events.split('\n')[0], fullTea=await input.inputValue();
    assert.equal(events,await roman('Mia → Lia: ила нум ло нэпу ин тив.\nMia → Lia: ила нум ло нэпу ин мэпон.'));
    assert.equal(fullTea,await roman('Lia → Mia: ила ролу нум лу нэпу ин тив эм?\nMia → Lia: ла.'));
    const simpleTea=fullTea.replace(await roman('ила ролу нум лу нэпу ин тив эм?'),await roman('лу ролу эм?'));
    assert.equal(await scene.locator('.scene-total b').innerText(),'12 → 7');
    assert.match(await scene.locator('.past-cost').innerText(),/\+17$/);
    await linkBack.click();
    assert.equal(await past.evaluate(el=>el.value.slice(el.selectionStart,el.selectionEnd)),tea);
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),simpleTea.replace(await roman('лу ролу'),await roman('лэм тив, лу ролу')));
    assert.equal(await scene.locator('.restored').first().innerText(),await roman('ила ролу нум лу нэпу ин тив эм?'));
    if(lang==='en') assert.doesNotMatch(await page.innerText('#talkControls')+await scene.innerText()+events,/[а-яё]/iu);
    const tender=await roman('вимун, ');
    await input.fill(fullTea.replace('Lia → Mia: ','Lia → Mia: '+tender));
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),simpleTea.replace(await roman('лу ролу'),await roman('вимун, лэм тив, лу ролу')));
    assert.equal(await scene.locator('.restored').first().innerText(),await roman('вимун, ила ролу нум лу нэпу ин тив эм?'));
    if(lang==='en') assert.doesNotMatch(await scene.innerText(),/[а-яё]/iu);
    await input.fill(simpleTea);
    assert.equal(await linkBack.count(),0);
    assert.equal(await scene.locator(':scope > .turn').first().getAttribute('data-reading'),'context');
    await past.fill(tea);
    assert.match(await scene.locator('.past-cost').innerText(),/\+8$/);
    assert.equal(await linkBack.count(),1);
    await input.fill(fullTea);
    assert.equal(await scene.locator('.scene-total b').innerText(),'12 → 5');
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),simpleTea);
    const vocative='Lia: ‹Mia›, ';
    await input.fill(fullTea.replace('Lia → Mia: ',vocative));
    assert.equal(await scene.locator('.scene-total b').innerText(),'12 → 5');
    await scene.locator('.use-short').click();
    assert.equal(await input.inputValue(),simpleTea.replace('Lia → Mia: ',vocative));
    assert.equal(await scene.locator('.restored').first().innerText(),'‹Mia›, '+await roman('ила ролу нум лу нэпу ин тив эм?'));
    await input.fill(simpleTea);
    await past.fill(tea+'\n???');
    assert.equal(await linkBack.count(),0);
    assert.equal(await scene.locator('.past-warning').count(),1);
    if(lang==='en') assert.doesNotMatch(await scene.innerText(),/[а-яё]/iu);
    await page.locator('#memoryClear').click();
    assert.equal(await past.inputValue(),'');
    await input.fill(tea.slice(0,-1)+await roman(' эм?')+'\nLia → Mia: '+await roman('ла.')+'\n'+simpleTea);
    assert.match(await linkBack.innerText(),/ 2$/);
    await linkBack.click();
    assert.ok(await scene.locator(':scope > .turn').nth(1).evaluate(el=>el===document.activeElement));
    await page.locator('#memoryExample').click();
    await page.locator('#talkMode').selectOption('two');
    assert.equal(await past.inputValue(),'');
    await page.locator('#experiencePanel summary').click();
    await page.locator('#memoryExample').click();
    assert.equal(await scene.locator('.scene-total b').innerText(),'12 → 7');
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    await page.goto(pathToFileURL(resolve(root,'Письмо','Проверка.html')).href+'?lang='+lang+'&conversation=group');
    assert.ok(!(await site.isChecked()) && !(await focus.isChecked()));
    const far=await page.evaluate(async lang=>{
      const display=s=>lang==='en'?window.laiuRoman(s):s;
      const el=document.querySelector('#phrase'), box=document.querySelector('#syntax');
      const issue=[];
      async function trial(text,expected,canSpeak=false) {
        el.value=display(text);el.dispatchEvent(new Event('input'));
        await Promise.resolve();
        const last=box.querySelector(':scope > .turn:last-child');
        const result=last?.querySelector(':scope > .line > [data-expanded]')?.innerText;
        const ok=last?.dataset.reading==='ok';
        if(!last || ok!==!!expected || result!==(expected?display(expected):undefined) ||
           !!last.querySelector('.speak-topic')!==canSpeak)
          issue.push([text.slice(-105),last?.dataset.reading,result,canSpeak]);
        if(lang==='en' && /[а-яё]/iu.test(box.innerText)) issue.push(['en',box.innerText.slice(-120)]);
      }
      const q='Mia → Lia: ', a='\nLia → Mia: ';
      const side='\nRin → Lia: эмас а ми?\nLia → Rin: мэлут.';
      const loc=q+'эмбо а ри?',goal=q+'эмкуа а ки лу?';
      await trial(q+'эмлу а ки?'+side+a+'тумлу.','тумлу и ки.');
      await trial(q+'эмлу а ки лу?'+side+a+'лоло.',null);
      await trial(q+'эмкивэ а ки ло ин тив?'+side+a+'китивэ.','и китивэ ки ло ин тив.');
      await trial(loc+side+'\nLia: мэли ‹Mia›, ин там.','мэли ‹Mia›, и ри ин там.');
      await trial(loc+'\n'+q+'эмбо а ки лу?'+a+'ин тив.',null);
      await trial(loc+side+a+'ин там.','и ри ин там.');
      await trial(loc+side+a+'там.',null);
      await trial(loc+side+a+'ин тив.'+side+a+'ин там.',null);
      await trial(loc+'\n'+loc+side+a+'ин тив.',null);
      await trial(loc+'\n'+goal+side+a+'куа тив.','и ки лу куа тив.');
      await trial(loc+'\n'+goal+side+a+'куа тив.'+a+'ин там.','и ри ин там.');
      await trial(q+'эмэн а му лу ил куа и?'+side+a+'эн у.','и му лу ил эн у куа а.');
      await trial(q+'эмкуа а му лу ил эн у?\n'+q+'эмэн а му лу ил куа и?'+a+'и му лу ил эн у куа а.'+side+a+'эн о.',null);
      await trial(q+'и мит тэ «эмбо а ри?» эт.'+side+a+'ин тив.',null);
      await trial(loc+side+'\n'+a+'ин тив.',null);
      const scene=q+'а пи ло ви вэви эм?\nRin → Lia: эмас а ми?\nLia → Rin: мэлут.';
      const phrase='и пи ло ви вэви.';
      await trial(scene+a+'ла.',null);
      await trial(scene+a+'лэм вэви, ла.',phrase);
      await trial(scene+a+'лэм вэви, ла, вимун.','и пи ло ви вэви, вимун.');
      await trial(scene+'\nLia: мэли ‹Mia›, лэм вэви, ла.',phrase);
      await trial(scene+a+'#1 ла.',phrase,true);
      await trial(scene+a+'↩1 ли.','и ли пи ло ви вэви.',true);
      for(const b of ['#0','#-1','#1.5','#2','#3','#4','#5','#0999','#1 лэм вэви,','лэм тив,'])
        await trial(scene+a+b+' ла.',null);
      await trial(scene+'\n'+a+'лэм вэви, ла.',null);
      await trial(scene+'\n'+a+'#1 ла.',null);
      await trial(scene+'\nDana → Mia: #1 ла.',null);
      await trial(scene+'\nLia: #1 ла.',null);
      const competing=scene+'\n'+q+'а пи лу вэви эм?';
      await trial(competing+a+'лэм вэви, ла.',null);
      await trial(competing+a+'лэм ви вэви, ла.',phrase);
      await trial(competing+a+'#1 ла.',phrase,true);
      await trial(competing+a+'#4 ла.','и пи лу вэви.');
      await trial(q+'а пи ил эм? а пи вус эм?'+a+'#1 ла.',null);
      await trial(q+'а пи ил эм? а пи вус эм?'+a+'лэм вус, ла.','и пи вус.');
      await trial(q+'эмкуа а му лу ил? эмэн а кэ ло вус?'+a+'#1 эн а.','и кэ ло вус эн а.');
      for(const other of ['и мит тэ у ки. а ми ил эм?','и мит тэ «у ки.». а ми ил эм?',
           'а сум лу ка тэ ил на вус эт эм?','а тэ пи ил на ко вус эт эм?','#0 а ми ил эм?','а ми ил эм?»'])
        await trial(q+'а пи ил эм?\n'+q+other+a+'лэм ил, ла.',null);
      await trial(q+'а пи ил эм?\n'+q+'и мит тэ у сум тэ нэпу на вус эт на у пи ил эт.'+a+'лэм ил, ла.','и пи ил.');
      await trial(q+'и мит тэ «а пи ил эм?» эт.'+a+'лэм ил, ла.',null);
      await trial(q+'и мит тэ «Lia → Mia: а пи ил эм?\nMia → Lia: #1 ла.» эт.'+a+'#1 ла.',null);
      await trial(q+'и мил а.\nRin → Lia: мали.'+a+'#1 вимун, на мил.','вимун, и мил а.');
      await trial(q+'ам ир пи ло ти.\nRin → Lia: мали.'+a+'лэм ти, лу ролу эм?','ам ир ролу пи лу ти эм?');
      await trial(q+'а ки ло куа тив.\nRin → Lia: мали.'+a+'лэм тив, ки ки эм?','и ки ло ки куа тив эм?');
      await trial(q+'и кэ ло ил эн а.\nRin → Lia: мали.'+a+'лэм ил, лу ролу эм?','а ролу кэ лу ил эн и эм?');
      await trial(q+'ам ир пи ло ти.'+a+'лу ролу эм?\n'+q+'ли.','ли ам ир ролу пи лу ти.');
      await trial(q+'ии ки ло куа тив.'+a+'лэм тив, лу ролу эм?',null);
      const mode=document.getElementById('talkMode');
      mode.value='two';mode.dispatchEvent(new Event('change'));
      await trial('а пи ил эм?\nмалу.\nмалу.\nлэм ил, ла.','и пи ил.');
      await trial('а пи ил эм?\nмалу.\n#1 ла.',null);
      await trial('эмкуа а ки лу?\nэмас а ми?\nмэлут.\nкуа тив.','и ки лу куа тив.');
      await trial('эмбо а ри?\n'+'малу.\n'.repeat(62)+'ин тив.','и ри ин тив.');
      await trial('а пи ил эм?\n'+'малу.\n'.repeat(62)+'#1 ла.','и пи ил.',true);
      return issue;
    },lang);
    assert.deepEqual(far,[]);
    assert.deepEqual(errors,[]);
    await page.close();
  }
} finally { await browser.close(); }
