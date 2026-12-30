// Exercise the actual course offline. Learn the two facts only from the player cards.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root=resolve(process.argv[2]||'docs');
const url=pathToFileURL(resolve(root,'Неделя.html')).href;
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];
try{
  for(const [lang,width] of [['ru',1120],['en',320]]){
    const en=lang==='en';
    const page=await browser.newPage({offline:true,viewport:{width,height:800}});
    page.setDefaultTimeout(5800);
    page.on('pageerror',e=>errors.push(e.message));
    page.on('requestfailed',r=>errors.push(r.url().slice(0,120)));
    page.on('request',r=>{if(!/^(file|data):/.test(r.url()))errors.push(r.url().slice(0,120))});
    await page.goto(url+'?lang='+lang);
    const fit=async()=>{
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),page.url());
      if(en){
        const text=await page.evaluate(()=>{
          const el=document.body.cloneNode(true);
          el.querySelectorAll('script,.native,style').forEach(n=>n.remove());
          return el.textContent;
        });
        assert.doesNotMatch(text,/[а-яё]/i);
      }
    };
    await fit();
    // Decode the 40 full and short question/answer pairs as played by Chrome.
    const timings=await page.evaluate(async()=>{
      const ctx=new OfflineAudioContext(1,1,22050);
      const cache=new Map();
      async function seconds(key){
        if(!cache.has(key)){
          const bytes=Uint8Array.from(atob(laiuClips[key]),c=>c.charCodeAt(0));
          cache.set(key,(await ctx.decodeAudioData(bytes.buffer)).duration);
        }
        return cache.get(key);
      }
      const seen=new Set(), totals=[0,0];
      for(let d=0;d<7;d++){
        document.querySelectorAll('#tabs button')[d].click();
        for(const el of document.querySelectorAll('#lesson .grid .panel')){
          const ask=el.querySelector('[data-utterance]').dataset.utterance;
          for(const row of el.querySelectorAll('details')){
            const [full,brief]=Array.from(row.querySelectorAll('[data-utterance]'),el=>el.dataset.utterance);
            if(seen.has(ask+full))continue;
            seen.add(ask+full);
            const q=await seconds(ask), a=await seconds(full), b=await seconds(brief);
            if(!(a>b && b>0))throw Error(full);
            totals[0]+=q+a;
            totals[1]+=q+b;
          }
        }
      }
      document.querySelector('#tabs button').click();
      return [seen.size,...totals.map(t=>t.toFixed(2))];
    });
    assert.deepEqual(timings,[40,'111.28','84.24']);
    const tab=async day=>page.locator('#tabs button').nth(day-1).click();
    const game=page.locator('#pair');
    const go=()=>game.locator('button.primary').click();
    const checkGate=async()=>{
      assert.equal(await game.locator('strong,select,.form,.soft').count(),0);
      assert.equal(await page.locator('#lesson > *').count(),0);
    };
    const gameRun=async(id,wrong=false)=>{
      await page.locator('[data-scene="'+id+'"]').click();
      const values=[];
      for(let who=0;who<2;who++){
        await checkGate();
        await go();
        assert.equal(await game.locator('strong').count(),1);
        values.push(await game.locator('strong').innerText());
        await fit();
        await go();
      }
      const buttons=game.locator('button');
      await buttons.nth(1).click();
      await buttons.first().click();
      await go();
      for(let i=0;i<2;i++){
        await checkGate();
        await go();
        assert.ok(await game.locator('button.primary').isDisabled());
        for(const [j,label] of values.entries()){
          const select=game.locator('select').nth(j);
          assert.equal(await select.inputValue(),'');
          await select.selectOption({label});
          if(wrong && !i && j)await select.selectOption((await select.inputValue())==='0'?'1':'0');
        }
        await game.locator('select').nth(2).selectOption(i?'3':'5');
        if(id===0 && i===1){
          await page.click('#lang');
          await page.click('#lang');
          assert.equal(await game.locator('select').nth(2).inputValue(),'3');
        }
        await go();
      }
      const text=await game.innerText();
      assert.equal(text.includes('×'),wrong,text);
      assert.match(text,/A 5 · B 3/);
      assert.match(text,/(Clarifications|Переспросы) 1/);
      assert.equal(await game.locator('.listen').count(),6);
      await fit();
      if(id===0 && wrong){
        await game.locator('button:not(.listen)').first().click();
        await checkGate();
        await go();
        assert.match(await game.innerText(),en?/Treat order/i:/Хочется к чаю/i);
        await game.locator('button').last().click();
      }else await go();
    };
    await gameRun(0,true);
    assert.match(await page.innerText('#counter'),/0\/12/);
    let count=0;
    for(let d=1;d<=7;d++){
      await tab(d);
      await page.evaluate(()=>document.querySelectorAll('#lesson details').forEach(x=>x.open=true));
      await fit();
      assert.equal(await page.locator('.line .form').count(),await page.locator('.line button.listen').count());
      const ear=page.locator('#ear');
      if(d===1){
        await ear.locator('button.primary').click();
        await ear.locator('[role=status]').waitFor({state:'attached'});
        await page.waitForFunction(()=>!document.querySelector('#ear [role=status]').parentElement.hidden);
      }else await ear.locator('button').nth(3).click();
      const solve=async el=>{
        const buttons=el.locator('[role=status]').locator('..').locator('button');
        for(const b of await buttons.all()){
          if(await b.isDisabled())break;
          await b.click();
        }
      };
      await solve(ear);
      if(d===4){
        await page.click('#pal button.primary');
        const input=page.locator('#pal input');
        for(const a of ['?','tiv','ла','nuu','li']){
          await input.fill(a);
          await input.press('Enter');
          if(a==='?')assert.equal(await input.getAttribute('aria-invalid'),'true');
        }
        assert.equal(await page.locator('#pal li').count(),4);
        await fit();
      }
      if(d===6){
        const tale=page.locator('#story');
        await tale.locator('button.primary').click();
        await tale.locator('article.soft').waitFor();
        await tale.locator('button.primary').click();
        assert.equal(await tale.locator('article.soft').count(),0);
        await tale.locator('button').nth(1).click();
        assert.equal(await tale.locator('article p:visible').count(),9);
        await solve(tale);
        await fit();
      }
      assert.equal(await page.locator('#tabs .passed').count(),d);
      const scenes=await page.locator('[data-scene]').evaluateAll(list=>list.map(b=>Number(b.dataset.scene)));
      for(const id of scenes){
        assert.equal(id,count++);
        await gameRun(id);
      }
    }
    assert.equal(count,12);
    await page.reload();
    assert.match(await page.innerText('#counter'),/7\/7.*12\/12/);
    const marks=await page.evaluate(()=>JSON.parse(localStorage.getItem('laiu.week.1')));
    assert.equal(marks.length,21);
    assert.ok(marks.every(m=>/^(ear[1-7]|pair(?:[0-9]|1[01])|pal|story)$/.test(m)));
    page.once('dialog',d=>d.accept());
    await page.click('#reset');
    assert.match(await page.innerText('#counter'),/0\/7.*0\/12/);
    await page.addInitScript(()=>Object.defineProperty(window,'localStorage',{get(){throw Error('disabled')}}));
    await page.goto(url+'?lang='+lang+'&storage=off#story');
    assert.equal(await page.locator('#story article').count(),9);
    assert.match(await page.innerText('#storage'),en?/unavailable/:/недоступно/);
    await page.close();
  }
  assert.deepEqual(errors,[]);
  console.log('Seven days · two players, 12 challenges, independent answers, story, Lia, local progress · RU/EN · OK');
}finally{await browser.close()}
