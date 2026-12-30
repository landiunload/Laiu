// Public page integration, with no microphone, model downloads or external traffic.
// The test model exercises the interface and the rejection path, not language quality.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE||'playwright-core');
const root=resolve(process.argv[2]||'docs');
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];
try{
  const page=await browser.newPage({offline:true,viewport:{width:360,height:800}});
  page.setDefaultTimeout(12000);
  page.on('pageerror',e=>{errors.push(e.message);console.error(e.message)});
  page.on('request',r=>{if(!/^(file|data):/.test(r.url()))errors.push(r.url().slice(0,120))});
  await page.addInitScript(()=>{
    window.device={mic:0,prompts:[],closed:0,opened:0};
    Object.defineProperty(navigator,'mediaDevices',{value:{
      async getUserMedia(){
        device.mic++;
        const ctx=device.context=new AudioContext();
        await ctx.resume();
        const dest=ctx.createMediaStreamDestination();
        const source=ctx.createBufferSource();
        source.buffer=await ctx.decodeAudioData(Uint8Array.from(atob(laiuClips['мали']),x=>x.charCodeAt(0)).buffer);
        source.connect(dest);
        source.start(ctx.currentTime+.14);
        device.stream=dest.stream;
        return dest.stream;
      }
    }});
    Object.defineProperty(window,'LanguageModel',{value:{
      availability:async()=>device.mode?'available':'downloadable',
      async create(){
        device.opened++;
        return {
          async prompt(text,{responseConstraint,signal}){
            device.prompts.push(text);
            if(device.mode==='wait')return new Promise((resolve,reject)=>{
              signal.addEventListener('abort',()=>reject(Error('aborted')),{once:true});
            });
            if(!responseConstraint.properties.frames)throw Error('Missing schema');
            const object=({unknown:'xyz',register:'dumbass'})[device.mode]||'music';
            const subject=device.mode==='speaker'?'you':'I';
            return JSON.stringify({reaction:'other',quality:'small',frames:[{subject,verb:'love',object,mood:'say'}]});
          },
          destroy(){device.closed++}
        };
      }
    }});
  });
  await page.goto(pathToFileURL(resolve(root,'Лия.html')).href+'?lang=ru',{timeout:60000});
  const fit=async()=>assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1));
  const draft=page.locator('#draft');
  const output=page.locator('#log .soft p.form:not(.hot)').last();
  const send=async text=>{
    await draft.fill(text);
    await page.click('#submit');
    await page.waitForFunction(()=>!document.getElementById('draft').value);
  };
  assert.deepEqual(errors,[]);
  assert.equal(await page.innerText('#title'),'Разговор с Лией');
  assert.equal(await page.evaluate(()=>device.mic+device.opened),0);
  await fit();
  await page.click('#suggest button:first-child');
  assert.equal(await draft.inputValue(),'мали.');
  await page.check('#auto');
  await page.click('#submit');
  assert.equal(await output.innerText(),'мали. эмас а мил?');
  await page.locator('.soft .listenNow[aria-pressed=true]').waitFor();
  await page.waitForFunction(()=>document.getElementById('silence').hidden);
  assert.equal(await page.innerText('#notice'),'');
  await page.uncheck('#auto');
  await send('nepu.');
  await send('эмас и мил?');
  assert.equal(await output.innerText(),'нэпу.');
  assert.equal(await page.locator('#log .hot').count(),0);
  await page.click('#lang');
  assert.equal(await output.innerText(),'nepu.');
  assert.equal(await page.innerText('#title'),'Talk to Lia');
  await page.click('#clearChat');
  await page.click('#lookupTitle');
  await page.fill('#find','tusar');
  assert.equal(await page.locator('#hits button.pick').count(),0);
  await draft.fill('i mil');
  await page.fill('#find','tea');
  await page.locator('#hits button.pick').first().click();
  assert.equal(await draft.inputValue(),'i mil nepu');
  await draft.fill('i mil nu.');
  await draft.evaluate(el=>el.setSelectionRange(6,8));
  await page.locator('#hits button.pick').first().click();
  assert.equal(await draft.inputValue(),'i mil nepu.');
  await fit();
  await page.click('#lookupTitle');
  await draft.fill('i miil.');
  await page.click('#preview');
  assert.equal(await draft.inputValue(),'i miil.');
  await page.locator('#before button.fix').filter({hasText:'i mi il.'}).click();
  assert.equal(await draft.inputValue(),'i mi il.');
  assert.equal(await page.locator('#log article').count(),0);
  await page.click('#persona');
  await page.click('#stay');
  assert.equal(await draft.inputValue(),'i mi il.');
  await page.click('#persona');
  await page.click('#acceptRough');
  assert.equal(await draft.inputValue(),'');
  await send('i miil.');
  assert.equal(await page.locator('#log .soft .form.hot').innerText(),'kes! a ri tusar em?');
  assert.equal(await page.locator('.soft .listenNow').isEnabled(),true);
  assert.ok(await page.locator('.feedback .fix').count());
  await page.click('#persona');
  assert.equal(await page.locator('#log article').count(),0);
  await page.click('#choose');
  await page.click('#enable');
  assert.match(await page.innerText('#modelState'),/No ready model/);
  assert.equal(await page.evaluate(()=>device.opened+device.mic),0);
  await page.evaluate(()=>{device.mode='valid'});
  await page.click('#enable');
  await page.fill('#topic','Songs and music');
  await send('mali.');
  await send('a mil bimosu em?');
  assert.equal(await output.innerText(),'i mil bimosu.');
  assert.match(await page.locator('.soft').last().innerText(),/Model reply/);
  const prompts=await page.evaluate(()=>device.prompts);
  assert.equal(prompts.length,1);
  assert.match(prompts[0],/Songs and music/);
  assert.match(prompts[0],/Hi! What do you love/);
  assert.match(prompts[0],/Lia to love music yes\/no/);
  for(const mode of ['unknown','speaker','register']){
    await page.evaluate(m=>{device.mode=m},mode);
    await send('a mil nu em?');
    assert.equal(await output.innerText(),'i mil nu.');
    assert.match(await page.locator('.soft').last().innerText(),/practice mode/);
  }
  await page.evaluate(()=>{device.mode='wait'});
  await draft.fill('a mil nu em?');
  await page.click('#submit');
  await page.locator('#cancel').waitFor();
  await page.click('#cancel');
  await page.waitForFunction(()=>device.opened===device.closed);
  assert.equal(await draft.inputValue(),'a mil nu em?');
  await page.click('#clearChat');
  await page.getByRole('button',{name:'Speak',exact:true}).click();
  const finish=page.getByRole('button',{name:'Finish',exact:true});
  await finish.waitFor();
  await page.waitForTimeout(1400);
  await finish.click();
  const insert=page.getByRole('button',{name:'Insert phrase',exact:true});
  await insert.waitFor();
  assert.equal(await draft.inputValue(),'');
  await insert.click();
  assert.match(await draft.inputValue(),/^[aeioupbtkvsmnrl ]+$/);
  assert.equal(await page.locator('#log article').count(),0);
  assert.equal(await page.evaluate(()=>device.stream.getTracks().every(t=>t.readyState==='ended')),true);
  await page.evaluate(()=>device.context.close());
  await fit();
  assert.deepEqual(errors,[]);
  console.log('Lia · public page · RU/EN, listening, dictation, hints, recall, consent, model contract, rejection and cancellation OK');
}finally{await browser.close()}
