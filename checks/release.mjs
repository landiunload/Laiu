// Run against the exact published bytes, including user-facing hidden panels.
import assert from 'node:assert/strict';
import {assertTextInk} from './lettering.mjs';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {readFileSync} from 'node:fs';

const root=resolve(process.argv[2]||'docs');
const manifest=JSON.parse(readFileSync(resolve(root,'manifest.json')));
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE||'playwright-core');
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];
const clean=(value,where)=>assert.doesNotMatch(value,/[а-яё]/i,where+' '+value.slice(0,200));
try{
  for(const [lang,width] of [['en',360],['ru',1180]]){
    const en=lang==='en';
    const page=await browser.newPage({offline:true,viewport:{width,height:800}});
    page.setDefaultTimeout(7500);
    page.on('pageerror',e=>errors.push(e.message));
    page.on('requestfailed',r=>{if(r.url().startsWith('file:') &&
      !(r.url()===pathToFileURL(resolve(root,'book.local.js')).href &&
        decodeURI(page.url()).includes('/Книга.html?') &&
        r.failure()?.errorText==='net::ERR_FILE_NOT_FOUND')) errors.push(r.url())});
    const open=async(file,hash='')=>{
      await page.goto(pathToFileURL(resolve(root,file)).href+'?lang='+lang+hash);
      await page.evaluate(()=>document.fonts.ready);
      assert.equal(await page.getAttribute('html','lang'),lang,file);
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),file);
      assert.doesNotMatch(await page.innerText('body'),/эксперимент|experimental|awaiting review|__FOOTER__/i,file);
    };
    for(const file of Object.keys(manifest.sha256).filter(p=>p.endsWith('.html'))) await open(file);
    await open('index.html');
    assert.deepEqual(await page.evaluate(()=>Object.keys(window.laiuClips).sort()),['и ки.','ии ки.']);
    assert.equal(await page.evaluate(()=>performance.getEntriesByType('resource').some(
      entry=>/(course|words)\.js(?:$|[?#])/.test(entry.name))),false);
    await page.locator('button.listen').first().click();
    await page.waitForFunction(()=>document.querySelector('button.listen').dataset.state==='playing');
    await page.waitForFunction(()=>document.querySelector('button.listen').dataset.state==='idle');
    assert.equal(await page.innerText('#edition'),manifest.edition);
    const dictionary = page.locator('a[href$="#dictionary"]');
    assert.match(await dictionary.innerText(),lang==='en' ? /2,168 forms/ : /2 168 форм/);
    await page.click('#tryFlow');
    assert.equal(await page.inputValue('#scriptFace'),'FlowNarrow');
    assert.equal(await page.locator('.listen').count(),2);
    await open('Тетрадь.html','#extra');
    assert.equal(await page.inputValue('#scene'),'101');
    await page.uncheck('#script');
    const scenes=await page.evaluate(async()=>{
      const result=[];
      const input=document.querySelector('#scene');
      for(let n=1;n<=117;n++){
        input.value=n;
        input.dispatchEvent(new Event('input'));
        await Promise.resolve();
        document.querySelector('#options button').click();
        await Promise.resolve();
        await Promise.resolve();
        result.push([document.querySelector('#play').innerText,document.querySelectorAll('#turns .listen').length]);
      }
      return result;
    });
    for(const [i,[text,count]] of scenes.entries()){
      assert.equal(count,2,'scene '+(i+1));
      if(en) clean(text,'scene '+(i+1));
    }
    await page.fill('#scene','118');
    assert.match(await page.innerText('#state'),/117/);
    await open('Тетрадь.html','#dictionary');
    await page.fill('#meaning',en?'yesterday':'вчера');
    assert.equal(await page.locator('#results .listen').count(),1);
    await page.check('#script');
    // Compare the ink of short letters, then the whole ascender/descender
    // envelope against the surrounding language at its actual reading size.
    for(const family of ['BloomNarrow','FlowNarrow','MonoNarrow']){
      await page.selectOption('#scriptFace',family);
      const ink=await page.locator('#results code').first().evaluate(async el=>{
        const ctx=document.createElement('canvas').getContext('2d');
        async function height(style,word){
          const font=style.fontSize+' '+style.fontFamily;
          await document.fonts.load(font,word);
          ctx.font=font;
          const m=ctx.measureText(word);
          return m.actualBoundingBoxAscent+m.actualBoundingBoxDescent;
        }
        const form=getComputedStyle(el), body=getComputedStyle(el.parentElement);
        const en=document.documentElement.lang==='en';
        return [form.fontFamily,await height(form,'ивэ'),await height(body,en?'oven':'весна'),
          await height(form,'лут'),await height(body,en?'playful':'буду')];
      });
      const [face,letter,base,word,line]=ink;
      await assertTextInk(page,family);
      assert.ok(face.includes(family) && Math.abs(letter-base)<=1 && Math.abs(word-line)<=2,JSON.stringify(ink));
    }
    await open('Смысл.html');
    await page.evaluate(()=>document.querySelectorAll('details').forEach(e=>e.open=true));
    assert.equal(await page.locator('.listen').count(),await page.locator('[data-utterance]').count());
    assert.equal(await page.locator('a[href*="card="]').count(),20);
    if(en) clean(await page.innerText('body'),'guide');
    const quotes=await page.locator('a[href*="card="]').evaluateAll(links=>links.map(a=>{
      const query=new URL(a.href).searchParams;
      const frame=a.closest('details')||a.closest('article');
      return {id:query.get('card')+(query.get('side')||'a')+(query.get('full')?'full':'short'),
              text:frame.querySelector('[data-utterance]').dataset.utterance};
    }));
    await open('Письмо/Мысль.html');
    await page.uncheck('#script');
    await page.evaluate(()=>document.querySelectorAll('details').forEach(e=>e.open=true));
    if(en) clean(await page.innerText('body'),'map help');
    for(let i=0;i<10;i++){
      await page.selectOption('#card',String(i));
      for(const side of ['a','b']){
        await page.click('#'+side);
        for(const mode of ['short','full']){
          await page.click('#'+mode);
          assert.equal(await page.locator('#narration .listen').count(),1,mode+' '+i+side);
          const quote=quotes.find(q=>q.id===String(i+1)+side+mode);
          if(quote) assert.equal(await page.getAttribute('#narration span','data-utterance'),quote.text,quote.id);
          if(en) clean(await page.innerText('#reading'),'map '+i+side);
        }
      }
    }
    await page.click('#less');
    assert.equal(await page.locator('#narration .listen').count(),0);
    await open('Письмо/Чтение.html');
    await page.click('#start');
    for(let i=0;i<12;i++){
      if(en) clean(await page.innerText('#options'),'reading');
      await page.click('#unknown');
    }
    assert.equal(await page.locator('#result tbody tr').count(),3);
    if(en) clean(await page.innerText('#result'),'reading score');
    assert.match(await page.innerText('#result'),/12/);
    console.log(lang,width,'px · all pages, 117 scenes, 40 readings, three fonts');
    await page.close();
  }
  assert.deepEqual(errors,[]);
}finally{await browser.close()}
