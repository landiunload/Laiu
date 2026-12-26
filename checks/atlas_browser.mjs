// Optional browser regression. Use a local playwright-core and installed Chrome.
// No browser profile or network service is required.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE||'playwright-core');
const url=pathToFileURL(resolve('Атлас/index.html')).href;
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];
const faces={
  BloomNarrow:'LaiuBloomNarrow-Regular',
  FlowNarrow:'LaiuFlowNarrow-Regular',
  MonoNarrow:'LaiuMonoNarrow-Regular',
  Hand:'LaiuHand',
  Laiu:'Laiu',
  Compact:'LaiuCompact'
};
const ipaFiles={BloomIPA:faces.BloomNarrow,MonoIPA:faces.MonoNarrow,Extended:'LaiuExtended'};
async function checkFragments(){
  const page=await browser.newPage({offline:true});
  page.setDefaultTimeout(4500);
  page.on('pageerror',e=>errors.push(String(e)));
  await page.addInitScript(()=>{
    window.changes=0;
    addEventListener('hashchange',()=>window.changes++);
  });
  const link=hash=>page.goto(url+'#'+hash);
  const title='#inspector .head .glyph';
  async function check(id){
    assert.equal(await page.textContent(title),id);
    assert.equal(decodeURIComponent(new URL(page.url()).hash),'#'+id);
    assert.equal(await page.inputValue('#font'),'FlowNarrow');
    assert.equal(await page.getAttribute('html','lang'),'en');
  }
  async function navigate(action,id){
    const before=await page.evaluate(()=>window.changes);
    await action();
    await page.waitForFunction(n=>window.changes>n,before);
    await check(id);
  }
  await page.goto(url);
  await page.selectOption('#font','FlowNarrow');
  await page.click('#lang');
  await check('мэли');
  await page.click('[data-act=connect]');
  await navigate(()=>link('бис'),'бис');
  assert.equal(await page.innerText('[data-act=connect]'),'Find path');
  assert.equal(await page.locator('#inspector .trace').count(),0);
  await navigate(()=>page.goBack(),'мэли');
  assert.equal(await page.locator('[data-act=prev]').count(),0);
  await navigate(()=>page.goForward(),'бис');
  await page.click('[data-act=prev]');
  await check('мэли');
  await page.click('[data-act=next]');
  await check('бис');
  await navigate(()=>link('unknown'),'бис');
  await navigate(()=>link('%ZZ'),'бис');
  await navigate(()=>link(''),'мэли');
  await page.close();
  console.log('Atlas · fragment links, browser and graph history');
}
async function checkTypefaces(width){
  const page=await browser.newPage({viewport:{width,height:815},offline:true});
  page.setDefaultTimeout(4500);
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('requestfailed',r=>errors.push(r.url()));
  const files=new Set();
  page.on('response',r=>{if(r.request().resourceType()==='font')files.add(decodeURI(r.url()).split('/').pop())});
  // The graph uses canvas rather than the DOM. Keep instrumentation on this
  // page only, away from the separate animation timing measurements.
  await page.addInitScript(()=>{
    const fill=CanvasRenderingContext2D.prototype.fillText;
    window.drawnFaces=new Set();
    window.drawnIPA=new Set();
    CanvasRenderingContext2D.prototype.fillText=function(text,...args){
      if(this.canvas.id==='sky'&&text==='мэли')window.drawnFaces.add(this.font);
      if(this.canvas.id==='sky'&&text==='t͡ʃ')window.drawnIPA.add(this.font);
      return fill.call(this,text,...args);
    };
  });
  const client=await page.context().newCDPSession(page);
  await client.send('DOM.enable');
  await client.send('CSS.enable');
  async function platformFonts(selector,expectedNodes){
    const {root}=await client.send('DOM.getDocument');
    const {nodeIds}=await client.send('DOM.querySelectorAll',{nodeId:root.nodeId,selector});
    if(expectedNodes!==null)assert.equal(nodeIds.length,expectedNodes,selector);
    else assert.ok(nodeIds.length,selector);
    return Promise.all(nodeIds.slice(0,expectedNodes??1).map(async nodeId=>
      (await client.send('CSS.getPlatformFontsForNode',{nodeId})).fonts));
  }
  async function rendered(selector,face,glyphCount=null,expectedNodes=null){
    await page.waitForSelector(selector);
    await page.evaluate(()=>document.fonts.ready);
    assert.equal(await page.locator(selector).first().evaluate(el=>getComputedStyle(el).fontFamily),face);
    assert(await page.evaluate(name=>[...document.fonts].some(f=>f.family===name&&f.status==='loaded'),face));
    const file=ipaFiles[face]||faces[face];
    assert(files.has(file+'.ttf'),file);
    const postscript=face==='Laiu'?'LaiuScript-Regular':file.endsWith('-Regular')?file:file+'-Regular';
    for(const fonts of await platformFonts(selector,expectedNodes)){
      assert(fonts.length===1 && fonts[0].isCustomFont && fonts[0].glyphCount>0,JSON.stringify(fonts));
      assert.equal(fonts[0].postScriptName,postscript);
      if(glyphCount!==null)assert.equal(fonts[0].glyphCount,glyphCount,selector);
    }
  }
  await page.goto(url);
  assert.equal(await page.inputValue('#font'),'BloomNarrow');
  assert.equal(await page.evaluate(()=>localStorage.getItem('laiu.font')),null);
  const restore=page.locator('#useBloom');
  assert.equal(await restore.count(),1);
  assert(await restore.isHidden());
  for(const name of Object.keys(faces)){
    await page.selectOption('#font',name);
    const historical=['Laiu','Hand','Compact'].includes(name);
    assert.equal(await restore.isVisible(),historical);
    await rendered('#inspector .head .glyph',name);
    await page.waitForFunction(name=>window.drawnFaces.has('19px '+name),name);
    await page.click('[data-tab=map]');
    await rendered('.core .glyph',name);
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    await page.reload();
    assert.equal(await page.inputValue('#font'),name);
    assert.equal(await restore.isVisible(),historical);
    await rendered('#inspector .head .glyph',name);
  }
  assert.match(await restore.innerText(),/прежнее.*Bloom Narrow/i);
  await page.click('#lang');
  assert.match(await restore.innerText(),/earlier.*Bloom Narrow/i);
  await page.click('#lang');
  await page.fill('#find','нар ил');
  await restore.press('Enter');
  assert.equal(await page.inputValue('#find'),'нар ил');
  assert.equal(await page.inputValue('#font'),'BloomNarrow');
  await page.selectOption('#font','Hand');
  await restore.click();
  assert(await restore.isHidden());
  assert.equal(await page.inputValue('#find'),'нар ил');
  assert.equal(await page.inputValue('#font'),'BloomNarrow');
  assert.equal(await page.evaluate(()=>localStorage.getItem('laiu.font')),'BloomNarrow');
  await page.reload();
  assert(await restore.isHidden());
  await rendered('#inspector .head .glyph','BloomNarrow');
  await page.click('[data-tab=signs]');
  assert.deepEqual(await page.locator('#view .glyph.tie').allTextContents(),['ки','ли','эм','вэ','лу']);
  assert.match(await page.innerText('#view'),/Compact.*историч/i);
  await rendered('#view .glyph.tie','Compact');
  await rendered('#view .glyph.letter','BloomNarrow');
  await page.click('[data-tab=names]');
  // The actual list has 40 extra symbols and 8 tied pairs. Add the 15 base
  // IPA symbols and the other tie spelling only on this temporary test page.
  await page.evaluate(()=>{
    const pairs=Object.keys(window.LAIU.ext).filter(s=>s.includes('͡')).join('');
    for(const [id,text] of [['baseIPA',window.LAIU.ipa],['lowerIPA',pairs.replaceAll('͡','͜')],
                            ['separateIPA',pairs.replaceAll('͡','')]]){
      const probe=document.createElement('span');
      probe.id=id;probe.className='glyph ipa';probe.textContent=text;
      document.body.append(probe);
    }
  });
  const choices={BloomNarrow:'BloomIPA',FlowNarrow:'BloomIPA',MonoNarrow:'MonoIPA',
                 Hand:'Extended',Laiu:'Extended',Compact:'Extended'};
  for(const [name,ipaFace] of Object.entries(choices)){
    await page.selectOption('#font',name);
    await rendered('#view .glyph.ipa',ipaFace,1,48);
    await rendered('#baseIPA',ipaFace,15);
    await rendered('#lowerIPA',ipaFace,8);
    await rendered('#separateIPA',ipaFace,16);
    // The adjacent transcription remains ordinary readable IPA.
    for(const fonts of await platformFonts('#view .row strong',48))
      assert.ok(fonts.length && fonts.every(f=>!f.isCustomFont));
  }
  await page.evaluate(()=>{
    for(const id of ['baseIPA','lowerIPA','separateIPA'])document.getElementById(id).remove();
  });
  await page.click('[data-id="~t͡ʃ"]');
  for(const [name,ipaFace] of Object.entries(choices)){
    await page.evaluate(()=>window.drawnIPA.clear());
    await page.selectOption('#font',name);
    await rendered('#inspector .head .glyph.ipa',ipaFace,1);
    await page.waitForFunction(face=>window.drawnIPA.has('19px '+face),ipaFace);
    // The adjacent base letter follows the normal selection, even for Flow.
    await rendered('#inspector .edge[data-id="@т"] .glyph.letter',name,1);
  }
  await page.click('[data-tab=signs]');
  await page.click('[data-id="@в"]');
  await page.click('#inspector details summary');
  assert.match(await page.innerText('#inspector'),/Прежний рисунок Hand\. Из низкой петли/);
  await page.click('#lang');
  await page.click('[data-tab=map]');
  assert.match(await page.innerText('#view'),/Earlier Hand design\. A shoot rises/);
  assert.match(await page.locator('#font option[value="FlowNarrow"]').innerText(),/handwrit/i);
  await page.evaluate(()=>localStorage.setItem('laiu.font','obsolete'));
  await page.reload();
  assert.equal(await page.inputValue('#font'),'BloomNarrow');
  await page.close();
  console.log(width,'px · 6 typefaces, graph, cards, historical ligatures and IPA');
}
try{
  await checkFragments();
  for(const width of [1180,360])await checkTypefaces(width);
  const p=await browser.newPage({viewport:{width:1380,height:820}});
  p.on('pageerror',e=>errors.push(String(e)));
  const click=selector=>p.locator(selector).first().click({timeout:4000});
  const search=async term=>{
    await p.fill('#find',term);
    await p.press('#find','Enter');
  };
  await p.goto(url);
  await p.waitForSelector('#scale:not(:empty)');
  assert.equal(await p.locator('#scale').innerText(),'100%');
  // Record frame intervals separately from CPU time issuing canvas commands.
  const metrics=await p.evaluate(async()=>{
    const canvas=document.querySelector('#sky'),r=canvas.getBoundingClientRect();
    const frames=[],work=[],raf=window.requestAnimationFrame;
    window.requestAnimationFrame=fn=>raf(t=>{
      const start=performance.now();
      fn(t);
      work.push(performance.now()-start);
    });
    let last;
    for(let i=0;i<165;i++){
      const time=await new Promise(raf);
      if(i>10)frames.push(time-last);
      last=time;
      canvas.dispatchEvent(new WheelEvent('wheel',{clientX:r.width*.5+Math.cos(i/25)*70,
        clientY:r.y+r.height*.46,deltaY:i%80<40?-22:22,cancelable:true}));
    }
    window.requestAnimationFrame=raf;
    const report=a=>{
      a.sort((x,y)=>x-y);
      return {samples:a.length,median:a[Math.floor(a.length*.5)],p95:a[Math.floor(a.length*.95)],max:a.at(-1)};
    };
    return {frameMs:report(frames),callbackMs:report(work),over33ms:frames.filter(t=>t>33.34).length};
  });
  assert(metrics.callbackMs.samples>0);
  console.log(metrics);
  await p.locator('#sky').hover();
  await p.mouse.wheel(0,-510);
  await p.waitForTimeout(500);
  const pct=await p.locator('#scale').innerText();
  assert(parseInt(pct)>140);
  const before=await p.locator('#sky').screenshot();
  await p.mouse.down();await p.mouse.move(660,420);await p.mouse.up();
  await p.waitForTimeout(250);
  assert(!before.equals(await p.locator('#sky').screenshot()));
  await click('[data-tab=map]');await click('[data-tab=net]');
  assert.equal(await p.locator('#scale').innerText(),pct);
  for(const [term,id,meaning] of [
    ['trust','рэлри','доверие'],
    ['cold water','ил','нар ил — холодная вода'],
    ['a loved one','ир','мэли ир — дорогой сердцу человек'],
    ['маленькая спальня','ноив','ви ноив — маленькая спальня'],
    ['звездочка','арилун','Сделай паузу'],
  ]){
    await search(term);
    assert.equal(decodeURIComponent(new URL(p.url()).hash),'#'+id);
    assert((await p.locator('#inspector').innerText()).includes(meaning));
  }
  await search('moon');
  assert.equal(decodeURIComponent(new URL(p.url()).hash),'#ну');
  await click('[data-act=connect]');await search('мэли');
  await click('#lang');
  assert((await p.locator('#inspector').innerText()).includes('Meaning'));
  await click('[data-act=short]');
  await click('[data-act=depth0]');await click('[data-act=layers]');await click('[data-act=meaning]');
  assert((await p.locator('#toolbar').innerText()).includes('Layers · 3'));
  await click('[data-act=layers]');await click('#layers input[value="image"]');await click('[data-act=layers]');
  assert((await p.locator('#toolbar').innerText()).includes('Layers · 2'));
  await click('[data-act=depth2]');await click('[data-act=risk]');
  await click('[data-act=split]');await p.selectOption('#whole','ила');await click('#lang');
  assert.equal(decodeURIComponent(new URL(p.url()).hash),'#ила');
  await click('[data-act=split]');await click('[data-act=depth0]');
  for(const font of ['Laiu','Compact','Hand'])await p.selectOption('#font',font);
  for(const tab of ['signs','senses','names','dictionary','net'])await click('[data-tab='+tab+']');
  const phone=await browser.newPage({viewport:{width:393,height:815},hasTouch:true,isMobile:true});
  phone.on('pageerror',e=>errors.push(String(e)));
  await phone.goto(url);
  await phone.waitForSelector('#scale:not(:empty)');
  const device=await phone.context().newCDPSession(phone);
  const touch=(type,xs)=>device.send('Input.dispatchTouchEvent',{type,touchPoints:xs.map((x,id)=>({x,y:310,id}))});
  await touch('touchStart',[145,235]);
  for(let i=1;i<=9;i++)await touch('touchMove',[145-i*11,235+i*11]);
  await touch('touchEnd',[]);await phone.waitForTimeout(300);
  assert(parseInt(await phone.locator('#scale').innerText())>245);
  await phone.locator('[data-act=depth0]').tap();
  await phone.waitForTimeout(520);
  assert.equal(await phone.locator('#scale').innerText(),'100%');
  assert.deepEqual(errors,[]);
}finally{await browser.close()}
