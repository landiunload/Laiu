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
try{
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
