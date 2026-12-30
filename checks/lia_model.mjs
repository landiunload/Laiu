// Optional integration with a real, already installed local model. Public test data only.
import assert from 'node:assert/strict';
import {spawn} from 'node:child_process';
import {once} from 'node:events';
import {createRequire} from 'node:module';
import {createInterface} from 'node:readline';
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE||'playwright-core');
const app=spawn(process.env.PYTHON||'python',['-B','checks/lia_server.py','--no-browser','--lang','en'],
  {env:{...process.env,PYTHONUTF8:'1'},stdio:['ignore','pipe','inherit']});
let browser;
try{
  const stream=createInterface({input:app.stdout});
  const [line]=await once(stream,'line',{signal:AbortSignal.timeout(15000)});
  const url=line.match(/http:\/\/127\.0\.0\.1:\d+\/\?lang=en/)[0];
  const origin=new URL(url).origin;
  browser=await chromium.launch({channel:'chrome',headless:true});
  const page=await browser.newPage();
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(e.message));
  page.on('request',r=>{
    if(new URL(r.url()).origin!==origin && !r.url().startsWith('data:'))errors.push('unexpected origin');
    if(r.method()==='POST')requests.push(JSON.parse(r.postData()).phase);
  });
  page.on('response',async r=>{
    if(r.request().method()==='POST')console.log(r.status(),await r.json().catch(()=>null));
  });
  await page.goto(url);
  assert.deepEqual(errors,[]);
  assert.equal(requests.length,0);
  await page.click('#choose');
  await page.click('#enable');
  let accepted=0;
  const samples=[
    ['What music do you like?','a mil bimosu em?'],
    ['Why is the moon beautiful?','emri nu ri sim?'],
    ['A walk in the garden','i ki lu kua tiv.'],
    ['Talk about cats','mo mit lem vuban.'],
    ['English tea','i num nepu.'],
    ['A new season','a mil nusat em?'],
    ['Engineering','mo mit lem kupiva.'],
    ['Poetry','mo mit lem mepabu.']
  ];
  for(const [topic,input] of samples){
    await page.fill('#topic',topic);
    await page.fill('#draft',input);
    const start=Date.now();
    await page.click('#submit');
    await page.waitForFunction(()=>!document.getElementById('draft').disabled,null,{timeout:130000});
    assert.equal(await page.inputValue('#draft'),'');
    const output=page.locator('#log .soft').last();
    const generated=(await output.innerText()).includes('Model reply');
    console.log(input,generated?'generated':'practice',await output.locator('.form').innerText(),
      await output.locator('.translation').textContent(),Date.now()-start,'ms');
    assert.equal(await output.locator('.listenNow').isEnabled(),true);
    const line=await output.locator('.form').innerText();
    if(input==='a mil nusat em?')assert.match(line,/^i mil nusat\./);
    if(input==='a mil bimosu em?')assert.match(line,/^i mil bimosu\./);
    if(input==='i num nepu.')assert.doesNotMatch(line,/a num nepu em\?/);
    if(input==='i ki lu kua tiv.')assert.doesNotMatch(line,/a ki kua tiv em\?/);
    assert.doesNotMatch(line,/(?:^|\. )i (pi|bi) .+\./);
    if(generated)accepted++;
  }
  console.log('Grammar-accepted model replies',accepted,'of',samples.length,'· semantic quality needs separate review');
  assert.deepEqual(requests,samples.map(()=> 'frames'));
  assert.ok(accepted>=Math.ceil(samples.length*.75));
  assert.deepEqual(errors,[]);
}finally{
  await browser?.close();
  app.kill('SIGINT');
}
