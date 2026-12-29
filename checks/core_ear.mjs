// Pass either the published directory or its listening page. Run Chrome offline.
import assert from 'node:assert/strict';
import {statSync} from 'node:fs';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (!process.argv[2]) throw Error('Укажите Слух.html или папку комплекта');
const file=resolve(process.argv[2]);
const url=pathToFileURL(statSync(file).isDirectory()?resolve(file,'Слух.html'):file).href;
const browser=await chromium.launch({channel:'chrome',headless:true});
try {
  const page=await browser.newPage({offline:true,viewport:{width:320,height:710}});
  const failures=[];
  page.setDefaultTimeout(12000);
  page.on('request',req=>{
    if (!/^(file|blob|data):/.test(req.url())) failures.push(req.url());
  });
  page.on('pageerror',err=>failures.push(err.message));
  page.on('console',msg=>{ if (msg.type()==='error') failures.push(msg.text().slice(0,200)); });
  // Keep the real decoder and media events. Record which clip actually started.
  await page.addInitScript(()=>{
    window.heard=[];
    // Inferring a key from MP3 bytes loses punctuation when both forms
    // have identical pronunciation. Capture the requested key as well.
    let lastKey;
    window.laiuClips=new Proxy({},{
      get(bank,key){ lastKey=key; return bank[key]; }
    });
    window.Audio=class extends window.Audio {
      set src(value){ this.clipKey=lastKey; super.src=value; }
      get src(){ return super.src; }
      constructor(...args) {
        super(...args);
        this.addEventListener('playing',()=>{
          const key=this.clipKey;
          if (!Object.hasOwn(window.laiuClips,key) ||
              this.currentSrc!=='data:audio/mpeg;base64,'+window.laiuClips[key])
            throw Error('Wrong recording for '+key);
          window.heard.push({key,duration:this.duration});
        },{once:true});
      }
    };
  });
  await page.goto(url+'?lang=en');
  const fit=async()=>{
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'horizontal scroll');
    if (await page.getAttribute('html','lang')==='en') {
      assert.doesNotMatch(await page.title(),/[а-яё]/i);
      assert.doesNotMatch(await page.locator('body').ariaSnapshot(),/[а-яё]/i);
    }
  };
  const blind=async()=>{
    assert.equal(await page.locator('code,[data-utterance],button.listen').count(),0);
    assert.equal(await page.locator('#download').isVisible(),false);
    assert.equal(await page.locator('#play').getAttribute('title'),null);
    assert.equal(await page.locator('#play').getAttribute('aria-label'),null);
    assert.equal(await page.locator('#feedback').textContent(),'');
    await fit();
  };
  const start=async(group,mode='practice',forced='')=>{
    await page.selectOption('#group',group);
    await page.check('[name=mode][value='+mode+']');
    if (!forced) await page.click('#start');
    else {
      // Choose a fixed case using Fisher-Yates choices, without a test mode
      // or a way of seeing the question in the released interface.
      await page.evaluate(({group,forced})=>{
        const deck=JSON.parse(document.getElementById('tasks').textContent)[group];
        const at=deck.findIndex(row=>row.id===forced || row.lines[0][0]===forced);
        if (at<0) throw Error(forced);
        let i=deck.length-1;
        const random=Math.random;
        Math.random=()=>i--===at?0:.999999;
        try { document.getElementById('start').click(); } finally { Math.random=random; }
      },{group,forced});
    }
    await page.waitForSelector('#play');
    assert.equal(await page.isVisible('#first'),false);
    await blind();
  };
  const listen=async count=>{
    const before=await page.evaluate(()=>heard.length);
    await page.click('#play');
    await page.waitForFunction(()=>document.getElementById('play').getAttribute('aria-pressed')==='false');
    await page.waitForSelector('#first');
    const clips=await page.evaluate(from=>heard.slice(from),before);
    assert.equal(clips.length,count);
    assert.ok(clips.every(c=>c.key && c.duration>0));
    await blind();
    return clips.map(c=>c.key);
  };
  const download=async()=>{
    const [download]=await Promise.all([page.waitForEvent('download'),page.click('#download')]);
    assert.equal(download.suggestedFilename(),'laiu-listening.json');
    const parts=[];
    for await (const bytes of await download.createReadStream()) parts.push(bytes);
    return JSON.parse(Buffer.concat(parts).toString('utf8'));
  };
  await fit();
  assert.equal(await page.title(),'Listening · Laiu');
  assert.deepEqual(await page.evaluate(()=>heard),[]);
  // Decode every distinct recording without opening a microphone or playing
  // the full corpus aloud. Real HTMLMediaElement playback is tested below.
  const [recordings,shortest,longest]=await page.evaluate(async()=>{
    const keys=[...new Set(Object.values(JSON.parse(document.getElementById('tasks').textContent))
      .flatMap(deck=>deck.flatMap(row=>row.lines.map(([form])=>form))))];
    for (const key of Object.keys(laiuClips)) if (!keys.includes(key)) keys.push(key);
    const ctx=new OfflineAudioContext(1,1,22050);
    const durations=[];
    let next=0;
    async function decode(){
      while(next<keys.length){
        const form=keys[next++];
        const bytes=Uint8Array.from(atob(laiuClips[form]),x=>x.charCodeAt(0));
        const signal=await ctx.decodeAudioData(bytes.buffer);
        if(!signal.getChannelData(0).some(sample=>Math.abs(sample)>.005)) throw Error('Silent audio · '+form);
        durations.push(signal.duration);
      }
    }
    await Promise.all([decode(),decode(),decode(),decode()]);
    return [keys.length, Math.min(...durations), Math.max(...durations)];
  });
  assert.equal(recordings,3756);
  assert.ok(shortest>0 && longest<30);
  // Measure the first voiced segment independently of the trailing MP3 padding.
  const firstVowels = await page.evaluate(async () => {
    const ctx = new OfflineAudioContext(1,1,22050);
    const ms = [];
    for (const key of ['и ки.', 'ии ки.']) {
      const bytes=Uint8Array.from(atob(laiuClips[key]), x=>x.charCodeAt(0));
      const data=(await ctx.decodeAudioData(bytes.buffer)).getChannelData(0);
      const onset=data.findIndex(x=>Math.abs(x)>.06);
      let end=onset;
      while(end<data.length && data.subarray(end,end+330).some(x=>Math.abs(x)>.06)) end+=110;
      ms.push(1000*(end-onset)/ctx.sampleRate);
    }
    return ms;
  });
  assert.ok(firstVowels[0]>80 && firstVowels[1]-firstVowels[0]>95 &&
            firstVowels[1]-firstVowels[0]<155,firstVowels.join(' / '));
  await page.click('#lang');
  assert.equal(await page.title(),'Слух · Laiu');
  await page.click('#lang');
  await start('words','practice','ии');
  await page.evaluate(()=>{
    const play=document.getElementById('play');
    play.click();
    play.click();
  });
  assert.equal(await page.isVisible('#first'),false);
  await page.evaluate(()=>{window.original=laiuClips['ии']; laiuClips['ии']='YWJj';});
  await page.click('#play');
  await page.waitForSelector('#status[data-error=true]');
  assert.equal(await page.isVisible('#first'),false);
  await blind();
  await page.evaluate(()=>{laiuClips['ии']=window.original;});
  assert.deepEqual(await listen(1),['ии']);
  assert.deepEqual(await listen(1),['ии']);
  await page.fill('#first','   .  ');
  assert.ok(await page.isDisabled('#send'));
  await page.fill('#first','i');
  await page.fill('#meaning','<b>one person</b>');
  await page.click('#send');
  assert.equal(await page.textContent('#feedback code'),'ii');
  assert.equal(await page.locator('#feedback b').count(),0);
  await fit();
  await page.click('#lang');
  assert.equal(await page.textContent('#feedback code'),'ии');
  await page.check('#script');
  await page.selectOption('#scriptFace','FlowNarrow');
  assert.ok(await page.locator('.glyph').evaluate(async el=>{
    await document.fonts.ready;
    return getComputedStyle(el).fontFamily.includes('FlowNarrow');
  }));
  await page.uncheck('#script');
  await page.click('#lang');
  await page.click('#next');
  await blind();
  await page.click('#end');
  assert.equal(await page.textContent('#exact'),'0 / 1');
  assert.equal(await page.textContent('#stream'),'0 / 1');
  assert.equal(await page.textContent('#plays'),'2');
  await page.click('summary');
  await fit();
  await page.click('#again');

  await start('course','test','и ки.');
  assert.deepEqual(await listen(1),['и ки.']);
  await page.fill('#first','IKI.');
  await page.click('#send');
  await blind();
  assert.equal(await page.textContent('#step'),'2 / 5');
  await listen(1);
  await page.click('#skip');
  await blind();
  await page.click('#end');
  assert.equal(await page.textContent('#exact'),'0 / 2');
  assert.equal(await page.textContent('#stream'),'1 / 2');
  assert.equal(await page.textContent('#skips'),'1');
  await page.click('#again');

  await start('transfer','practice','T068');
  // Completing only speaker A must not unlock an answer or count as a play.
  await page.evaluate(()=>{
    window.backup=laiuClips['ли. нуу и роки лу.'];
    laiuClips['ли. нуу и роки лу.']='YWJj';
  });
  await page.click('#play');
  await page.waitForSelector('#status[data-error=true]');
  assert.equal(await page.isVisible('#first'),false);
  assert.equal(await page.evaluate(()=>heard.at(-1).key),'аруу а роки лу эм?');
  await blind();
  await page.evaluate(()=>{laiuClips['ли. нуу и роки лу.']=window.backup;});
  assert.deepEqual(await listen(2),['аруу а роки лу эм?','ли. нуу и роки лу.']);
  await page.fill('#first','aruu a roki lu em');
  assert.ok(await page.isDisabled('#send'));
  await page.fill('#second','Li, nuu i roki lu!');
  await page.click('#send');
  assert.match(await page.textContent('#feedback'),/come back at night/);
  await fit();
  await page.click('#end');
  assert.equal(await page.textContent('#exact'),'1 / 1');
  await page.click('#again');

  await page.setViewportSize({width:1100,height:840});
  await start('dialogues');
  const lines=await listen(2);
  await page.fill('#first',lines[0]);
  await page.fill('#second',lines[1]);
  await page.click('#send');
  await fit();
  await page.click('#end');
  assert.equal(await page.textContent('#exact'),'1 / 1');
  const report=await download();
  assert.equal(report.format,'laiu-listening-1');
  const [word,course,transfer,dialogue]=report.rounds;
  assert.equal(report.rounds.length,4);
  assert.equal(word.answers[0].attempts,4);
  assert.equal(word.answers[0].stops,1);
  assert.equal(word.answers[0].failures,1);
  assert.equal(word.answers[0].plays,2);
  assert.equal(word.answers[0].paraphrase,'<b>one person</b>');
  assert.ok(course.answers[1].skipped);
  assert.equal(transfer.answers[0].id,'T068');
  assert.equal(transfer.answers[0].plays,1);
  assert.equal(transfer.answers[0].failures,1);
  assert.deepEqual(dialogue.answers[0].typed,lines);
  for (const a of report.rounds.flatMap(r=>r.answers)) {
    assert.ok(a.elapsedMs>=a.afterFirstPlayMs && a.afterFirstPlayMs>=0 && a.plays>0);
  }
  await page.click('#again');
  // A full test must end automatically, with no disclosures between items.
  await start('words','test');
  for (let i=0;i<5;i++) {
    const [key]=await listen(1);
    await page.fill('#first',key);
    await page.click('#send');
    if (i<4) await blind();
  }
  assert.equal(await page.textContent('#exact'),'5 / 5');
  await page.click('summary');
  const spoken=await page.locator('#results code').allTextContents();
  assert.equal(new Set(spoken).size,5);
  await fit();
  await page.click('#again');
  await page.evaluate(()=>{ for (const key of Object.keys(laiuClips)) delete laiuClips[key]; });
  await page.selectOption('#group','transfer');
  assert.ok(await page.isDisabled('#start'));
  assert.ok(await page.isVisible('#warning'));
  await fit();
  assert.deepEqual(failures,[]);
  console.log('Listening ·',recordings,'MP3 · blind playback, recovery, local export, RU/EN · OK');
} finally {
  await browser.close();
}
