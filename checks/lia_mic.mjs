// Play synthetic PCM into MediaRecorder. Never request the user's microphone.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root=resolve(process.argv[2]||'docs');
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];
try{
  const page=await browser.newPage({offline:true,viewport:{width:320,height:780}});
  page.setDefaultTimeout(10000);
  page.on('pageerror',err=>errors.push(err.message));
  page.on('request',r=>{if(!/^(file|data):/.test(r.url()))errors.push(r.url().slice(0,120))});
  await page.addInitScript(()=>{
    // Replace the entire device interface. No permission grants or call to
    // the browser's getUserMedia implementation, including in failure tests.
    const input=window.input={requests:0,tracks:[],submitted:[],stops:0,word:'мали'};
    Object.defineProperty(navigator,'mediaDevices',{value:{
      async getUserMedia(){
        input.requests++;
        if(input.word==='denied')throw new DOMException('Denied','NotAllowedError');
        const context=input.context??=new AudioContext();
        await context.resume();
        const dest=context.createMediaStreamDestination();
        const source=context.createBufferSource();
        if(input.word==='silence'||input.word==='pending'){
          source.buffer=context.createBuffer(1,context.sampleRate,context.sampleRate);
        }else{
          source.buffer=await context.decodeAudioData(
            Uint8Array.from(atob(laiuClips[input.word]),c=>c.charCodeAt(0)).buffer);
        }
        source.connect(dest);
        source.start(context.currentTime+.12);
        input.tracks.push(...dest.stream.getTracks());
        if(input.word==='pending')await new Promise(r=>{input.deliver=r});
        return dest.stream;
      }
    }});
  });
  await page.goto(pathToFileURL(resolve(root,'Неделя.html')).href+'?lang=ru');
  await page.addScriptTag({path:resolve(root,'Атлас/data.js')});
  await page.addScriptTag({path:fileURLToPath(new URL('./lia_coach.js',import.meta.url))});
  await page.addScriptTag({path:fileURLToPath(new URL('./lia_mic.js',import.meta.url))});
  await page.evaluate(()=>{
    const area=document.createElement('main');
    document.body.replaceChildren(area);
    window.attach=(en=false,rough=false)=>{
      window.mic?.destroy();
      window.mic=window.LiaMic.mount(area,{en,rough,form:en?window.laiuRoman:String,
        stop(){input.stops++},insert(text){input.submitted.push(text)}});
    };
    attach();
  });
  const button=text=>page.getByRole('button',{name:text,exact:true});
  const fit=async()=>{
    const spill=await page.evaluate(()=>Array.from(document.querySelectorAll('main *'))
      .filter(el=>el.getBoundingClientRect().right>innerWidth+1)
      .map(el=>[el.tagName,el.className,el.getBoundingClientRect().right]));
    assert.deepEqual(spill,[]);
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1));
  };
  const tracks=()=>page.evaluate(()=>input.tracks.filter(t=>t.readyState!=='ended').length);
  await fit();
  await button('Подготовить поиск по звуку').click();
  await button('Говорить').waitFor({timeout:60000});
  assert.equal(await page.evaluate(()=>input.requests),0);

  const report=await page.evaluate(async()=>{
    const index=await LiaMic.prepare();
    const decode=async text=>(await new OfflineAudioContext(1,1,16000).decodeAudioData(
      Uint8Array.from(atob(laiuClips[text]),c=>c.charCodeAt(0)).buffer)).getChannelData(0);
    const single=await decode('мали'), tea=await decode('нэпу');
    const two=new Float32Array(single.length+tea.length+8000);
    two.set(single);two.set(tea,single.length+8000);
    const long=new Float32Array(16*16000);
    long.set(single);
    const blocked=await decode('виспу');
    const taboo=(groups)=>groups.flat().some(w=>LAIU.words[w].register || LAIU.words[w].group==='Обсценная лексика' || LAIU.words[w].theme==='Обсценная лексика');
    // Known time scaling also shifts the pitch. Add a low-level tone and
    // reduce the gain. This measures robustness to processing, not people.
    const test=['мали','а','и','ки','ии','мон','савак','вумипо','пувир','тумлу','нуу','нэлопо',
      'эмлу','павивэ','пулипу','випику','тумлэ','бэмусу','пэмом','тэ','ми','мэу','роки','нэпу',
      'муром','нупуну','бумпа','вапсо','паксэ'];
    const speed=[];
    const words=await Promise.all(test.map(decode));
    for(const ratio of [.88,1.14]){
      let first=0,top=0;
      for(const [i,src] of words.entries()){
        const out=new Float32Array(Math.floor(src.length/ratio));
        for(let k=0;k<out.length;k++)
          out[k]=src[Math.floor(k*ratio)]*.7+.002*Math.sin(2*Math.PI*320*k/16000);
        const suggestions=LiaMic.lookup(out,index,true)[0]??[];
        if(suggestions[0]===test[i])first++;
        if(suggestions.includes(test[i]))top++;
      }
      speed.push({ratio,first,top,count:test.length});
    }
    // Held-out final words in actual sentences. The index contains only
    // isolated words. Use the same fixed lead correction for every cut.
    const sentences=['ви вумипо.', 'ви вэви.', 'ви пува.', 'и мэу.', 'ин тив.', 'мон сула.',
      'мон сули', 'мэлуми вумипо.', 'нар ил.', 'нэм эм?', 'павивэ пулипу.', 'тив сулила.',
      'а пи ас и эм?', 'и пи а.', 'и нум нэпу.', 'и ми помэр.', 'эмлу а роки лу?', 'и ки куа тив.',
      'и би муром.', 'и ми мэлут.', 'и ки лу куа супо.', 'эмас а пи?', 'эмас а ми?', 'эмас а нум?',
      'и пи ло биван ин там.', 'а ми ил эм?'];
    let first=0,top=0;
    for(const line of sentences){
      const word=line.replace(/[?.]$/,'').split(' ').at(-1);
      const src=await decode(line), isolated=await decode(word);
      const sample=src.slice(src.length-isolated.length+1200);
      const suggestions=LiaMic.lookup(sample,index)[0]??[];
      if(suggestions[0]===word)first++;
      if(suggestions.includes(word))top++;
    }
    return {
      total:index.words.size, speed, sentences:{first,top,count:sentences.length},
      silence:LiaMic.lookup(new Float32Array(48000),index), oversized:LiaMic.lookup(long,index),
      separated:LiaMic.lookup(two,index).map(a=>a[0]),
      taboo:[taboo(LiaMic.lookup(blocked,index)),LiaMic.lookup(blocked,index,true)[0][0]]
    };
  });
  console.log('Acoustic lookup · synthetic only',report);
  assert.equal(report.total,2168);
  assert.deepEqual(report.silence,[]);
  assert.deepEqual(report.oversized,[]);
  assert.deepEqual(report.separated,['мали','нэпу']);
  assert.deepEqual(report.taboo,[false,'виспу']);
  for(const s of report.speed)assert.ok(s.first>=21 && s.top>=26 && s.count===29);
  assert.ok(report.sentences.first>=10 && report.sentences.top>=16 && report.sentences.count===26);

  async function record(word,en=false){
    await page.evaluate(w=>{input.word=w},word);
    await button(en?'Speak':'Говорить').click();
    const done=button(en?'Finish':'Готово');
    await done.waitFor();
    assert.equal(await tracks(),1);
    // Wait for this generated clip to reach the live synthetic audio track.
    await page.waitForTimeout(1250);
    await done.click();
    await button(en?'Speak':'Говорить').waitFor();
    assert.equal(await tracks(),0);
  }
  await record('мали');
  await fit();
  const select=page.locator('main select');
  await select.selectOption('мали');
  assert.deepEqual(await page.evaluate(()=>input.submitted),[]);
  await button('Добавить в черновик').click();
  assert.deepEqual(await page.evaluate(()=>input.submitted),['мали']);
  await record('silence');
  assert.equal(await select.count(),0);
  assert.match(await page.innerText('main'),/Не слышу/);
  await page.evaluate(()=>{input.word='denied'});
  await button('Говорить').click();
  await page.getByText('Нет доступа',{exact:false}).waitFor();
  await page.evaluate(()=>{
    window.LiaDictate={decode(samples,rate){
      if(!(samples instanceof Float32Array)||rate!==16000)throw Error('Bad PCM');
      return 'и ки';
    }};
    attach(true);
  });
  await record('ки',true);
  assert.doesNotMatch(await page.innerText('main'),/[а-яё]/i);
  assert.deepEqual(await page.evaluate(()=>input.submitted),['мали']);
  await button('Insert phrase').click();
  assert.deepEqual(await page.evaluate(()=>input.submitted),['мали','и ки']);
  await button('Speak').click();
  await button('Finish').waitFor();
  await page.keyboard.press('Escape');
  assert.equal(await tracks(),0);
  await page.evaluate(()=>{input.word='pending'});
  await button('Speak').click();
  await page.waitForFunction(()=>!!input.deliver);
  await page.evaluate(()=>{mic.destroy();input.deliver()});
  await page.waitForFunction(()=>input.tracks.every(t=>t.readyState==='ended'));
  assert.equal(await page.innerText('main'),'');
  await page.evaluate(async()=>{await input.context.close()});
  assert.deepEqual(errors,[]);
  console.log('Lia · local microphone · no automatic send, no network, cancellation, late permission, RU/EN · OK');
}finally{await browser.close()}
