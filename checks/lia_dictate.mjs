// Evaluate the actual browser CTC decoder on the Kokoro holdout in lia_train.py.
// Audio and transcripts for this test come solely from the public course.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';

const root=resolve(process.argv[2]||'docs');
const isolated=process.argv.includes('--isolated');
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE||'playwright-core');
const browser=await chromium.launch({channel:'chrome',headless:true});
const errors=[];
const normalize=line=>line.replace(/[,.!?]/g,'').trim().replace(/\s+/gu,' ');
const heldOut=text=>createHash('sha256').update(text,'utf8').digest().readUInt32BE(0)%16===0;

// Count insertions, deletions and substitutions including spaces and vowel
// repetitions. Scoring a missing word as one edit would hide length errors.
function edits(want,got){
  const row=Array.from({length:got.length+1},(_,i)=>i);
  for(let i=1;i<=want.length;i++){
    let diagonal=row[0];
    row[0]=i;
    for(let j=1;j<=got.length;j++){
      const old=row[j];
      row[j]=Math.min(row[j-1]+1,old+1,diagonal+Number(want[i-1]!==got[j-1]));
      diagonal=old;
    }
  }
  return row[got.length];
}

try{
  const page=await browser.newPage({offline:true});
  page.on('pageerror',e=>errors.push(e.message));
  page.on('request',r=>{if(!/^(file|data):/.test(r.url()))errors.push(r.url().slice(0,120))});
  await page.addInitScript(()=>{
    // Even an accidental microphone request on page load cannot touch hardware.
    window.blockedInputs=0;
    Object.defineProperty(navigator,'mediaDevices',{value:{
      async getUserMedia(){window.blockedInputs++;throw Error('No microphone in this test')}
    }});
  });
  const entry=isolated?'Неделя.html':'Лия.html';
  await page.goto(pathToFileURL(resolve(root,entry)).href+'?lang=en',{timeout:60000});
  if(isolated){
    // For development before the HTML publisher has run. The default CI
    // path always tests the complete page with its own weights and scripts.
    const weights=JSON.parse(readFileSync(new URL('./lia_acoustic.json',import.meta.url),'utf8'));
    await page.evaluate(w=>{window.LiaAcoustic=w},weights);
    await page.addScriptTag({path:fileURLToPath(new URL('./lia_dictate.js',import.meta.url))});
  }
  const signals=await page.evaluate(()=>{
    const decode=window.LiaDictate.decode;
    const invalid=new Float32Array(4000);
    invalid[1100]=NaN;
    return {
      forms:Object.keys(window.laiuClips),
      rejected:[new Float32Array(16000),new Float32Array(50),invalid,
                new Float32Array(17*16000)].map(pcm=>decode(pcm,16000))
    };
  });
  assert.deepEqual(signals.rejected,['','','','']);
  const tests=signals.forms.filter(line=>heldOut(normalize(line)));
  assert.equal(tests.length,299);
  assert.equal(new Set(tests.map(normalize)).size,294);
  const started=Date.now();
  const transcripts=await page.evaluate(async keys=>{
    const ctx=new OfflineAudioContext(1,1,16000);
    const results=[];
    for(const key of keys){
      const bytes=Uint8Array.from(atob(window.laiuClips[key]),c=>c.charCodeAt(0));
      const clip=await ctx.decodeAudioData(bytes.buffer);
      // The decoder has access to PCM and the sample rate only.
      results.push(window.LiaDictate.decode(clip.getChannelData(0),clip.sampleRate));
    }
    return results;
  },tests);
  assert.equal(transcripts.length,tests.length);
  const counts=()=>({exact:0,clips:0,errors:0,characters:0});
  const metrics={single:counts(),phrase:counts(),long:counts()};
  for(const [i,raw] of tests.entries()){
    const want=normalize(raw), got=transcripts[i];
    assert.match(got,/^[ аэиоупбтквсмнрл]*$/u);
    const groups=[want.includes(' ')?metrics.phrase:metrics.single];
    if(want.split(' ').length>=8)groups.push(metrics.long);
    for(const g of groups){
      g.clips++;
      g.exact+=Number(want===got);
      g.errors+=edits(want,got);
      g.characters+=want.length;
    }
  }
  for(const g of Object.values(metrics))g.cer=g.errors/g.characters;
  console.log('Lia · held-out synthetic clips · long is a subset of phrases',metrics,Date.now()-started,'ms');
  assert.equal(metrics.single.clips,202);
  assert.equal(metrics.phrase.clips,97);
  assert.ok(metrics.long.clips>0);
  // Whole-sentence and per-character results are reported separately.
  // These are smoke checks against a silent or broken model, not claims
  // about live dictation quality.
  for(const g of Object.values(metrics)){
    assert.ok(g.cer<.25,'Excessive error rate on held-out course recordings');
  }
  assert.ok(metrics.single.exact>=180 && metrics.phrase.exact>=68 && metrics.long.exact>=31);
  assert.equal(await page.evaluate(()=>window.blockedInputs),0);
  assert.deepEqual(errors,[]);
}finally{await browser.close()}
