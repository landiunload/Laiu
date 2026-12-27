// Check the published sheet offline. No answers, originals or recordings are fetched.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root=resolve(process.argv[2]||'docs');
const url=pathToFileURL(resolve(root,'Пересказ.html')).href;
const browser=await chromium.launch({channel:'chrome',headless:true});
try {
  const page=await browser.newPage({offline:true,viewport:{width:320,height:710}});
  const failures=[];
  page.setDefaultTimeout(7500);
  page.on('pageerror',err=>failures.push(err.message));
  page.on('console',msg=>{ if(msg.type()==='error') failures.push(msg.text().slice(0,200)); });
  page.on('request',req=>{ if(!req.url().startsWith(url) && !req.url().startsWith('data:')) failures.push(req.url()); });
  const fit=async()=>{
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'horizontal scroll');
    if (await page.getAttribute('html','lang')==='en') {
      assert.doesNotMatch(await page.title(),/[а-яё]/i);
      assert.doesNotMatch(await page.locator('body').ariaSnapshot(),/[а-яё]/i);
    }
  };
  const blind=async()=>{
    assert.equal(await page.locator('audio,video,.listen,a[href^="http"],[data-utterance]').count(),0);
    assert.ok(!await page.isVisible('#credit'));
    assert.doesNotMatch(await page.innerText('body'),/Google|PUD|CC BY-SA|[nw]\d{8}/);
  };
  async function save(id,count) {
    const [download]=await Promise.all([page.waitForEvent('download'),page.click(id)]);
    assert.equal(download.suggestedFilename(),'Laiu-answers-EN-'+count+'.tsv');
    const buffer=readFileSync(await download.path());
    const rows=buffer.toString('utf8').trim().split('\n');
    assert.equal(rows.shift(),'code\tform\treading');
    assert.equal(rows.length,count);
    return {rows,buffer};
  }
  async function load(buffer,pattern) {
    await page.evaluate(()=>document.getElementById('notice').textContent='');
    await page.setInputFiles('#file',{name:'data.tsv',mimeType:'text/tab-separated-values',buffer});
    await page.waitForFunction(()=>document.getElementById('notice').textContent.length>0);
    assert.match(await page.textContent('#notice'),pattern);
  }
  const packet=(...rows)=>Buffer.from(['code\tform\treading',...rows].join('\r\n'));
  await page.goto(url+'?lang=en');
  const deck=await page.evaluate(()=>JSON.parse(document.getElementById('data').textContent));
  const digest=rows=>createHash('sha256').update(rows.map(row=>row.join('\t')).join('\n')).digest('hex');
  assert.equal(deck.items.length,1000);
  assert.equal(deck.pilot,20);
  assert.equal(Object.keys(deck.hints).length,413);
  const legacy=await page.evaluate(()=>[...earlier].map(([code,{form,current}])=>({
    code,form,current,old:[code,form,'Previous answer.'].join('\t'),
    changed:[...items[index.get(current)],'New answer.'].join('\t'),n:index.get(current)+1
  })));
  assert.equal(legacy.length,415);
  const updates=legacy.slice(0,413), older=legacy.slice(413);
  const previous=new Map(updates.map(({current,code,form})=>[current,[code,form]]));
  assert.deepEqual([...previous.keys()].sort(),Object.keys(deck.hints).sort());
  const restore=rows=>rows.map(row=>previous.get(row[0])??row).sort();
  const oldPilot=restore(deck.items.slice(0,20));
  const oldDeck=oldPilot.concat(restore(deck.items.slice(20)));
  assert.equal(digest(oldPilot),'c7d5b76e7921feba5534f4fb8fa208458d489cd5e55ec59b8130f643cfe92568');
  assert.equal(digest(oldDeck),'8b0651d2b41e380c43e693badd95b9c30f0e30d8cf5e591900ff4ac4aa5eb57c');
  assert.equal(await page.locator('#group option').count(),4);
  assert.match(await page.innerText('header'),/retell it in English/);
  assert.equal(await page.title(),'In your own words · Laiu');
  assert.ok(await page.locator('#compareNumbers').isHidden());
  assert.ok(await page.isDisabled('#prev'));
  assert.ok(await page.isDisabled('#savePilot'));
  await page.click('article summary');
  await fit();
  await blind();
  await page.click('article summary');
  await page.click('#sample button');
  const hint=await page.innerText('#gloss');
  await page.fill('#answer','My own\nwords.');
  await page.click('#lang');
  assert.equal(await page.title(),'Своими словами · Laiu');
  assert.match(await page.innerText('header'),/перескажи его по-русски/);
  assert.equal(await page.textContent('#sample'),deck.items[0][1]);
  assert.match(await page.innerText('#scopeHint'),/Слово этого текста/);
  assert.equal(await page.inputValue('#answer'),'My own\nwords.');
  await fit();
  await page.selectOption('#scriptFace','FlowNarrow');
  assert.ok(await page.locator('#sample button').first().evaluate(async el=>{
    await document.fonts.ready;
    return getComputedStyle(el).fontFamily.includes('FlowNarrow');
  }));
  await page.uncheck('#native');
  await page.click('#lang');
  assert.equal(await page.innerText('#gloss'),hint);
  await fit();
  await page.click('#next');
  assert.ok(await page.locator('#step').evaluate(el=>el.getBoundingClientRect().top>=-1));
  await page.click('#next');
  await page.fill('#answer','Later answer.');
  await page.selectOption('#group','3');
  await page.click('#gap');
  assert.equal(await page.textContent('#step'),'Message 17');
  await page.selectOption('#group','0');
  await page.click('#gap');
  assert.equal(await page.textContent('#step'),'Message 2');
  await page.fill('#answer','=2');
  await page.click('#save');
  assert.match(await page.textContent('#notice'),/formula/);
  await blind();
  await page.evaluate(()=>{
    const $=id=>document.getElementById(id);
    for(let i=1;i<20;i++) {
      if (!$('answer').value || i===1) {
        $('answer').value='Reading '+(i+1);
        $('answer').dispatchEvent(new Event('input'));
      }
      if(i<19) $('next').click();
    }
  });
  assert.match(await page.innerText('#next'),/980/);
  await page.click('#credit summary');
  await page.waitForSelector('#credit a');
  assert.equal(await page.locator('#credit a').count(),2);
  assert.match(await page.innerText('#credit'),/Google .* UD English PUD r2.19/);
  await fit();
  const first=await save('#savePilot',20);
  assert.deepEqual(first.rows.map(row=>row.split('\t').slice(0,2)),deck.items.slice(0,20));
  assert.equal(first.rows[0].split('\t')[2],'My own words.');
  assert.equal(first.rows[2].split('\t')[2],'Later answer.');
  await page.click('#next');
  assert.equal(await page.textContent('#step'),'Message 21');
  assert.equal(await page.locator('#group option').count(),200);
  await blind();
  await page.fill('#answer','Additional response.');
  await page.click('#prev');
  assert.equal(await page.inputValue('#answer'),'Reading 20');
  await page.selectOption('#rangeSelect','pilot');
  assert.equal(await page.locator('#group option').count(),4);
  assert.deepEqual((await save('#savePilot',20)).rows,first.rows);
  const extended=await save('#save',21);
  assert.equal(extended.rows.at(-1),[...deck.items[20],'Additional response.'].join('\t'));
  await page.reload();
  await load(first.buffer,/Answers read from file .*20/);
  assert.equal(await page.textContent('#step'),'Message 21');
  await load(extended.buffer,/Answers read from file .*21/);
  assert.equal(await page.textContent('#step'),'Message 22');
  await page.click('#prev');
  await page.fill('#answer','I prefer this wording.');
  await load(extended.buffer,/Answer 21 differs/);
  assert.equal(await page.inputValue('#answer'),'I prefer this wording.');
  await page.reload();
  const [a,b]=first.rows;
  const stale=updates.find(row=>row.form===deck.items[row.n-1][1]);
  assert.ok(stale,'a gloss-only edit still requires a new answer');
  for (const bad of [packet(a,a),packet(a,b.replace(deck.items[1][1],'и ки.')),packet(a,legacy[0].old),
                     packet(stale.old),packet(older[0].old),
                     packet(a,b.replace('Reading 2','🌿'.repeat(2049))),Buffer.from([255,254]),
                     ...['+','-','=','@'].map(s=>packet(a,b.replace('Reading 2',s+'no')))]) {
    await load(bad,/File not applied/);
    assert.ok(await page.isDisabled('#save'));
    await fit();
  }
  await page.check('#allowOld');
  await load(packet(a,legacy[0].old,legacy[0].changed),/File not applied/);
  assert.ok(await page.isDisabled('#save'));
  await load(packet(a,...older.map(x=>x.old)),/Changed tasks/);
  assert.equal(await page.textContent('#step'),'Message '+older[0].n);
  assert.equal(await page.inputValue('#answer'),'');
  assert.deepEqual((await save('#save',1)).rows,[a]);
  await page.reload();
  // Replay actual previous editions. Matching text alone does not authorise a transfer.
  const asAnswer=row=>[...row,'Previous answer.'].join('\t');
  for (const [source,kept] of [[oldPilot,17],[oldDeck,587]]) {
    const file=packet(...source.map(asAnswer));
    await page.uncheck('#allowOld');
    await load(file,/File not applied/);
    assert.ok(await page.isDisabled('#save'));
    await page.check('#allowOld');
    await load(file,new RegExp('Answers read from file .*'+kept+'\\.'));
    if (source===oldDeck) assert.match(await page.textContent('#notice'),/Changed tasks — 413\./);
    assert.equal(await page.inputValue('#answer'),'');
    assert.ok(await page.isDisabled('#savePilot'));
    assert.deepEqual((await save('#save',kept)).rows,
      deck.items.slice(0,source.length).filter(([id])=>!deck.hints[id]).map(asAnswer));
    await fit();
    await page.reload();
  }
  const pos=deck.items.findIndex(([code])=>deck.hints[code]);
  assert.ok(pos>=0 && pos<20);
  const sample=deck.hints[deck.items[pos][0]];
  await page.evaluate(i=>display(i),pos);
  assert.ok(!await page.isVisible('#reading'));
  await page.click('#reveal');
  assert.equal(await page.textContent('#meaning'),' — '+sample.en);
  assert.ok(await page.locator('#compareNumbers').isHidden());
  await page.selectOption('#scriptFace','FlowNarrow');
  assert.equal(await page.textContent('#anchor'),sample.anchor);
  assert.ok(await page.locator('#anchor').evaluate(el=>getComputedStyle(el).fontFamily.includes('FlowNarrow')));
  await fit();
  await page.click('#lang');
  assert.equal(await page.textContent('#meaning'),' — '+sample.ru);
  await page.click('#reveal');
  assert.equal(await page.textContent('#reading'),'');
  await page.click('#lang');
  await page.reload();
  // Exercise both languages for every item and every distinct glossary entry.
  const seen=await page.evaluate(async()=>{
    const $=id=>document.getElementById(id);
    const visited=new Set();
    const labels={local:['Слово этого текста','Word used only for this reading'],
      standard:['Слово из Атласа','Word from the Atlas'],context:['Значение в этом тексте','Meaning in this text']};
    const check=(ok,where)=>{ if(!ok) throw Error(where); };
    check(!$('native').checked,'Latin by default');
    for (const [i,[key,form]] of items.entries()) {
      if(i) $('next').click();
      await Promise.resolve();
      check($('sample').textContent===laiuRoman(form),key+' Latin');
      check($('step').textContent==='Message '+(i+1),key+' number');
      const buttons=[...$('sample').querySelectorAll('button')];
      const fresh=buttons.filter(b=>!visited.has(b.dataset.form));
      const local=hints[key];
      check($('fragment').hidden===!local && $('reading').hidden && !$('reading').textContent,key+' hidden');
      check($('reveal').getAttribute('aria-expanded')==='false',key+' reset');
      if(local) {
        check(form.includes(local.anchor) && $('reveal').textContent==='Phrase meaning',key+' fragment');
        $('reveal').click();
        await Promise.resolve();
        check(!$('reading').hidden && $('reveal').textContent==='Hide hint',key+' opened');
        check($('anchor').textContent===laiuRoman(local.anchor) && $('meaning').textContent===' — '+local.en,key+' EN meaning');
        check($('anchor').getAttribute('aria-label')===laiuRoman(local.anchor),key+' label');
      }
      for(const b of fresh) {
        const word=b.dataset.form;
        if(visited.has(word)) continue;
        b.click();
        await Promise.resolve();
        const expected=laiuRoman(word)+' — '+laiuTranslate(words[word]);
        check($('gloss').textContent===expected && !/[а-яё]/i.test(expected),key+' EN '+word);
        check($('scopeHint').textContent===labels[scope[word]][1],key+' EN label '+word);
        visited.add(word);
      }
      $('lang').click();
      check($('sample').textContent===form,key+' RU');
      if (local) check($('reading').textContent===local.anchor+' — '+local.ru,key+' RU meaning');
      for(const b of fresh) {
        b.click();
        const word=b.dataset.form;
        check($('gloss').textContent===word+' — '+words[word],key+' RU '+word);
        check($('scopeHint').textContent===labels[scope[word]][0],key+' RU label '+word);
      }
      $('lang').click();
      check($('sample').textContent===laiuRoman(form),key+' EN');
      if (local) check($('meaning').textContent===' — '+local.en,key+' EN restored');
      $('answer').value='Reading '+(i+1);
      $('answer').dispatchEvent(new Event('input'));
      if (i%50===0) await new Promise(resolve=>setTimeout(resolve,0));
    }
    return visited.size;
  });
  assert.equal(seen,Object.keys(deck.words).length);
  assert.ok(await page.isDisabled('#next'));
  assert.ok(await page.isDisabled('#gap'));
  await fit();
  const full=await save('#save',1000);
  assert.deepEqual(full.rows,deck.items.map((row,i)=>[...row,'Reading '+(i+1)].join('\t')));
  await page.reload();
  await load(full.buffer,/Answers read from file .*1000/);
  assert.equal(await page.locator('#group option').count(),200);
  // Only a completed set unlocks comparisons on the ordinary retelling sheet.
  const compared=await page.evaluate(()=>{
    let count=0;
    for(let i=0;i<items.length;i++){
      display(i);
      if($('digits').checked || !$('numberLine').hidden || $('numberLine').textContent)
        throw Error('Display leaked from previous card');
      if($('compareNumbers').hidden) continue;
      $('digits').click();
      const short=$('numberLine').textContent;
      if(short.length>=laiuRoman(items[i][1]).length || $('sample').textContent!==laiuRoman(items[i][1]))
        throw Error('Full form changed or no saving');
      count++;
    }
    display(0);
    return count;
  });
  assert.equal(compared,369);
  await page.check('#digits');
  assert.match(await page.textContent('#numberLine'),/\b28\b/);
  assert.deepEqual((await save('#save',1000)).rows,full.rows);
  await page.selectOption('#group','199');
  assert.equal(await page.inputValue('#answer'),'Reading 996');
  await page.fill('#answer','');
  await blind();
  await page.click('#next');
  await page.click('#gap');
  assert.equal(await page.textContent('#step'),'Message 996');
  await page.goto(url+'?lang=en&set=local#phrases');
  assert.equal(await page.inputValue('#rangeSelect'),'phrases');
  assert.equal(await page.locator('#group option').count(),83);
  const subset=deck.items.filter(([id])=>deck.hints[id]);
  // The focused phrase set allows a comparison only after the hint is open.
  await page.waitForSelector('#compareNumbers',{state:'attached'});
  assert.ok(!await page.isVisible('#compareNumbers'));
  const original=subset[0][1], short=original.replace('отом коти','53');
  assert.notEqual(short,original);
  await page.click('#reveal');
  assert.ok(!await page.isChecked('#digits'));
  await page.check('#digits');
  assert.equal(await page.textContent('#numberLine'),await page.evaluate(s=>laiuRoman(s),short));
  assert.match(await page.innerText('#compareNumbers'),/digits/);
  await fit();
  await page.click('#lang');
  assert.equal(await page.textContent('#numberLine'),short);
  assert.equal(await page.textContent('#sample'),original);
  assert.match(await page.innerText('#compareNumbers'),/цифр/);
  await page.uncheck('#digits');
  assert.equal(await page.textContent('#numberLine'),'');
  assert.equal(await page.textContent('#sample'),original);
  await page.check('#digits');
  await page.click('#reveal');
  assert.ok(!await page.isVisible('#compareNumbers'));
  assert.equal(await page.textContent('#numberLine'),'');
  await page.click('#lang');
  const shown=await page.evaluate(()=>{
    const keys=[];
    const next=document.querySelector('#next');
    for(let i=0;i<414;i++){
      if(document.getElementById('fragment').hidden || !document.getElementById('reading').hidden)
        throw Error('Missing or pre-revealed hint');
      keys.push(items[at][0]);
      if(next.disabled) break;
      next.click();
    }
    return keys;
  });
  assert.deepEqual(shown,subset.map(([id])=>id));
  assert.equal(await page.getAttribute('#progress','max'),'3');
  await page.fill('#answer','Last in the phrase set.');
  assert.equal((await save('#save',1)).rows[0],[...subset.at(-1),'Last in the phrase set.'].join('\t'));
  await page.click('#gap');
  assert.ok(await page.isDisabled('#prev'));
  await page.selectOption('#rangeSelect','all');
  await page.selectOption('#rangeSelect','phrases');
  await page.selectOption('#group','82');
  await page.click('#next');
  await page.click('#next');
  assert.equal(await page.inputValue('#answer'),'Last in the phrase set.');
  await fit();
  await blind();
  assert.deepEqual(failures,[]);
  console.log('Reader · 20 + 980 messages · 413 local hints ·',seen,'glosses · RU/EN · local TSV · OK');
} finally {
  await browser.close();
}
