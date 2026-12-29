// Exercise the shipped application with the independent Python encoder as a reference.
import {readFile} from 'node:fs/promises';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root = resolve(process.argv[2] || 'docs');
const url = pathToFileURL(resolve(root, 'Краткость.html')).href;
const fixture = execFileSync(process.env.PYTHON || 'python', ['-c', `
import json, sys
sys.path.insert(0, "checks")
from concise import CHATS
from length_comparison import compact
from precision import prepare
print(json.dumps({"pairs":[[c.form, compact(c.form)] for c in prepare()[0]], "chats":CHATS}))
`], {maxBuffer: 4 * 1024 * 1024});
const {pairs,chats} = JSON.parse(fixture);
assert.equal(pairs.length, 1000);
assert.equal(pairs.filter(([a,b]) => a !== b).length, 369);
assert.equal(chats.length, 28);

async function winterSpeech(page,lang) {
  const sums=await page.evaluate(async()=>{
    const get=id=>document.getElementById(id);
    const results=[];
    for(const prefix of ['stroll','quality','oneObject']) {
      const scene=get(prefix+'Scene'),tone=get(prefix+'Tone'),reply=get(prefix+'Reply');
      const heard=new Set(), totals=[0,0];
      for(const example of scene.options)for(const call of tone?.options || [null])
        for(const answer of reply?.options || [null]){
          scene.selectedIndex=example.index;
          if(tone)tone.selectedIndex=call.index;
          if(reply)reply.selectedIndex=answer.index;
          scene.dispatchEvent(new Event('change'));
          await Promise.resolve();
          const [full,short]=['Full','Short'].map((suffix,i)=>{
            const box=get(prefix+suffix), words=box.querySelector('.form');
            const clip=words.dataset.utterance;
            if(!clip || !Object.hasOwn(laiuClips,clip) || box.querySelectorAll('.listen').length!==1)
              throw Error('Missing audio '+prefix+suffix);
            heard.add(clip);
            totals[i]+=(clip.match(/[аиоуэ]/gu)||[]).length;
            return clip;
          });
          const text=decodeURIComponent(new URL(get(prefix+'Try').href).hash).slice(9);
          if(full!==text.replaceAll('\n',' ')) throw Error('Wrong example '+text);
          if(prefix==='stroll'){
            const q=full.split(' эм? ')[0], neg=answer.index===1;
            const first=q+' эм? '+(neg?'ли. ':'ла. ')+(call.index===1?'арун, ':'');
            const end=call.index===2?', папонун.':'.';
            const phrase=neg?'мэсо ли':'мэсо';
            if(short!==first+phrase+end || full!==first+'и '+phrase+' '+q+end)throw Error('Polarity '+short);
          } else if(prefix==='quality'){
            const [x,,a]=full.split(' '), y=full.split(' на ')[1].split(' ')[0];
            if(short!==x+' ри '+a+' эм? ла. '+x+' '+a+' '+y+' '+a+'.')throw Error('Missing quality '+short);
          } else if(short!==full.replace(' тэ ',' ').replace(' на ',' ').replace(' эт ',' ')){
            throw Error('Object lost '+short);
          }
        }
      results.push([heard.size,...totals]);
    }
    return results;
  });
  assert.deepEqual(sums,[[96,860,554],[20,215,185],[16,82,58]]);
  const parser=await page.context().browser().newPage({offline:true,viewport:page.viewportSize()});
  try {
    const display=s=>page.evaluate(t=>document.documentElement.lang==='en'?window.laiuRoman(t):t,s);
    for(const [id,index,full,short] of [
      ['stroll',1,'пи павивэ пулипу эм?\nли.\nи мэсо ли пи павивэ пулипу, папонун.',
        'пи павивэ пулипу эм?\nли.\nмэсо ли, папонун.'],
      ['quality',0,'ну ри сим эм?\nла. ну ри сим на ариам ри сим.','ну ри сим эм?\nла. ну сим ариам сим.'],
      ['oneObject',0,'и тэ пи на би эт мэлуми вумипо.','и пи би мэлуми вумипо.']
    ]) {
      await page.selectOption('#'+id+'Scene',{index});
      // Each exercise link opens the checker as a separate document.
      await parser.goto('about:blank');
      await parser.goto(await page.locator('#'+id+'Try').evaluate(a=>a.href));
      assert.equal(await parser.inputValue('#phrase'),await display(full));
      if(id==='oneObject'){
        assert.equal(await parser.innerText('#syntax p b'),await display(short));
        await parser.fill('#phrase',await display(short));
        assert.equal(await parser.innerText('#syntax > b'),await display(full));
      }else{
        await parser.click('#syntax .use-short');
        assert.equal(await parser.inputValue('#phrase'),await display(short));
        await parser.click('#restore');
        assert.equal(await parser.inputValue('#phrase'),await display(full));
      }
      if(lang==='en') assert.doesNotMatch(await parser.innerText('#syntax'),/[а-яё]/iu);
    }
  } finally {await parser.close();}
}

async function winterListening(page,lang) {
  const ids=[], lengths=[];
  const names=lang==='ru'?['Варежка и помпон','Снеговик и котёнок','Варежка и бантик','Снеговик и кролик']:
    ['Mitten and pompom','Snowman and kitten','Mitten and bow','Snowman and rabbit'];
  for(let i=0;i<8;i++){
    await page.click('#winterPlay');
    await page.waitForSelector('#winterHeard');
    assert.ok(!await page.locator('#winterChoices').isVisible());
    const clip=await page.evaluate(()=>window.trialClips.at(-1));
    const reply=clip.split(' ла. ')[1], parts=reply.split(' ');
    const id=['папон','вумипо','ласипо','пипу'].findIndex(w=>parts.includes(w));
    assert.ok(id>=0,reply);
    assert.equal(parts[0],id%2?'нэлопо':'пулипу');
    ids.push(id);
    lengths.push(parts.length===4);
    await page.click('#winterReveal');
    const answer=page.locator('#winterChoices button').nth(id);
    assert.equal(await answer.innerText(),names[id]);
    await answer.click();
  }
  assert.equal(new Set(ids.slice(0,4)).size,4);
  assert.deepEqual(ids.slice(0,4),ids.slice(4));
  assert.deepEqual(lengths.slice(0,4),lengths.slice(4).map(n=>!n));
  assert.deepEqual(await page.locator('#winterLong,#winterShort').allTextContents(),['4 / 4','4 / 4']);
  if(lang==='en') assert.doesNotMatch(await page.innerText('#winter'),/[а-яё]/iu);
  await page.click('#winterReset');
}

async function checkNest(page,lang) {
  const count=await page.evaluate(async () => {
    const get=id=>document.getElementById(id);
    const questions=['мил мэлуми вумипо','мил нумипул витупу','би бэмусу','мил момос мипуло',
      'пи ласипо','мил пувими пувир','пи булуку','мэло бусипо бэмусу'];
    const recordings=new Set(), totals=[0,0];
    for(const scene of get('nestScene').options)for(const tone of get('nestTone').options)
      for(const answer of get('nestReply').options) {
        get('nestScene').selectedIndex=scene.index;
        get('nestTone').selectedIndex=tone.index;
        get('nestReply').selectedIndex=answer.index;
        get('nestReply').dispatchEvent(new Event('change'));
        await Promise.resolve();
        const q=questions[scene.index]+' эм';
        const first=answer.index<2?'ла. ':'ли. ';
        const last=answer.index%2?'ли.':'ла.';
        const reply=s=>first+(tone.index===1?'арун, ':'')+s+(tone.index===2?', витупулун?':'?');
        const costs=[reply('а '+q),reply('на эм')].map((turn,i)=>{
          const full=[q+'?',turn,last], clip=full.join(' '), text=full.join('\n');
          const id=i?'nestShort':'nestFull';
          const form=get(id).querySelector('.form');
          const display=document.documentElement.lang==='en'?window.laiuRoman(text):text;
          if(!Object.hasOwn(laiuClips,clip) || form.dataset.utterance!==clip ||
             form.firstChild.textContent!==display || get(id+'Script').textContent!==text ||
             get(id).querySelectorAll('.listen').length!==1)throw Error('Missing turn '+clip);
          if(!i && decodeURIComponent(new URL(get('nestTry').href).hash)!=='#example='+text)
            throw Error('Wrong link '+text);
          recordings.add(clip);
          const n=clip.match(/[аиоуэ]/gu).length;
          totals[i]+=n;
          return n;
        });
        if(get('nestBeats').textContent!==costs.join(' → '))throw Error('Wrong beat count '+q);
      }
    return [recordings.size,...totals];
  });
  assert.deepEqual(count,[192,1776,1224]);
  await page.selectOption('#nestScene',{index:0});
  await page.selectOption('#nestTone',{index:2});
  await page.selectOption('#nestReply',{index:2});
  assert.equal(await page.innerText('#nestMeaning'),lang==='ru'?
    'Любишь пушистого котёнка? — Нет. А ты, хомячок? — Да.':
    'Do you love the fluffy kitten? — No. How about you, Hammy? — Yes.');
  await page.click('#nestShort .listen');
  await page.waitForSelector('#nestShort .listen[aria-pressed=true]');
  await page.keyboard.press('Escape');
  const parser=await page.context().browser().newPage({offline:true,viewport:page.viewportSize()});
  try {
    const display=s=>page.evaluate(t=>document.documentElement.lang==='en'?window.laiuRoman(t):t,s);
    await parser.goto(await page.locator('#nestTry').evaluate(a=>a.href));
    const dialogue=q=>'мил мэлуми вумипо эм?\nли. '+q+', витупулун?\nла.';
    const full=await display(dialogue('а мил мэлуми вумипо эм'));
    assert.equal(await parser.inputValue('#phrase'),full);
    await parser.click('#syntax .use-short');
    assert.equal(await parser.inputValue('#phrase'),await display(dialogue('на эм')));
    const readings=await parser.innerText('#syntax');
    for(const text of ['и ли мил мэлуми вумипо.','а мил мэлуми вумипо эм, витупулун?','и мил мэлуми вумипо.'])
      assert.ok(readings.includes(await display(text)),text);
    await parser.click('#restore');
    assert.equal(await parser.inputValue('#phrase'),full);

    await parser.goto(await page.locator('#mutualTry').evaluate(a=>a.href));
    const mutual=[
      ['ила пи наа на би наа.','ила пи би наа.'],
      ['арун, ила бис наа на мил наа!','арун, ила бис мил наа!'],
      ['ила би ло наа на пи лу наа.','ила би ло пи лу наа.'],
      ['ила би наа на бис наа.','ила би бис наа.']
    ];
    for(const [index,[long,brief]] of mutual.entries()) {
      await page.selectOption('#mutualScene',{index});
      for(const [suffix,line] of [['Full',long],['Short',brief]]) {
        const term=page.locator('#mutual'+suffix+' .form');
        assert.equal(await term.getAttribute('data-utterance'),line);
        assert.equal(await term.innerText(),await display(line));
        assert.equal(await page.locator('#mutual'+suffix+' .listen').count(),1);
      }
      assert.equal(decodeURIComponent(new URL(await page.locator('#mutualTry').evaluate(a=>a.href)).hash),'#example='+long);
      await parser.fill('#phrase',await display(long));
      assert.equal(await parser.innerText('#syntax p b'),await display(brief));
      await parser.fill('#phrase',await display(brief));
      assert.equal(await parser.innerText('#syntax > b'),await display(long));
    }
  } finally {await parser.close();}
}

async function checkMochi(page,lang) {
  const count=await page.evaluate(async () => {
    const get=id=>document.getElementById(id);
    const scenarios=[
      ['ми','мипуло','мамусу'], ['мил','мэриму','порим'], ['пи','ви пэмису','палуку'],
      ['ву','пусин','мубипу'], ['нум','нупуло','пубэн'], ['ми','ви моман','вэрэл'],
      ['мэло','мулом пува','пунэм'], ['би','бибуку','муром']
    ];
    const records=new Set(), totals=[0,0];
    for(const scene of get('mochiScene').options)for(const tone of get('mochiTone').options)
      for(const choice of get('mochiReply').options) {
        get('mochiScene').selectedIndex=scene.index;
        get('mochiTone').selectedIndex=tone.index;
        get('mochiReply').selectedIndex=choice.index;
        get('mochiReply').dispatchEvent(new Event('change'));
        await Promise.resolve();
        const [v,item,alt]=scenarios[scene.index], fixed=choice.index!==2;
        const ask='эмас а '+v+'?', answer=['ла','ли',alt][choice.index]+'.';
        const question=words=>(tone.index===1?'восонун, ':'')+words+(tone.index===2?', вумиполун?':'?');
        const long='и '+v+' '+item+'. '+question(fixed?'а '+v+' '+item+' эм':'эмас а '+v);
        const short=item+'. '+question(fixed?'а эм':'эмас а');
        const cost=[long,short].map((turn,i)=>{
          const id=i?'mochiShort':'mochiFull';
          const lines=[ask,turn,answer], clip=lines.join(' '), visible=lines.join('\n');
          const form=get(id).querySelector('.form');
          const display=document.documentElement.lang==='en'?window.laiuRoman(visible):visible;
          if(!Object.hasOwn(laiuClips,clip) || form.dataset.utterance!==clip ||
             form.firstChild.textContent!==display || get(id+'Script').textContent!==visible ||
             get(id).querySelectorAll('.listen').length!==1)throw Error('Missing recording or text '+clip);
          records.add(clip);
          const n=clip.match(/[аиоуэ]/gu).length;
          totals[i]+=n;
          return n;
        });
        if(get('mochiBeats').textContent!==cost.join(' → ') ||
           decodeURIComponent(new URL(get('mochiTry').href).hash)!=='#example='+[ask,long,answer].join('\n'))
          throw Error('Wrong exchange '+long);
      }
    return [records.size,...totals];
  });
  assert.deepEqual(count,[144,1347,963]);
  await page.selectOption('#mochiScene',{index:0});
  await page.selectOption('#mochiTone',{index:1});
  await page.selectOption('#mochiReply',{index:2});
  assert.equal(await page.innerText('#mochiMeaning'),lang==='ru'?
    'Чего хочется? — Моти. Персик, а тебе чего хочется? — Зефира.':
    'What would you like? — Mochi. Peach, what would you like? — A fruit marshmallow.');
  await page.click('#mochiShort .listen');
  await page.waitForSelector('#mochiShort .listen[aria-pressed=true]');
  await page.keyboard.press('Escape');
  const parser=await page.context().browser().newPage({viewport:page.viewportSize()});
  try {
    parser.setDefaultTimeout(7500);
    const display=s=>parser.evaluate(t=>document.documentElement.lang==='en'?window.laiuRoman(t):t,s);
    for(const index of [1,2]) {
      await page.selectOption('#mochiReply',{index});
      await parser.goto('about:blank');
      await parser.goto(await page.locator('#mochiTry').evaluate(a=>a.href));
      const ask='эмас а ми?\n', answer=index===1?'\nли.':'\nмамусу.';
      const q=index===1?'а ми мипуло эм?':'эмас а ми?';
      const long='и ми мипуло. восонун, '+q;
      const short='мипуло. восонун, '+(index===1?'а эм?':'эмас а?');
      assert.equal(await parser.inputValue('#phrase'),await display(ask+long+answer));
      assert.equal(await parser.locator('#syntax [data-saved]').count(),2);
      await parser.click('#syntax .use-short');
      assert.equal(await parser.inputValue('#phrase'),await display(ask+short+answer));
      for(const t of ['и ми мипуло.','восонун, '+q,index===1?'и ли ми мипуло.':'и ми мамусу.'])
        assert.ok((await parser.innerText('#syntax')).includes(await display(t)),t);
      await parser.click('#restore');
      assert.equal(await parser.inputValue('#phrase'),await display(ask+long+answer));
    }
  } finally {await parser.close();}
}

async function checkRain(page, lang) {
  const count=await page.evaluate(async () => {
    const get=id=>document.getElementById(id);
    const tails=['пи випику','пи ви вуруку','би бэнупу','мил нупику','ми мунису','бис бибуку','пи нэвуку','ми пунилу'];
    const heard=new Set(), totals=[0,0];
    for(const scene of get('rainScene').options)for(const tone of get('rainTone').options)
      for(const answer of get('rainReply').options) {
        get('rainScene').selectedIndex=scene.index;
        get('rainTone').selectedIndex=tone.index;
        get('rainReply').selectedIndex=answer.index;
        get('rainReply').dispatchEvent(new Event('change'));
        await Promise.resolve();
        const reply=answer.index?'ли.':'ла.';
        const tail=tails[scene.index], call=tone.index;
        const line=t=>'и '+tail+'. '+(call===1?'випикулун, ':'')+'а '+t+'эм'+(call===2?', вумиполун':'')+'?';
        const costs=[line(tail+' '),line('')].map((turn,j)=>{
          const id=j?'rainShort':'rainFull', text=turn+' '+reply;
          const term=get(id).querySelector('.form');
          const display=document.documentElement.lang==='en'?window.laiuRoman(text):text;
          if(!Object.hasOwn(laiuClips,text) || term.dataset.utterance!==text ||
             term.firstChild.textContent!==display || get(id+'Script').textContent!==text ||
             get(id).querySelectorAll('.listen').length!==1)throw Error('Missing recording or text '+text);
          heard.add(text);
          const beats=text.match(/[аиоуэ]/gu).length;
          totals[j]+=beats;
          return beats;
        });
        if(get('rainBeats').textContent!==costs.join(' → ') ||
           decodeURIComponent(new URL(get('rainTry').href).hash)!=='#example='+line(tail+' ')+'\n'+reply)
          throw Error('Wrong question '+tail);
      }
    return [heard.size,...totals];
  });
  assert.deepEqual(count,[96,716,518]);
  await page.selectOption('#rainScene',{index:1});
  await page.selectOption('#rainTone',{index:2});
  await page.selectOption('#rainReply',{index:1});
  assert.equal(await page.innerText('#rainMeaning'),lang==='ru'?
    'Я вижу маленького ежа. А ты, котёнок? — Нет.':
    'I can see a little hedgehog. How about you, Kitten? — No.');
  await page.click('#rainShort .listen');
  await page.waitForSelector('#rainShort .listen[aria-pressed=true]');
  await page.keyboard.press('Escape');
  const parser=await page.context().browser().newPage({viewport:page.viewportSize()});
  try {
    parser.setDefaultTimeout(7500);
    await parser.goto(await page.locator('#rainTry').evaluate(a=>a.href));
    const display=s=>parser.evaluate(t=>document.documentElement.lang==='en'?window.laiuRoman(t):t,s);
    const lead='и пи ви вуруку. ', full='а пи ви вуруку эм, вумиполун?', brief='а эм, вумиполун?';
    assert.equal(await parser.inputValue('#phrase'),await display(lead+full+'\nли.'));
    assert.equal(await parser.innerText('#syntax [data-saved]'),await display(brief));
    await parser.click('#syntax .use-short');
    assert.equal(await parser.inputValue('#phrase'),await display(lead+brief+'\nли.'));
    for(const text of [full,'и ли пи ви вуруку.'])
      assert.ok((await parser.innerText('#syntax')).includes(await display(text)));
  } finally {await parser.close();}
}

async function checkShore(page,lang) {
  const count=await page.evaluate(async () => {
    const get=id=>document.getElementById(id);
    const display=text=>document.documentElement.lang==='en'?window.laiuRoman(text):text;
    const tails=['пи вимуку','пи ви санису','би бавипу','мил нувэ','ми ви пува','мэло нувэ','пи повису','ми но'];
    const heard=new Set(), totals=[0,0];
    for(const scene of get('seaScene').options)for(const tone of get('seaTone').options) {
      get('seaScene').selectedIndex=scene.index;
      get('seaTone').selectedIndex=tone.index;
      get('seaTone').dispatchEvent(new Event('change'));
      await Promise.resolve();
      const tail=tails[scene.index], i=tone.index;
      const ask=['','арун, ','вимун, '][i]+'и '+tail+'.';
      const answer=s=>(i===1?'вимун, ':'')+s+(i===2?', вумиполун.':'.');
      const full=answer('и мэсо '+tail), brief=answer('мэсо');
      const cost=[full,brief].map((line,j)=>{
        const id=j?'seaShort':'seaFull', text=ask+' '+line;
        const term=get(id).querySelector('.form');
        if(!Object.hasOwn(laiuClips,text) || term.dataset.utterance!==text ||
            term.firstChild.textContent!==display(text) || get(id+'Script').textContent!==text ||
            get(id).querySelectorAll('.listen').length!==1)throw Error('Missing recording or text '+text);
        heard.add(text);
        const beats=text.match(/[аиоуэ]/gu).length;
        totals[j]+=beats;
        return beats;
      });
      if(get('seaBeats').textContent!==cost.join(' → ') ||
         decodeURIComponent(new URL(get('seaTry').href).hash)!=='#example='+ask+'\n'+full)
        throw Error('Wrong reply '+brief);
    }
    return [heard.size,...totals];
  });
  assert.deepEqual(count,[48,356,242]);
  await page.selectOption('#seaScene',{index:1});
  await page.selectOption('#seaTone',{index:1});
  assert.equal(await page.innerText('#seaMeaning'),lang==='ru'?
    'Солнышко, я вижу маленькую ракушку. — Сердечко, я тоже.':
    'Sunshine, I can see a little seashell. — Sweetheart, me too.');
  await page.click('#seaShort .listen');
  await page.waitForSelector('#seaShort .listen[aria-pressed=true]');
  await page.keyboard.press('Escape');
  const parser=await page.context().browser().newPage({viewport:page.viewportSize()});
  try {
    parser.setDefaultTimeout(7500);
    await parser.goto(await page.locator('#seaTry').evaluate(a=>a.href));
    const display=s=>parser.evaluate(t=>document.documentElement.lang==='en'?window.laiuRoman(t):t,s);
    const full='вимун, и мэсо пи ви санису.';
    const dialog='арун, и пи ви санису.\n'+full;
    assert.equal(await parser.inputValue('#phrase'),await display(dialog));
    assert.equal(await parser.innerText('#syntax .turn:last-child [data-saved]'),await display('вимун, мэсо.'));
    await parser.click('#syntax .use-short');
    assert.equal(await parser.innerText('#syntax .turn:last-child [data-expanded]'),await display(full));
    if(lang==='en')assert.doesNotMatch(await parser.innerText('#syntax'),/[а-яё]/iu);
    await parser.click('#restore');
    assert.equal(await parser.inputValue('#phrase'),await display(dialog));
  } finally {await parser.close();}
}

async function checkPicnic(page,lang) {
  const count=await page.evaluate(async () => {
    const get=id=>document.getElementById(id);
    const display=text=>document.documentElement.lang==='en'?window.laiuRoman(text):text;
    const witnesses=new Set();
    for(const name of get('teaGuest').options)for(const item of get('teaDish').options)
      for(const b of get('teaReply').querySelectorAll('button')) {
        get('teaGuest').value=name.value;
        get('teaDish').value=item.value;
        b.click();
        await Promise.resolve();
        const choice=b.value==='choose', yes=b.value==='yes';
        const question=(name.value?name.value+', ':'')+(choice?'эмас а ми?':'ми '+item.value+' эм?');
        const full=question+' '+(choice||yes?'и ми '+item.value+', малэ.':'и ли ми '+item.value+', малу.');
        const short=question+' '+(choice?item.value+', малэ.':yes?'ла, малэ.':'ли, малу.');
        for(const [id,line] of [['teaFull',full],['teaShort',short]]) {
          const term=get(id).querySelector('.form');
          if(!Object.hasOwn(laiuClips,line) || term.dataset.utterance!==line ||
             term.firstChild.textContent!==display(line) || get(id+'Script').textContent!==line ||
             get(id).querySelectorAll('.listen').length!==1)throw Error('Missing recording or text '+line);
          witnesses.add(line);
        }
        const cost=[full,short].map(x=>x.match(/[аиоуэ]/gu).length).join(' → ');
        if(get('teaBeats').textContent!==cost || b.getAttribute('aria-pressed')!=='true' ||
           decodeURIComponent(new URL(get('teaTry').href).hash)!=='#example='+full.replace('? ','?\n'))
          throw Error('Wrong reply '+short);
      }
    return witnesses.size;
  });
  assert.equal(count,108);
  await page.selectOption('#teaGuest','вумиполун');
  await page.selectOption('#teaDish','пулика');
  assert.equal(await page.innerText('#teaMeaning'), lang==='ru'?'Котёнок, хочешь печенья? — Нет, спасибо.':
    'Kitten, would you like a cookie? — No, thank you.');
  await page.click('#teaShort .listen');
  await page.waitForSelector('#teaShort .listen[aria-pressed=true]');
  await page.keyboard.press('Escape');
  const parser=await page.context().browser().newPage({viewport:page.viewportSize()});
  parser.setDefaultTimeout(7500);
  try {
    await parser.goto(await page.locator('#teaTry').evaluate(a=>a.href));
    const display=s=>parser.evaluate(t=>document.documentElement.lang==='en'?window.laiuRoman(t):t,s);
    const full='и ли ми пулика, малу.';
    const dialog='вумиполун, ми пулика эм?\n'+full;
    assert.equal(await parser.inputValue('#phrase'),await display(dialog));
    assert.equal(await parser.innerText('#syntax .turn:last-child [data-saved]'),await display('ли, малу.'));
    await parser.click('#syntax .use-short');
    assert.equal(await parser.innerText('#syntax .turn:last-child [data-expanded]'),await display(full));
    await parser.click('#restore');
    assert.equal(await parser.inputValue('#phrase'),await display(dialog));
  } finally {await parser.close();}
}

async function checkTender(page,lang) {
  const expect=(ru,en)=>lang==='ru'?ru:en;
  const call=page.locator('#petCall .form'), results=page.locator('#petResult');
  const choices=await page.locator('#petSelect option').evaluateAll(nodes=>nodes.map(el=>el.value));
  assert.equal(new Set(choices).size,1062);
  const missing=await page.evaluate(keys=>keys.filter(word=>!Object.hasOwn(laiuClips,word)),choices);
  assert.deepEqual(missing,[]);
  for(const name of ['савакун','пэкатун','тусарун','тусколун'])assert.ok(!choices.includes(name));
  assert.equal(await call.innerText(),expect('пувалун','puvalun'));
  await page.fill('#petSearch',expect('облако','cloud'));
  assert.equal(await call.innerText(),expect('бавикун','bavikun'));
  await page.fill('#petSearch','arilun');
  assert.equal(await page.innerText('#petParts'),expect('ари + л + ун','ari + l + un'));
  await page.fill('#petSearch','уууууу');
  assert.ok(await results.isHidden() && await page.isVisible('#petEmpty'));
  await page.click('#petQuick [value="вимун"]');
  assert.equal(await page.innerText('#petParts'),expect('вим + ун','vim + un'));
  assert.equal(await page.locator('#petScript').textContent(),'вимун');
  await page.locator('#petCall .listen').click();
  await page.waitForSelector('#petCall .listen[aria-pressed=true]');
  await page.keyboard.press('Escape');
  const url=new URL(await page.getAttribute('#petTry','href'),page.url());
  assert.equal(url.searchParams.get('lang'),lang);
  assert.equal(decodeURIComponent(url.hash),'#example=мил и эм?\nвимун, и мил а.');
  if(lang==='en') assert.doesNotMatch(await page.innerText('#petSelect'),/[а-яё]/iu);
}
async function checkConversation(page, lang) {
  const cards = page.locator('#conversation article');
  assert.equal(await cards.count(), chats.length);
  const beats = s => s.match(/[аиоуэ]/gu).length;
  for (const [i, [question, full, short, ru, en]] of chats.entries()) {
    const card = cards.nth(i);
    const forms = card.locator('[data-utterance]');
    assert.deepEqual(await forms.evaluateAll(items=>items.map(el=>el.dataset.utterance)), [question, full, short]);
    assert.deepEqual(await forms.allTextContents(), await page.evaluate(lines=>
      lines.map(line=>document.documentElement.lang==='en' ? window.laiuRoman(line) : line),
      [question, full, short]));
    assert.deepEqual(await card.locator('h3').evaluateAll(headings=>headings.map(h=>h.lastChild.textContent)),
      (lang==='en' ? en : ru).split(' — '));
    assert.equal(await card.locator('.native').textContent(), short);
    assert.equal(await card.locator('.listen').count(), 3);
    assert.ok(beats(short)<beats(full));
    assert.equal(await card.locator('.cap b').textContent(), beats(full)+' → '+beats(short));
    const link = new URL(await card.locator('a').getAttribute('href'), page.url());
    assert.ok(decodeURIComponent(link.pathname).endsWith('/Письмо/Проверка.html'));
    assert.equal(link.searchParams.get('conversation'), '1');
    assert.equal(link.searchParams.get('lang'), lang);
    assert.equal(link.hash, '#example='+encodeURIComponent(question+'\n'+full));
  }
}
async function listening(page,lang) {
  const lesson=await page.locator('#recallExample').textContent();
  assert.ok(lesson.includes(lang==='ru'?'Ила ролу нум лу нэпу ин мэпон эм?':'Ila rolu num lu nepu in mepon em?'));
  const panel=page.locator('#pairTrial'), play=panel.locator('#trialPlay');
  const repair=panel.locator('#trialClarify'), reveal=panel.locator('#trialReveal');
  const choose=panel.locator('#trialChoices button');
  assert.equal(await choose.count(),5);
  assert.ok(await repair.isDisabled() && !await reveal.isVisible());
  assert.equal(await page.locator('#trialExport').isEnabled(),false);
  await page.evaluate(()=>{
    const original=HTMLMediaElement.prototype.play;
    window.trialClips=[];
    // Exercise the real media bank. A missing recording must not advance.
    HTMLMediaElement.prototype.play=function(){
      const key=Object.keys(window.laiuClips).find(k=>this.src==='data:audio/mpeg;base64,'+window.laiuClips[k]);
      window.trialClips.push(key);
      this.playbackRate=8;
      return original.call(this);
    };
  });
  const starts=['эмас ила нум ло ин тив?', 'эмбо ила нум ло нэпу?', 'эмас а му ло куа и?', 'эмас и му ло куа а?'];
  const ids=[], lengths=[];
  await play.click();
  await page.keyboard.press('Escape');
  assert.ok(!await reveal.isVisible() && await panel.locator('#trialStopped').isVisible());
  for(let i=0;i<8;i++){
    await play.click();
    await panel.locator('#trialHeard').waitFor();
    assert.ok(!await choose.first().isVisible());
    const clip=await page.evaluate(()=>window.trialClips.at(-1));
    if(i===0) assert.equal(clip,await page.evaluate(()=>window.trialClips[0]));
    const id=starts.findIndex(line=>clip.startsWith(line));
    assert.ok(id>=0);
    ids.push(id);
    lengths.push(clip.includes('лу ролу эм?'));
    if(!i) {
      await repair.click();
      await panel.locator('#trialHeard').waitFor();
      const long=await page.evaluate(()=>window.trialClips.at(-1));
      assert.ok(long.startsWith(starts[id]) && !long.includes('лу ролу эм?'));
    }
    await page.fill('#trialWords','private text <b>0</b> =test');
    await page.selectOption('#trialSound','4');
    await reveal.click();
    assert.ok(await play.isDisabled() && await repair.isDisabled());
    await choose.nth(i===7?4:id).click();
  }
  assert.equal(new Set(ids.slice(0,4)).size,4);
  assert.deepEqual(ids.slice(0,4),ids.slice(4));
  assert.deepEqual(lengths.slice(0,4),lengths.slice(4).map(n=>!n));
  assert.equal(lengths.slice(0,4).filter(Boolean).length,2);
  assert.deepEqual((await panel.locator('#trialLong,#trialShort').allTextContents()).sort(),['3 / 4','4 / 4']);
  assert.equal(await panel.locator('#trialRepairs').innerText(),'1');
  assert.equal(await panel.locator('#trialReview details').count(),8);
  assert.equal(await panel.locator('#trialReview p b').count(),0);
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
  if(lang==='en') assert.doesNotMatch(await panel.textContent(),/[а-яё]/iu);
  const event=page.waitForEvent('download');
  await panel.locator('#trialExport').click();
  const file=await event;
  const rows=(await readFile(await file.path(),'utf8')).trim().split('\n');
  await file.delete();
  assert.equal(rows.length,9);
  assert.doesNotMatch(rows.join('\n'),/private|test|<b>/);
  for(const [i,row] of rows.slice(1).entries()){
    const data=row.split('\t');
    assert.deepEqual(data.slice(0,10),[i+1,lang,ids[i]+1,lengths[i]?'short':'full',i===7?0:ids[i]+1,
      i===7?0:1,4,1,i===0?1:0,i===0?1:0].map(String));
    assert.ok(Number(data[11])>=Number(data[10]));
  }
  await panel.locator('#trialReset').click();
  assert.ok(await page.locator('#trialExport').isDisabled());
  assert.equal(await panel.locator('#trialIndex').innerText(),'1 / 8');
  assert.equal(await panel.locator('#trialReview details').count(),0);
}
// Derive the target independently from the audible words. The pet name
// can come first or last and may have the same stem as the thing seen.
async function littleListening(page,lang) {
  const panel=page.locator('#littleTrial');
  const orders=[],shorts=[],ids=[];
  for(let i=0;i<8;i++){
    await panel.locator('#rolePlay').click();
    await panel.locator('#roleHeard').waitFor();
    assert.ok(!await panel.locator('#roleChoices').isVisible());
    const clip=await page.evaluate(()=>window.trialClips.at(-1));
    const reply=clip.replace(/^эмас а пи\? /u,'').replace(/\.$/u,'');
    const parts=reply.split(', ');
    const call=parts.find(w=>w.endsWith('лун'));
    const object=parts.find(w=>w.includes('ви '));
    assert.deepEqual(new Set(parts),new Set([call,object]));
    assert.match(call,/^(арилун|пувалун)$/u);
    assert.match(object,/^(и пи )?ви (пува|ари)$/u);
    const id=(call==='арилун'?1:3)+Number(object.endsWith('пува'));
    ids.push(id);
    orders.push(parts[0]===call?'first':'last');
    shorts.push(object.startsWith('ви '));
    if(i===1){
      await panel.locator('#roleClarify').click();
      await panel.locator('#roleHeard').waitFor();
      const long=await page.evaluate(()=>window.trialClips.at(-1));
      assert.ok(long.includes('и пи ви '));
      assert.equal(long.replace('и пи ви ','ви '),clip.replace('и пи ви ','ви '));
    }
    await page.fill('#roleWords','private <i>0</i>');
    await panel.locator('#roleReveal').click();
    const answer=panel.locator('#roleChoices button').nth(id-1);
    const meaning=await answer.innerText();
    assert.ok(meaning.includes(call==='арилун'?(lang==='ru'?'Звёздочкой':'Star'):(lang==='ru'?'Булочкой':'Sweet Bun')));
    assert.ok(meaning.endsWith(object.endsWith('пува')?(lang==='ru'?'булочку':'bun'):(lang==='ru'?'звезду':'star')));
    await answer.click();
  }
  assert.equal(new Set(ids.slice(0,4)).size,4);
  assert.deepEqual(ids.slice(0,4),ids.slice(4));
  assert.deepEqual(orders.slice(0,4),orders.slice(4));
  assert.deepEqual(shorts.slice(0,4),shorts.slice(4).map(n=>!n));
  assert.equal(new Set(orders.slice(0,4).map((w,i)=>w+shorts[i])).size,4);
  assert.deepEqual(await panel.locator('#roleLong,#roleShort').allTextContents(),['4 / 4','4 / 4']);
  assert.equal(await panel.locator('#roleReview details').count(),8);
  assert.equal(await panel.locator('#roleReview i').count(),0);
  assert.equal(await panel.locator('#roleRepairs').innerText(),'1');
  if(lang==='en') assert.doesNotMatch(await panel.textContent(),/[а-яё]/iu);
  const event=page.waitForEvent('download');
  await panel.locator('#roleExport').click();
  const file=await event;
  assert.equal(file.suggestedFilename(),'Laiu-names.tsv');
  const data=await readFile(await file.path(),'utf8');
  await file.delete();
  assert.doesNotMatch(data,/private|<i>/);
  assert.deepEqual(data.trim().split('\n').map(line=>line.split('\t').at(-1)),['address_position',...orders]);
  assert.ok(await page.locator('#trialExport').isDisabled());
  await panel.locator('#roleReset').click();
  assert.ok(await panel.locator('#roleExport').isDisabled());
  assert.equal(await panel.locator('#roleReview details').count(),0);
}
// Read the actual clip to recover the two answers. Lia replies first,
// then Mia, even though Mia was the one who opened the conversation.
async function kittenListening(page,lang) {
  const panel=page.locator('#kittenTrial'), ids=[], lengths=[];
  const names=lang==='ru'?['Обе','Только Лия','Только Мия','Ни одна']:['Both','Only Lia','Only Mia','Neither'];
  assert.equal(await panel.count(),1);
  assert.ok(await panel.locator('#kittenExport').isDisabled());
  for(let i=0;i<8;i++){
    await panel.locator('#kittenPlay').click();
    await panel.locator('#kittenHeard').waitFor();
    assert.ok(!await panel.locator('#kittenChoices').isVisible());
    const clip=await page.evaluate(()=>window.trialClips.at(-1));
    const match=/^мил мэлуми вумипо эм\? (ла|ли)\. (на|а мил мэлуми вумипо) эм\? (ла|ли)\.$/u.exec(clip);
    assert.ok(match,clip);
    const id=Number(match[1]==='ли')*2+Number(match[3]==='ли');
    ids.push(id);
    lengths.push(match[2]==='на');
    if(lengths[i] && !lengths.slice(0,-1).includes(true)){
      await panel.locator('#kittenClarify').click();
      await panel.locator('#kittenHeard').waitFor();
      assert.equal(await page.evaluate(()=>window.trialClips.at(-1)),clip.replace(' на эм?', ' а мил мэлуми вумипо эм?'));
    }
    await panel.locator('#kittenReveal').click();
    const answer=panel.locator('#kittenChoices button').nth(id);
    assert.equal(await answer.innerText(),names[id]);
    await answer.click();
  }
  assert.equal(new Set(ids.slice(0,4)).size,4);
  assert.deepEqual(ids.slice(0,4),ids.slice(4));
  assert.equal(lengths.slice(0,4).filter(Boolean).length,2);
  assert.deepEqual(lengths.slice(0,4),lengths.slice(4).map(n=>!n));
  assert.deepEqual(await panel.locator('#kittenLong,#kittenShort').allTextContents(),['4 / 4','4 / 4']);
  assert.equal(await panel.locator('#kittenRepairs').innerText(),'1');
  if(lang==='en') assert.doesNotMatch(await panel.textContent(),/[а-яё]/iu);
  await panel.locator('#kittenReset').click();
  assert.ok(await panel.locator('#kittenExport').isDisabled());
}
const browser = await chromium.launch({channel: 'chrome', headless: true});
try {
  for (const [lang, width] of [['en', 320], ['ru', 1100]]) {
    const errors = [];
    const page = await browser.newPage({offline: true, viewport: {width, height: 740}});
    page.setDefaultTimeout(7500);
    page.on('pageerror', e => errors.push(e.message));
    page.on('console', m => { if (m.type() === 'error') errors.push(m.text().slice(0,160)); });
    page.on('request', r => { if (/^https?:/.test(r.url())) errors.push(r.url()); });
    await page.goto(url + '?lang=' + lang);
    await page.evaluate(() => document.fonts.ready);
    assert.equal(await page.inputValue('#scriptFace'), 'FlowNarrow');
    assert.equal(await page.innerText('#written'), lang === 'en' ? '2025 tumo' : '2025 тумо');
    assert.equal(await page.locator('.listen').count(), 18+3*chats.length+26+11*2);
    const hear=page.locator('#blindPlay'), bun=page.locator('#bunFirst'), place=page.locator('#marketFirst');
    assert.ok(await bun.isDisabled() && await place.isDisabled());
    await page.evaluate(()=>{
      const original=HTMLMediaElement.prototype.play;
      window.recorded=[];
      HTMLMediaElement.prototype.play=function(){
        const clip=['то. тоу.','тоу. то.','лэм тив, лу ролу эм?','лэм мэпон, лу ролу эм?','лу ролу эм?'].find(key=>this.src==='data:audio/mpeg;base64,'+window.laiuClips[key]);
        if(clip) window.recorded.push(clip);
        return original.call(this);
      };
    });
    await hear.click();
    assert.ok(await place.isDisabled());
    await page.keyboard.press('Escape');
    assert.ok(await bun.isDisabled() && !(await page.isVisible('#noSound')));
    await hear.click();
    await page.waitForSelector('#heard');
    const order=await page.evaluate(()=>window.recorded.slice());
    assert.equal(order.length,2);
    assert.ok(order[0] && order[0]===order[1]);
    assert.equal(await page.innerText('#heardWords'),'');
    assert.doesNotMatch(await hear.evaluate(b=>b.outerHTML),/тоу|tou/iu);
    await (order[1]==='то. тоу.'?bun:place).click();
    assert.ok(await page.isVisible('#matched'));
    assert.equal(await page.innerText('#heardWords'),lang==='ru'?order[1]:await page.evaluate(line=>window.laiuRoman(line),order[1]));
    await page.locator('#another').click();
    await page.waitForSelector('#heard');
    const next=await page.evaluate(()=>window.recorded.at(-1));
    await (next==='то. тоу.'?place:bun).click();
    assert.ok(await page.isVisible('#missed'));
    assert.ok(await bun.isDisabled() && await place.isDisabled());
    const memory=page.locator('#hear-memory'), choose=memory.locator('[data-choice]');
    const teaClips=['лэм тив, лу ролу эм?','лэм мэпон, лу ролу эм?','лу ролу эм?'];
    for(let i=0;i<3;i++) {
      // Draw each real clip once. Check its actual media source before
      // answering so a reordered question cannot pass with a matching label.
      await memory.evaluate((box,index)=>{
        const random=Math.random;
        try {
          Math.random=()=>(index+.5)/3;
          box.querySelector(index?'[data-next]':'[data-play]').click();
        } finally { Math.random=random; }
      },i);
      assert.equal(await memory.locator('[data-words]').textContent(),'');
      await memory.locator('[data-heard]').waitFor();
      assert.equal(await page.evaluate(()=>window.recorded.at(-1)),teaClips[i]);
      await choose.nth(i).click();
      assert.ok(await memory.locator('[data-ok]').isVisible());
      assert.ok(await memory.locator('[data-answer]').nth(i).isVisible());
      assert.ok(await choose.nth(i).isDisabled());
    }
    await checkConversation(page,lang);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    if (lang === 'en') {
      const shown = await page.evaluate(() => {
        const view = document.body.cloneNode(true);
        view.querySelectorAll('script,.native').forEach(x => x.remove());
        return view.textContent + document.title +
          [...view.querySelectorAll('[aria-label]')].map(e => e.ariaLabel).join('');
      });
      assert.doesNotMatch(shown, /[а-яё]/i);
    }
    await page.locator('.listen').first().click();
    await page.waitForSelector('.listen[aria-pressed=true]');
    await page.locator('.listen').nth(1).click();
    await page.waitForSelector('.short .listen[aria-pressed=true]');
    assert.equal(await page.locator('.listen[aria-pressed=true]').count(), 1);
    const reply = page.locator('#conversation .short .listen').first();
    await reply.click();
    await page.waitForSelector('#conversation .short .listen[aria-pressed=true]');
    assert.equal(await page.locator('.listen[aria-pressed=true]').count(), 1);
    await reply.click();
    assert.equal(await page.innerText('#beats'), '20 → 10');
    assert.equal(await page.innerText('#expanded'), await page.inputValue('#source'));
    await page.locator('[data-phrase]').nth(1).click();
    assert.equal(await page.innerText('#beats'), '23 → 14');
    assert.equal(await page.innerText('#expanded'), await page.inputValue('#source'));
    await page.locator('[data-phrase]').nth(2).click();
    assert.equal(await page.innerText('#beats'), '24 → 16');
    assert.equal(await page.innerText('#expanded'), await page.inputValue('#source'));
    await page.locator('[data-phrase]').nth(3).click();
    assert.ok(await page.isVisible('#declined'));
    assert.equal(await page.textContent('#compressed'), '');
    await page.locator('[data-phrase]').last().click();
    assert.equal(await page.innerText('#beats'), '9 → 8');
    for (const phrase of ['ila pi tam na pi tiv bu', 'авэ рэл лу умэ на рэл лу омэ', 'ила пи там на а пи тив']) {
      await page.fill('#source', phrase);
      assert.ok(await page.isVisible('#declined'), phrase);
    }
    await page.fill('#source', 'ila pi ar na ila pi nu.');
    assert.equal(await page.innerText('#compressed'), lang === 'ru' ? 'ила пи ар на ну.' : 'ila pi ar na nu.');
    await page.locator('[data-value]').nth(1).click();
    assert.equal(await page.innerText('#totals'), '6 → 6');
    await page.locator('[data-value]').last().click();
    assert.equal(await page.innerText('#written'), lang === 'en' ? '1 pa 0' : '1 па 0');
    for (const text of ['07','1,2','1 kiti','0 pa 1','10000000','pa','‹A1›3','4ч','<b>']) {
      await page.fill('#entry', text);
      assert.ok(await page.isVisible('#bad'), text);
      assert.equal(await page.textContent('#oral'), '');
    }
    const error = await page.evaluate(rows => {
      const input = document.getElementById('entry');
      const display = text => document.documentElement.lang === 'en' ? window.laiuRoman(text) : text;
      for (const [full, short] of rows) {
        for (const line of new Set([full, short])) {
          input.value = display(line);
          input.dispatchEvent(new Event('input'));
          if (document.getElementById('result').hidden ||
              document.getElementById('oral').textContent !== display(full) ||
              document.getElementById('written').textContent !== display(short)) return line;
        }
      }
      return null;
    }, pairs);
    assert.equal(error, null);
    await checkTender(page,lang);
    await checkPicnic(page,lang);
    await checkNest(page,lang);
    await checkMochi(page,lang);
    await checkRain(page,lang);
    await checkShore(page,lang);
    await listening(page,lang);
    await littleListening(page,lang);
    await kittenListening(page,lang);
    await winterListening(page,lang);
    await winterSpeech(page,lang);
    await page.fill('#entry', '‹Ada-12› 12');
    await page.click('.laiu-bar button');
    assert.equal(await page.innerText('#seaMeaning'),lang==='ru'?
      'Sunshine, I can see a little seashell. — Sweetheart, me too.':
      'Солнышко, я вижу маленькую ракушку. — Сердечко, я тоже.');
    assert.equal(await page.innerText('#mochiMeaning'),lang==='ru'?
      'What would you like? — Mochi. Peach, what would you like? — A fruit marshmallow.':
      'Чего хочется? — Моти. Персик, а тебе чего хочется? — Зефира.');
    assert.equal(await page.innerText('#rainMeaning'),lang==='ru'?
      'I can see a little hedgehog. How about you, Kitten? — No.':
      'Я вижу маленького ежа. А ты, котёнок? — Нет.');
    assert.equal(await page.innerText('#petCall .form'),lang==='ru'?'vimun':'вимун');
    assert.equal(await page.innerText('#teaMeaning'),lang==='ru'?'Kitten, would you like a cookie? — No, thank you.':
      'Котёнок, хочешь печенья? — Нет, спасибо.');
    await checkConversation(page,lang==='ru'?'en':'ru');
    assert.equal(await page.inputValue('#entry'), '‹Ada-12› 12');
    assert.equal(await page.innerText('#written'), '‹Ada-12› 12');
    assert.equal(await page.innerText('#oral'), lang === 'ru' ? '‹Ada-12› katim kiti' : '‹Ada-12› катим кити');
    assert.deepEqual(errors, []);
    await page.close();
    console.log(lang, width, '· 9 spoken pairs · 28 conversations + 48 follow-up questions + 72 sweet shop exchanges + 96 replies + 48 agreements + 10 paired qualities + 8 shared objects + 4 reciprocal pairs + a return to a topic · 1000 exact conversions · invalid inputs rejected');
  }
} finally {
  await browser.close();
}
