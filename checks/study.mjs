// Optional offline check of a workbook built by study.py --html.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {checkFaces} from './lettering.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
if (!process.argv[2]) throw Error('Укажите путь к тетради');
const url = pathToFileURL(resolve(process.argv[2])).href;
const browser = await chromium.launch({channel:'chrome', headless:true});
try {
  for (const width of [1180, 360]) {
    const page = await browser.newPage({offline:true,viewport:{width,height:820}});
    const errors = [];
    page.on('pageerror', err => errors.push(err.message));
    page.on('request', req => { if (req.url() !== url && !req.url().startsWith('data:')) errors.push(req.url()); });
    page.setDefaultTimeout(4500);
    await page.goto(url);
    const check = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
    const tab = name => page.click('[aria-controls="'+name+'"]');
    const data = await page.locator('#data').evaluate(n => JSON.parse(n.textContent));
    assert.ok(await page.locator('img').evaluate(n => n.complete && n.naturalWidth>0));
    await page.check('#script');
    await page.evaluate(() => document.fonts.ready);
    await checkFaces(page,'h1 span',4);
    for (let i=0;i<9;i++) {
      await page.selectOption('#lesson',{index:i});
      assert.ok(await check());
    }
    await page.uncheck('#script');
    await page.selectOption('#lesson',{index:1});
    for (const [value,part] of [['','запиши'],['а ки эм?','долготу'],['аа ки эм','знак'],['а а ки эм?','границы'],['аа ки лу?','слово']]) {
      await page.fill('#a2а',value);
      await page.click('#q2а button:first-of-type');
      assert.ok((await page.innerText('#q2а output')).includes(part));
    }
    await page.click('#q2а .key');
    assert.match(await page.innerText('#q2а output'), /аа ки эм\?/);
    assert.match(await page.innerText('#score'), /0 из 32/);
    for (const [key,[answer]] of Object.entries(data.keys)) {
      await page.selectOption('#lesson',{index:Number(key.slice(0,-1))-1});
      await page.fill('#a'+key,' '+answer.toUpperCase().replaceAll(' ','  ')+' ');
      await page.press('#a'+key,'Enter');
      assert.ok(await page.isVisible('#q'+key+' output.ok'),key);
      assert.ok(await check());
    }
    assert.match(await page.innerText('#score'),/32 из 32/);
    await page.fill('#a9в','и');
    assert.match(await page.innerText('#score'),/31 из 32/);
    await page.click('#continue');
    assert.ok(await page.isVisible('#play'));
    for (let i=0;i<100;i++) {
      await page.fill('#scene',String(i+1));
      const [a,b] = data.scenes[i];
      assert.deepEqual(await page.locator('.turn code').allTextContents(),[a[0],b[0]]);
      assert.equal(await page.locator('.turn .tag').count(),Number(a[2])+Number(b[2]));
      assert.equal(await page.locator('.turn code:visible').count(),1);
      assert.ok(await check());
    }
    for (const value of ['','0','1.5','101']) {
      await page.fill('#scene',value);
      assert.equal(await page.locator('.turn').count(),0);
    }
    await page.fill('#scene','60');
    await page.selectOption('#role',{index:1});
    await page.locator('.turn summary').last().click();
    assert.match(await page.innerText('#turns'),/и нэм ло\. лэлэ и ли нэм\./);
    await page.click('#after');
    assert.equal(await page.locator('.turn details[open]').count(),0);
    await page.click('#before');
    await page.selectOption('#role',{index:2});
    assert.equal(await page.locator('.turn code:visible').count(),2);
    await tab('dict');
    assert.match(await page.innerText('#found'), /24 из 830/);
    await page.click('#more');
    assert.match(await page.innerText('#found'), /48 из 830/);
    await page.fill('#meaning','Слышать');
    assert.ok((await page.locator('#results code').allTextContents()).includes('би'));
    await page.fill('#meaning','мэс');
    assert.ok(!(await page.locator('#results code').allTextContents()).includes('мэс'));
    await page.selectOption('#scope',{index:1});
    assert.equal(await page.locator('#results code').first().textContent(),'мэс');
    await page.fill('#meaning','');
    assert.match(await page.innerText('#found'),/16 из 16/);
    await page.selectOption('#scope',{index:3});
    assert.deepEqual((await page.locator('#results code').allTextContents()).sort(), ['ирман','мав','нонки','рунки','сул']);
    await page.fill('#meaning','нонки');
    assert.match(await page.innerText('#results'), /нэо ки/);
    assert.ok(await check());
    await tab('book');
    assert.equal(await page.inputValue('#a9в'),'и');
    await page.reload();
    assert.match(await page.innerText('#score'), /0 из 32/);
    assert.deepEqual(errors,[]);
    console.log(width,'offline, lessons, exercises, roles, trial labels, dictionary');
    await page.close();
  }
} finally { await browser.close(); }
