// Optional headless regression. Run from the repository root.
import {strict as assert} from 'node:assert';
import {createRequire} from 'node:module';
import {execFileSync} from 'node:child_process';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {assertWriting} from './lettering.mjs';
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const url = pathToFileURL(resolve('Письмо/Мысль.html')).href;
const roman = text => text.replace(/[аэиоупбтквсмнрл]/g, c => 'aeioupbtkvsmnrl'['аэиоупбтквсмнрл'.indexOf(c)]);
const {pairs, extra} = JSON.parse(execFileSync(process.env.PYTHON || 'python', ['-X','utf8','-c',`
import json
from expression_trial import CARDS
from expression import parse, graph, say
def trial(s):
    root = parse(s)
    return dict(rows=graph(root), compact=say(root, True), full=say(root))
print(json.dumps(dict(pairs=[[trial(x) for x in pair] for pair in CARDS],
                      extra=trial('о лэ нэм на мэу тэ и ли ру лу эт'))))
`], {cwd:resolve('checks'), encoding:'utf8'}));

function report(width, face, areas) {
  const ratios = areas.map(area => {
    const [x,y,a,b] = [...area.matchAll(/(\d+) × (\d+)/g)].flatMap(m => [Number(m[1]), Number(m[2])]);
    assert.ok([x,y,a,b].every(n => n > 0), area);
    return x*y/(a*b);
  }).sort((a,b) => a-b);
  const mid = ratios.length / 2;
  console.log(width, face, areas.length, 'graphs, first', areas[0]);
  console.log('Graph/text rectangle ratio, min / median / max',
    [ratios[0], (ratios[mid-1]+ratios[mid])/2, ratios.at(-1)].map(n => n.toFixed(2)).join(' / '));
}

const browser = await chromium.launch({channel:'chrome', headless:true});
try {
  for (const width of [360, 1180, 1250]) {
    const page = await browser.newPage({viewport:{width,height:820}});
    const errors = [];
    page.on('pageerror', e => errors.push(e.message));
    page.setDefaultTimeout(5000);
    await page.goto(url);
    const text = () => page.textContent('#phrase');
    const json = async () => JSON.parse(await page.inputValue('#json'));
    const layout = async () => {
      const result = await page.evaluate(() => {
        const nodes = [...document.querySelectorAll('.node')].map(n => n.getBoundingClientRect());
        const overlap = nodes.some((n,i) => nodes.slice(i+1).some(m =>
          n.x < m.right && n.right > m.x && n.y < m.bottom && n.bottom > m.y));
        const obscured = [...document.querySelectorAll('#paths path[marker-end]')].some(path => {
          const {x,y} = path.ownerSVGElement.getBoundingClientRect();
          for (let i=0; i<=20; i++) {
            const pt = path.getPointAtLength(path.getTotalLength()*i/20);
            if (nodes.some(n => pt.x+x > n.x && pt.x+x < n.right && pt.y+y > n.y && pt.y+y < n.bottom))
              return true;
          }
          return false;
        });
        const clipped = [...document.querySelectorAll('.node, #reading, #fragment')].some(el =>
          el.scrollWidth > el.clientWidth + 1 || el.scrollHeight > el.clientHeight + 1);
        return {overflow:document.documentElement.scrollWidth > innerWidth, overlap, obscured, clipped};
      });
      assert.deepEqual(result, {overflow:false, overlap:false, obscured:false, clipped:false});
    };
    assert.ok(await page.isChecked('#script'));
    assert.ok(await page.isEnabled('#scriptFace'));
    assert.deepEqual(await page.locator('#scriptFace option').allTextContents(), [
      'Печатный · Bloom Narrow', 'Рукописный сжатый · Flow Narrow', 'Табличный · Mono Narrow',
    ]);
    await page.waitForSelector('body.script');
    await assertWriting(page, '#phrase');
    await layout();
    await page.click('#lang');
    for (const [i, pair] of pairs.entries()) {
      await page.selectOption('#card', String(i));
      assert.equal(await text(), pair[0].compact);
      for (const id of ['#reading','#fragmentReading']) {
        const reader = await page.locator(id).ariaSnapshot();
        assert.ok(reader.includes(roman(pair[0].compact)), reader);
        assert.doesNotMatch(reader, /[а-яё]/i);
      }
      assert.doesNotMatch(await page.locator('#board').ariaSnapshot(), /[а-яё]/i);
      assert.ok(await page.locator('.node small').evaluateAll(nodes =>
        nodes.every(n => !/[а-яё]/i.test(n.textContent))));
      await layout();
    }
    await page.selectOption('#card', '0');
    const cost = await page.textContent('#cost');
    await page.uncheck('#script');
    assert.equal(await page.textContent('#cost'), cost);
    assert.ok((await page.locator('#phrase').ariaSnapshot()).includes(roman(pairs[0][0].compact)));
    for (const [i,pair] of pairs.entries()) {
      await page.selectOption('#card', String(i));
      for (const [side,data] of pair.entries()) {
        await page.click(side ? '#b' : '#a');
        assert.equal(await text(), roman(data.compact));
        assert.equal(await page.textContent('#fragment'), roman(data.compact));
        assert.deepEqual(await json(), data.rows);
        assert.doesNotMatch((await page.locator('.node .speech').allTextContents()).join(' '), /[а-яё]/i);
        await page.click('#full');
        assert.equal(await text(), roman(data.full));
        await page.click('#short');
        await layout();
      }
    }
    await page.selectOption('#card', '0');
    await page.click('#a');
    await page.click('#practice');
    await page.fill('#attempt', pairs[0][0].compact);
    await page.click('#quiz button.primary');
    assert.match(await page.textContent('#feedback'), /Exact match/);
    await page.click('#practice');
    const typed = roman(pairs[0][0].compact);
    await page.fill('#attempt',typed);
    await page.click('#lang');
    assert.equal(await page.inputValue('#attempt'),typed);
    assert.ok(await page.isHidden('#reading'));
    await page.click('#quiz button.primary');
    assert.match(await page.textContent('#feedback'), /совпала/);
    await page.click('#lang');
    await page.click('#practice');
    await page.fill('#attempt',typed);
    await page.click('#quiz button.primary');
    assert.match(await page.textContent('#feedback'), /Exact match/);
    await page.click('#lang');
    const areas = [];
    for (const [i, pair] of pairs.entries()) {
      await page.selectOption('#card', String(i));
      for (const [side, data] of pair.entries()) {
        await page.click(side ? '#b' : '#a');
        await page.click('#short');
        assert.equal(await text(), data.compact);
        assert.deepEqual(await json(), data.rows);
        await layout();
        areas.push(await page.textContent('#area'));
        assert.equal(await page.locator('#paths path[marker-end]').count(),
          data.rows.reduce((s,n) => s+n[2].length,0));
        await page.click('#less');
        assert.ok((await text()).includes('…'));
        assert.ok(await page.isDisabled('#practice'));
        await page.click('#more');
        const root = page.locator('.root');
        const before = await root.boundingBox();
        await root.focus();
        await page.keyboard.press('ArrowDown');
        const moved = await root.boundingBox();
        assert.ok(moved.y > before.y);
        await page.click('#full');
        assert.equal(await text(), data.full);
        await page.click('#short');
        assert.equal(await text(), data.compact);
        assert.deepEqual(await json(), data.rows);
      }
    }
    await page.selectOption('#card','0');
    await page.click('#a');
    const start = await page.locator('.root').boundingBox();
    await page.mouse.move(start.x+20,start.y+20);
    await page.mouse.down();
    await page.mouse.move(start.x+45,start.y+20);
    await page.mouse.up();
    assert.ok((await page.locator('.root').boundingBox()).x > start.x);
    assert.deepEqual(await json(), pairs[0][0].rows);
    await page.click('#full');
    assert.equal(await text(), pairs[0][0].full);
    await page.click('#short');
    await page.click('#practice');
    assert.ok(await page.isHidden('#reading'));
    assert.ok(await page.isHidden('#fragment'));
    await page.fill('#attempt', pairs[0][0].compact);
    await page.click('#quiz button.primary');
    assert.match(await page.textContent('#feedback'), /совпала/);
    await page.click('#practice');
    await page.fill('#attempt', 'и мэу');
    await page.click('#quiz button.primary');
    assert.match(await page.textContent('#feedback'), /№ 2/);
    await page.click('#import summary');
    await page.fill('#json', JSON.stringify([['на',[],[0,0]]]));
    await page.click('#load');
    assert.match(await page.textContent('#error'), /вершины/);
    assert.equal(await text(), pairs[0][0].compact);
    await page.fill('#json', JSON.stringify(extra.rows));
    await page.click('#load');
    assert.equal(await text(), extra.compact);
    const faces = ['BloomNarrow', 'FlowNarrow', 'MonoNarrow'];
    const checkFace = async face => {
      await page.evaluate(() => document.fonts.ready);
      const ready = await page.evaluate(name => {
        const labels = [...document.querySelectorAll('.speech')];
        return [...document.fonts].some(f => f.family === name && f.status === 'loaded')
          && labels.length > 2 && labels.every(el => {
            const style = getComputedStyle(el);
            return style.fontFamily.split(',')[0] === name && parseFloat(style.fontSize) >= 24
              && style.letterSpacing === 'normal' && el.childElementCount === 0
              && style.overflowWrap === 'normal' && style.wordBreak === 'normal';
          });
      }, face);
      assert.ok(ready, face + ' must be loaded and active on all labels');
      await layout();
    };
    assert.ok(await page.isDisabled('#scriptFace'));
    await page.check('#script');
    assert.equal(await page.inputValue('#scriptFace'), faces[0]);
    for (const face of faces) {
      if (face !== faces[0]) await page.selectOption('#scriptFace', face);
      await checkFace(face);
      assert.equal(await text(), extra.compact);
      assert.deepEqual(await json(), extra.rows);
      await page.click('#full');
      assert.equal(await text(), extra.full);
      await page.click('#short');
    }
    await page.uncheck('#script');
    assert.equal(await page.locator('#phrase').evaluate(e => getComputedStyle(e).fontSize), '18px');
    assert.equal(await text(), extra.compact);
    assert.deepEqual(await json(), extra.rows);
    await layout();
    // The full gallery can have wider labels than the imported sample.
    await page.check('#script');
    for (const face of faces) {
      await page.selectOption('#scriptFace', face);
      const samples = [];
      for (const [i, pair] of pairs.entries()) {
        await page.selectOption('#card', String(i));
        for (const [side, data] of pair.entries()) {
          await page.click(side ? '#b' : '#a');
          await checkFace(face);
          assert.equal(await text(), data.compact);
          assert.deepEqual(await json(), data.rows);
          samples.push(await page.textContent('#area'));
        }
      }
      report(width, face, samples);
    }
    await page.goto(url + '?card=9&quiz=1&full=1');
    assert.ok(await page.isHidden('#reading'));
    assert.ok(await page.isHidden('#fragment'));
    assert.ok(await page.isHidden('#import'));
    await page.fill('#attempt', pairs[8][0].full);
    await page.click('#quiz button.primary');
    assert.match(await page.textContent('#feedback'), /совпала/);
    // Model a missing optional file in memory. The other faces still work.
    await page.evaluate(() => {
      const flow = [...document.querySelectorAll('style')].flatMap(s => [...s.sheet.cssRules])
        .find(r => r.style?.fontFamily === 'FlowNarrow');
      flow.style.setProperty('src', 'url("MissingTypeface.ttf") format("truetype")');
    });
    await page.check('#script');
    await checkFace('BloomNarrow');
    await page.selectOption('#scriptFace', 'FlowNarrow');
    await page.waitForSelector('#fontStatus:visible');
    assert.equal(await page.locator('#phrase').evaluate(e => getComputedStyle(e).fontSize), '18px');
    assert.equal(await text(), pairs[8][0].full);
    await page.click('#lang');
    assert.equal(await text(), roman(pairs[8][0].full));
    assert.match(await page.textContent('#fontStatus'), /Latin/);
    await page.click('#lang');
    await page.selectOption('#scriptFace', 'MonoNarrow');
    await checkFace('MonoNarrow');
    assert.ok(await page.isHidden('#fontStatus'));
    assert.deepEqual(errors, []);
    console.log(width, pairs.length * 2, 'graphs, both readings, keyboard, mouse, import');
    report(width, 'Кириллица', areas);
    await page.close();
  }
} finally {
  await browser.close();
}
