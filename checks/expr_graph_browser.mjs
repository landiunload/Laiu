// Optional headless regression. Run from the repository root.
import {strict as assert} from 'node:assert';
import {createRequire} from 'node:module';
import {execFileSync} from 'node:child_process';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const url = pathToFileURL(resolve('Письмо/Мысль.html')).href;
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

const browser = await chromium.launch({channel:'chrome', headless:true});
try {
  for (const width of [1250, 360]) {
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
        return {overflow:document.documentElement.scrollWidth > innerWidth, overlap, obscured};
      });
      assert.deepEqual(result, {overflow:false, overlap:false, obscured:false});
    };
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
    await page.check('#script');
    await page.evaluate(() => document.fonts.ready);
    assert.ok(await page.evaluate(() => document.fonts.check('18px Laiu')));
    await layout();
    assert.equal(await text(), extra.compact);
    await page.goto(url + '?card=9&quiz=1&full=1');
    assert.ok(await page.isHidden('#reading'));
    assert.ok(await page.isHidden('#fragment'));
    assert.ok(await page.isHidden('#import'));
    await page.fill('#attempt', pairs[8][0].full);
    await page.click('#quiz button.primary');
    assert.match(await page.textContent('#feedback'), /совпала/);
    assert.deepEqual(errors, []);
    console.log(width, pairs.length * 2, 'graphs, both readings, keyboard, mouse, import');
    console.log('Card 1A', areas[0]);
    const ratios = areas.map(area => {
      const [x,y,a,b] = [...area.matchAll(/(\d+) × (\d+)/g)].flatMap(m => [Number(m[1]), Number(m[2])]);
      return x*y/(a*b);
    }).sort((a,b) => a-b);
    console.log('Graph/text rectangle ratio, min / median / max',
      [ratios[0], (ratios[9]+ratios[10])/2, ratios.at(-1)].map(n => n.toFixed(2)).join(' / '));
    await page.close();
  }
} finally {
  await browser.close();
}
