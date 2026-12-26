// Check the outlines Chrome actually used, not just a declared CSS family.
import assert from 'node:assert/strict';

export async function assertWriting(page, selector, name='BloomNarrow', count=null) {
  await page.locator(selector).first().waitFor({state:'visible'});
  await page.evaluate(() => document.fonts.ready);
  const cdp = await page.context().newCDPSession(page);
  try {
    await cdp.send('DOM.enable');
    await cdp.send('CSS.enable');
    const {root} = await cdp.send('DOM.getDocument');
    const {nodeId} = await cdp.send('DOM.querySelector', {nodeId:root.nodeId, selector});
    const {fonts} = await cdp.send('CSS.getPlatformFontsForNode', {nodeId});
    const custom = fonts.filter(f => f.isCustomFont);
    assert.deepEqual(custom.map(f => f.postScriptName), ['Laiu' + name + '-Regular'], selector);
    if (count !== null) assert.equal(custom[0].glyphCount, count, selector);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  } finally { await cdp.detach(); }
}

export async function checkFaces(page, selector, count=null) {
  assert.equal(await page.inputValue('#scriptFace'), 'BloomNarrow');
  for(const name of ['BloomNarrow','FlowNarrow','MonoNarrow','BloomNarrow']) {
    await page.selectOption('#scriptFace',name);
    await assertWriting(page, selector, name, count);
  }
}
