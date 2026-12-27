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

// Paint real CSS (including the contrast pass), not a canvas approximation
// of the bare font. The control has the same face, size and layout.
export async function assertTextInk(page, family) {
  const box=await page.locator('#results code').first().evaluate(async el=>{
    await document.fonts.ready;
    const panel=document.createElement('div');
    panel.id='inkProbe';
    panel.style.cssText='position:fixed;inset:0 auto auto 0;z-index:2147483647;width:330px;background:white';
    const widths=[];
    for(const plain of [false,true]) {
      const row=document.createElement('div');
      row.style.cssText='display:grid;grid-template-columns:repeat(15,22px);background:white';
      panel.append(row);
      const samples=['и ки. ии ки. а мо но. лулу и роки. мали.',...[1,2,3].flatMap(n=>
        [...'аэиоупбтквсмнрл'].map(c=>c.repeat(n)))];
      for(const [i,s] of samples.entries()){
        const c=el.cloneNode(false);
        c.removeAttribute('data-keyboard');
        c.removeAttribute('data-utterance');
        c.textContent=s;
        c.style.cssText='height:32px;line-height:32px;white-space:nowrap;color:black;text-align:center;'+
          (i?'':'grid-column:span 15;')+(plain?'text-shadow:none;-webkit-text-stroke-width:0;':'');
        row.append(c);
      }
    }
    document.body.append(panel);
    for(const el of panel.querySelectorAll('code')){
      const r=document.createRange();r.selectNodeContents(el);
      widths.push(r.getBoundingClientRect().width);
    }
    return widths;
  });
  const image=await page.locator('#inkProbe').screenshot();
  const metrics=await page.evaluate(async data=>{
    document.getElementById('inkProbe').remove();
    const png=await createImageBitmap(new Blob([Uint8Array.from(atob(data),c=>c.charCodeAt(0))],{type:'image/png'}));
    const canvas=document.createElement('canvas');
    canvas.width=png.width;canvas.height=png.height;
    const ctx=canvas.getContext('2d');ctx.drawImage(png,0,0);png.close();
    const scale=canvas.width/330;
    function mask(x,y,w){
      const {data}=ctx.getImageData(x*scale,y*scale,w*scale,32*scale);
      const values=[];
      for(let i=1;i<data.length;i+=4) values.push(255-data[i]);
      return values;
    }
    const ink=a=>a.reduce((s,n)=>s+n,0);
    const difference=(a,b)=>a.reduce((s,n,i)=>s+Math.abs(n-b[i]),0);
    const signs=Array.from({length:45},(_,i)=>mask(i%15*22,(1+Math.floor(i/15))*32,22));
    let min=Infinity;
    for(let i=0;i<45;i++) for(let j=0;j<i;j++) min=Math.min(min,difference(signs[i],signs[j]));
    return {gain:ink(mask(0,0,330))/ink(mask(0,128,330)), min:min/(255*scale*scale)};
  },image.toString('base64'));
  assert.deepEqual(box.slice(0,46),box.slice(46),family+' changed the advances');
  assert.ok(metrics.gain>1.10 && metrics.gain<1.6 && metrics.min>1, family+' '+JSON.stringify(metrics));
  return metrics;
}
