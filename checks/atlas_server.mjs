import assert from 'node:assert/strict';
import {once} from 'node:events';
import {readFile} from 'node:fs/promises';
import {createServer} from 'node:http';
import {checkAtlas, serve} from '../Атлас/open.cjs';

const index = await readFile(new URL('../Атлас/index.html', import.meta.url));
const seen = new Set();
let replace;
const server = createServer((req, res) => {
  seen.add(decodeURI(req.url));
  if (req.url === '/' && replace) replace(res);
  else serve(req, res);
});
server.listen(0, '127.0.0.1');
await once(server, 'listening');
try {
  const {port} = server.address();
  assert.equal(await checkAtlas(port), 16);
  assert.equal(seen.size, 16);
  assert.ok(seen.has('/laiu.css') && seen.has('/standard.js'));
  assert.ok(seen.has('/voice.js') && seen.has('/Звучание/words.js'));
  assert.deepEqual([...seen].filter(url=>url.endsWith('.ttf')).sort(),
    ['Bloom','Flow','Mono'].map(name=>'/Письмо/Laiu'+name+'Narrow-Regular.ttf'));

  const origin='http://127.0.0.1:'+port;
  for(const query of ['?history=1','?history=1&face=Compact','?lang=en','?lang=ru&history=1']){
    const response=await fetch(origin+'/'+query);
    assert.equal(response.status,200,query);
    assert.deepEqual(Buffer.from(await response.arrayBuffer()),index);
  }
  for(const url of ['/missing?lang=en','/app.js?lang=en','/laiu.css?lang=en',
    '/Письмо/Laiu.ttf','/Письмо/LaiuHand.ttf','/Письмо/LaiuCompact.ttf','/Письмо/LaiuExtended.ttf'])
    assert.equal((await fetch(origin+url)).status,404,url);

  const stale = Buffer.from(index);
  stale[stale.length - 1] ^= 1;
  replace = res => res.end(stale);
  await assert.rejects(checkAtlas(port), /index\.html/);
  replace = res => res.end(index.subarray(0, -1));
  await assert.rejects(checkAtlas(port), /index\.html/);
  replace = res => res.write(Buffer.concat([index, Buffer.of(0)]));
  await assert.rejects(checkAtlas(port), /index\.html/);
  replace = res => res.writeHead(302, {Location:'/other'}).end();
  await assert.rejects(checkAtlas(port), /302/);
  assert.ok(!seen.has('/other'));
  replace = res => res.flushHeaders();
  await assert.rejects(checkAtlas(port, 250), /не ответила вовремя/);
} finally {
  server.close();
}
