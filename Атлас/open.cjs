const http=require('node:http');
const {readFile}=require('node:fs/promises');
const {join,extname,basename}=require('node:path');
const types={'.html':'text/html; charset=utf-8','.css':'text/css; charset=utf-8','.js':'text/javascript; charset=utf-8','.ttf':'font/ttf'};
const allowed=new Map([['/',join(__dirname,'index.html')]]);
allowed.set('/laiu.css',join(__dirname,'..','laiu.css'));
allowed.set('/voice.js',join(__dirname,'..','voice.js'));
allowed.set('/Звучание/words.js',join(__dirname,'..','Звучание','words.js'));
for(const name of ['app.js','graph.js','data.js','standard.js','atlas.css','network.css','network.js','layout.js','render.js'])allowed.set('/'+name,join(__dirname,name));
for(const name of ['LaiuBloomNarrow-Regular','LaiuFlowNarrow-Regular','LaiuMonoNarrow-Regular']){
  const file='Письмо/'+name+'.ttf';
  allowed.set('/'+file,join(__dirname,'..',file));
}
const host='127.0.0.1', port=43819;
async function serve(req,res){
  let file;
  // Only the Atlas document accepts a query string (e.g. ?lang=en).
  try{file=allowed.get(req.url.startsWith('/?')?'/':decodeURIComponent(req.url))}catch{}
  if(!file || req.headers.host!==host+':'+req.socket.localPort || !['HEAD','GET'].includes(req.method)){
    res.writeHead(404);res.end();return;
  }
  try{
    const body=await readFile(file);
    res.writeHead(200,{'Content-Type':types[extname(file)],'Cache-Control':'no-store','X-Content-Type-Options':'nosniff',
      'Content-Security-Policy':"default-src 'none'; script-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; img-src data:; media-src data:; base-uri 'none'"});
    res.end(body);
  }catch{res.writeHead(500);res.end()}
}

function checkAtlas(localPort,timeout=5000){
  const signal=AbortSignal.timeout(timeout);
  return compareFiles(localPort,signal).catch(error=>{
    if(signal.aborted)throw Error('Карта не ответила вовремя. Повторите проверку.');
    throw error;
  });
}

async function compareFiles(localPort,signal){
  for(const [url,file] of allowed){
    const expected=await readFile(file,{signal});
    const reply=await new Promise((resolve,reject)=>{
      http.get({host,port:localPort,path:encodeURI(url),agent:false,signal},resolve).on('error',reject);
    });
    if(reply.statusCode!==200){
      reply.destroy();
      throw Error(basename(file)+' · HTTP '+reply.statusCode);
    }
    // Сравниваем на ходу. Даже без Content-Length лишний байт прерывает чтение.
    let offset=0;
    const mismatch='Встроенная карта отличается от этой папки · '+basename(file);
    for await(const part of reply){
      if(!part.equals(expected.subarray(offset,offset+part.length)))throw Error(mismatch);
      offset+=part.length;
    }
    if(offset!==expected.length)throw Error(mismatch);
  }
  return allowed.size;
}

function fail(error){
  const message={
    EADDRINUSE:'Порт '+port+' уже занят. Проверьте открытую карту командой node Атлас/open.cjs --check.',
    ECONNREFUSED:'Карта не запущена. Выполните node Атлас/open.cjs из папки проекта.'
  }[error.code];
  console.error('Laiu · '+(message||error.message));
  process.exitCode=1;
}

exports.serve=serve;
exports.checkAtlas=checkAtlas;
if(require.main===module){
  if(process.argv[2]==='--check'){
    checkAtlas(port).then(n=>console.log('Laiu · Все файлы встроенной карты совпадают с этой папкой ('+n+').'),fail);
  }else{
    http.createServer(serve).on('error',fail).listen(port,host,()=>console.log('Laiu · http://'+host+':'+port+'  (Ctrl+C to stop)'));
  }
}
