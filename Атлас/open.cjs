const http=require('node:http');
const {readFile}=require('node:fs/promises');
const {join,extname}=require('node:path');
const types={'.html':'text/html; charset=utf-8','.css':'text/css; charset=utf-8','.js':'text/javascript; charset=utf-8','.ttf':'font/ttf'};
const allowed=new Map([['/',join(__dirname,'index.html')]]);
for(const name of ['app.js','graph.js','data.js','atlas.css','network.css','network.js','layout.js','render.js'])allowed.set('/'+name,join(__dirname,name));
for(const name of ['Laiu','LaiuHand','LaiuCompact','LaiuExtended',
  'LaiuBloomNarrow-Regular','LaiuFlowNarrow-Regular','LaiuMonoNarrow-Regular']){
  const file='Письмо/'+name+'.ttf';
  allowed.set('/'+file,join(__dirname,'..',file));
}
const port=43819;
http.createServer(async(req,res)=>{
  let file;
  try{file=allowed.get(decodeURIComponent(req.url))}catch{}
  if(!file || req.headers.host!=='127.0.0.1:'+port || !['HEAD','GET'].includes(req.method)){
    res.writeHead(404);res.end();return;
  }
  try{
    const body=await readFile(file);
    res.writeHead(200,{'Content-Type':types[extname(file)],'Cache-Control':'no-store','X-Content-Type-Options':'nosniff',
      'Content-Security-Policy':"default-src 'none'; script-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; img-src data:; base-uri 'none'"});
    res.end(body);
  }catch{res.writeHead(500);res.end()}
}).listen(port,'127.0.0.1',()=>console.log('Laiu · http://127.0.0.1:'+port+'  (Ctrl+C to stop)'));
