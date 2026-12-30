// A recorded phrase takes priority. For a new sentence play its recorded
// words on one audio clock, trimming only padding, never stretching a vowel.
window.LiaVoice = (() => {
  'use strict';
  let ctx,epoch=0;
  const playing=new Set(), cache=new Map();
  function stop(){
    ++epoch;
    for(const src of playing){src.onended=null;src.stop();src.disconnect()}
    playing.clear();
    window.laiuVoice?.stop();
  }
  async function clip(key){
    if(cache.has(key))return cache.get(key);
    const raw=window.laiuClips[key];
    const bytes=Uint8Array.from(atob(raw),c=>c.charCodeAt(0));
    const buffer=await ctx.decodeAudioData(bytes.buffer);
    const channel=buffer.getChannelData(0);
    let start=0,end=channel.length;
    while(start<end && Math.abs(channel[start])<.003)start++;
    while(end>start && Math.abs(channel[end-1])<.003)end--;
    const from=Math.max(0,start/buffer.sampleRate-.027);
    const to=Math.min(buffer.duration,end/buffer.sampleRate+.037);
    const item={buffer,from,length:to-from};
    if(cache.size>=80)cache.delete(cache.keys().next().value);
    cache.set(key,item);
    return item;
  }
  function parts(line){
    const chunks=[];
    const append=(key,pause)=>chunks.push({key,pause});
    const has=key=>Object.hasOwn(window.laiuClips,key);
    if(has(line))return [{key:line,pause:0}];
    if(!/^[аэиоупбтквсмнрл ,.!?]+$/u.test(line))return [];
    for(const phrase of line.match(/[^.?!]+[.?!]?/gu)||[]){
      const trimmed=phrase.trim();
      if(has(trimmed)){append(trimmed,.19);continue}
      for(const token of trimmed.split(/ +/)){
        const key=token.replace(/[.,!?]+$/u,'');
        if(!has(key))return [];
        append(key,/[.?!]$/u.test(token) ? .22 : token.endsWith(',') ? .13 : .028);
      }
    }
    return chunks.length<=78?chunks:[];
  }
  async function play(line,finished){
    stop();
    const id=epoch;
    try{
      const list=parts(line);
      if(!list.length)throw Error('Missing audio');
      ctx??=new AudioContext();
      if(ctx.state!=='running')await ctx.resume();
      const buffers=await Promise.all(list.map(p=>clip(p.key)));
      if(id!==epoch)return;
      let at=ctx.currentTime+.02;
      for(const [i,{buffer,from,length}] of buffers.entries()){
        const src=ctx.createBufferSource();
        src.buffer=buffer;
        src.connect(ctx.destination);
        playing.add(src);
        src.onended=()=>{
          playing.delete(src);
          src.disconnect();
          if(!playing.size && id===epoch)finished(true);
        };
        src.start(at,from,length);
        at+=length+list[i].pause;
      }
    }catch{
      if(id===epoch){stop();finished(false)}
    }
  }
  window.addEventListener('pagehide',()=>{
    stop();cache.clear();
    if(ctx){ctx.close().catch(()=>{});ctx=null}
  });
  return {play,stop,parts};
})();