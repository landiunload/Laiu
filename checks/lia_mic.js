// Local dictation and an optional acoustic lookup of individual Laiu words.
// The lookup compares vowel/consonant spectra in sequence. Its candidates
// are suggestions for the user's draft, not confidence scores or a transcript.
(() => {
  'use strict';
  const RATE=16000, LENGTH=12, MAX_WORDS=8;
  const N=512, HOP=256, BANDS=16;
  const taper=Float32Array.from({length:N},(_,i)=>.5-.5*Math.cos(2*Math.PI*i/(N-1)));
  const cos=Float32Array.from({length:N/2},(_,i)=>Math.cos(2*Math.PI*i/N));
  const sin=Float32Array.from({length:N/2},(_,i)=>Math.sin(2*Math.PI*i/N));
  const reverse=Uint16Array.from({length:N},(_,i)=>{
    let v=0;
    for(let n=N;n>1;n>>=1){v=(v<<1)|(i&1);i>>=1}
    return v;
  });
  const edges=Uint16Array.from({length:BANDS+2},(_,i)=>
    Math.round(700*(Math.pow(1+6200/700,i/(BANDS+1))-1)*N/RATE));
  function spectrum(pcm,offset,x,y,out,p){
    for(let i=0;i<N;i++){
      const j=offset+i;
      x[reverse[i]]=(pcm[j]-.96*(j?pcm[j-1]:0))*taper[i];
    }
    y.fill(0);
    for(let size=1;size<N;size*=2){
      const step=N/(size*2);
      for(let i=0;i<N;i+=size*2){
        for(let j=0;j<size;j++){
          const a=i+j,b=a+size,k=j*step;
          const re=x[b]*cos[k]+y[b]*sin[k], im=y[b]*cos[k]-x[b]*sin[k];
          x[b]=x[a]-re;y[b]=y[a]-im;
          x[a]+=re;y[a]+=im;
        }
      }
    }
    for(let i=0;i<=edges[BANDS+1];i++)x[i]=x[i]*x[i]+y[i]*y[i];
    let peak=0;
    for(let i=0;i<BANDS;i++){
      const a=edges[i], b=edges[i+1], c=edges[i+2];
      let energy=0;
      for(let k=a+1;k<b;k++)energy+=x[k]*(k-a)/(b-a);
      for(let k=b;k<c;k++)energy+=x[k]*(c-k)/(c-b);
      out[p+i]=energy/(c-a);
      peak=Math.max(peak,out[p+i]);
    }
    // A gain change should have very little effect. Floor bins relative to
    // this frame, then centre and normalise the spectral shape.
    let mean=0, energy=.001;
    for(let i=p;i<p+BANDS;i++)mean+=out[i]=Math.log(out[i]+peak*.0002+1e-12);
    mean/=BANDS;
    for(let i=p;i<p+BANDS;i++){out[i]-=mean;energy+=out[i]*out[i]}
    const gain=1/Math.sqrt(energy);
    for(let i=p;i<p+BANDS;i++)out[i]*=gain;
  }

  function spans(pcm,split){
    if(!(pcm instanceof Float32Array)||pcm.length>RATE*(LENGTH+2)||pcm.length<N)return [];
    let peak=0;
    const power=[];
    for(let start=0;start+N<=pcm.length;start+=HOP){
      let sum=0;
      for(let i=start;i<start+N;i++)sum+=pcm[i]*pcm[i];
      power.push(sum/N);
      peak=Math.max(peak,sum/N);
    }
    if(!Number.isFinite(peak)||peak<.000004)return [];
    const sorted=power.slice().sort((a,b)=>a-b);
    const floor=sorted[Math.floor(sorted.length*.12)];
    // A close microphone may capture almost no initial or trailing quiet.
    const threshold=Math.max(peak*.0008,Math.min(peak*.04,6*floor));
    const intervals=[];
    let first=-1,last=-1,active=0;
    const emit=()=>{
      if(active>=4)intervals.push([Math.max(0,first-1),Math.min(power.length,last+2)]);
      active=0;
    };
    for(let i=0;i<power.length;i++){
      if(power[i]<threshold)continue;
      if(first<0 || (split && i-last>19)){emit();first=i}
      last=i;active++;
    }
    emit();
    return intervals;
  }

  function features(pcm,[start,end]){
    const x=new Float32Array(N), y=new Float32Array(N);
    const result=new Float32Array(Math.ceil((end-start)/2)*BANDS);
    for(let i=start,p=0;i<end;i+=2,p+=BANDS)spectrum(pcm,i*HOP,x,y,result,p);
    return result;
  }

  // Banded dynamic time warping. Penalise excessive stretching so the
  // difference between a long and a short vowel still affects the order.
  function distance(a,b,prev,next){
    const m=a.length/BANDS,n=b.length/BANDS;
    if(n>m*2.15+1||m>n*2.15+1)return Infinity;
    const band=Math.max(2,Math.ceil(n*.24));
    prev.fill(Infinity,0,n+1);
    prev[0]=0;
    for(let i=1;i<=m;i++){
      const centre=Math.round(i*n/m), from=Math.max(1,centre-band), to=Math.min(n,centre+band);
      next[from-1]=Infinity;
      for(let j=from;j<=to;j++){
        let delta=0;
        for(let k=0;k<BANDS;k++){
          const d=a[(i-1)*BANDS+k]-b[(j-1)*BANDS+k];
          delta+=d*d;
        }
        next[j]=delta+Math.min(prev[j-1],prev[j]+.09,next[j-1]+.09);
      }
      next.fill(Infinity,to+1,Math.min(n+1,to+5));
      const swap=prev;prev=next;next=swap;
    }
    return prev[n]/Math.max(m,n)+.18*Math.abs(Math.log(m/n));
  }

  const restricted=window.LiaCoach.restricted;
  function lookup(pcm,index,rough=false){
    const intervals=spans(pcm,true);
    if(!intervals.length || intervals.length>MAX_WORDS)return [];
    const prev=new Float32Array(index.size+1), next=new Float32Array(index.size+1);
    return intervals.map(bounds=>{
      const a=features(pcm,bounds);
      // Compare two modest frequency scalings too, using the same reference
      // bank. Their penalty favours the unaltered recording on near ties.
      const variants=[.90,1.10].map(rate=>{
        const start=bounds[0]*HOP, end=(bounds[1]-1)*HOP+N;
        const copy=new Float32Array(Math.floor((end-start)/rate));
        for(let i=0;i<copy.length;i++){
          const at=start+i*rate, x=Math.floor(at), f=at-x;
          copy[i]=pcm[x]*(1-f)+pcm[Math.min(x+1,end-1)]*f;
        }
        return features(copy,[0,1+Math.floor((copy.length-N)/HOP)]);
      });
      const scores=[];
      for(const [word,b] of index.words){
        if(!rough && restricted(word))continue;
        const cost=Math.min(distance(a,b,prev,next),.06+distance(variants[0],b,prev,next),
                            .06+distance(variants[1],b,prev,next));
        if(Number.isFinite(cost))scores.push({word,cost});
      }
      scores.sort((a,b)=>a.cost-b.cost);
      return scores.slice(0,5).map(x=>x.word);
    });
  }

  // Only reference features are cached, in this page's memory. A cancelled
  // build cannot populate the cache with a partial dictionary.
  let cached;
  const decoder=()=>new OfflineAudioContext(1,1,RATE);
  async function prepare(progress=()=>{},cancelled=()=>false){
    if(cached)return cached;
    const entries=Object.keys(window.LAIU.words);
    if(!entries.length)throw Error('Missing dictionary');
    const words=new Map(), ctx=decoder();
    let cursor=0,size=0,failed=false;
    async function worker(){
      while(cursor<entries.length && !cancelled() && !failed){
        const word=entries[cursor++];
        const bytes=Uint8Array.from(atob(window.laiuClips[word]),x=>x.charCodeAt(0));
        const clip=await ctx.decodeAudioData(bytes.buffer);
        if(cancelled()||failed)return;
        const samples=clip.getChannelData(0);
        const [bounds]=spans(samples,false);
        if(!bounds)throw Error('Invalid recording');
        const vector=features(samples,bounds);
        size=Math.max(size,vector.length/BANDS);
        words.set(word,vector);
        if(words.size%30===0)progress(words.size,entries.length);
      }
    }
    try{await Promise.all([worker(),worker(),worker(),worker()])}
    catch(e){failed=true;throw e}
    if(cancelled())return;
    if(words.size!==entries.length)throw Error('Incomplete dictionary');
    cached={size,words};
    return cached;
  }
  function mount(root,api){
    const tr=(ru,en)=>api.en?en:ru;
    const node=(name,text='',cls='')=>{
      const el=document.createElement(name);
      el.textContent=text;
      if(cls)el.className=cls;
      return el;
    };
    const button=(text,action,cls='')=>{
      const b=node('button',text,cls);
      b.type='button';
      b.onclick=action;
      return b;
    };
    const canDictate=typeof window.LiaDictate?.decode==='function';
    const intro=node('p',tr(
      'Звук остаётся в браузере. До 12 секунд за раз. Проверь текст перед отправкой.',
      'Audio stays in your browser. Up to 12 seconds per recording. Check the draft before sending.'),'muted');
    const hint=node('p','','muted');
    const status=node('p','','muted');
    status.setAttribute('role','status');
    const output=node('div');
    const controls=node('div','','row');
    const start=button(tr('Говорить','Speak'),begin,'primary');
    const stop=button(tr('Готово','Finish'),finish,'primary');
    const cancel=button(tr('Отмена','Cancel'),()=>reset());
    const build=button(tr('Подготовить поиск по звуку','Prepare word matching'),buildIndex,canDictate?'':'primary');
    controls.append(start,stop,build,cancel);
    root.replaceChildren(intro,controls,hint,status,output);
    root.setAttribute('translate','no');
    if(!navigator.mediaDevices?.getUserMedia || !window.MediaRecorder || !window.OfflineAudioContext){
      root.replaceChildren(node('p',tr(
        'Микрофон недоступен. Открой страницу по HTTPS в браузере с поддержкой записи. Можно продолжать с клавиатуры.',
        'Microphone unavailable. Open the HTTPS page in a browser with recording support. You can still type.'),'muted'));
      return {destroy:()=>root.replaceChildren()};
    }

    let state='idle',version=0,stream,recorder,limit,watch,wait,chunks=[],index=cached;
    function display(next,message=''){
      state=next;
      status.textContent=message;
      start.hidden=next!=='idle' || (!index && !canDictate);
      stop.hidden=next!=='record';
      cancel.hidden=next==='idle';
      build.hidden=next!=='idle' || !!index;
      hint.hidden=next!=='idle';
      hint.textContent=index?
        tr('Для поиска отдельных слов оставляй полсекунды тишины между ними. До восьми слов.',
           'For word matching, pause half a second between words. Up to eight words.'):
        tr('Поиск по звуку поможет выбрать отдельные слова из словаря Laiu.',
           'Word matching helps you choose single words from the Laiu dictionary.');
    }
    function release(){
      clearTimeout(limit);clearInterval(watch);clearTimeout(wait);
      if(recorder){
        recorder.onstop=recorder.ondataavailable=recorder.onerror=null;
        if(recorder.state!=='inactive')try{recorder.stop()}catch{}
        recorder=null;
      }
      stream?.getTracks().forEach(track=>track.stop());
      stream=null;
      chunks=[];
    }
    function reset(message=''){
      version++;
      release();
      output.replaceChildren();
      display('idle',message);
    }
    const failed=()=>reset(tr(
      'Не удалось прочитать запись. Попробуй ещё раз или набери ответ.',
      'Could not read the recording. Try again or type your reply.'));
    async function buildIndex(){
      if(state!=='idle')return;
      const id=++version;
      const label=tr('Готовлю слова','Preparing words');
      display('prepare',label);
      try{
        const result=await prepare((n,t)=>{status.textContent=label+' · '+n+' / '+t},()=>id!==version);
        if(id!==version)return;
        index=result;
        display('idle',tr('Можно говорить.','Ready to listen.'));
      }catch{
        if(id===version)reset(tr('Словарь не загрузился. Повтори или напиши ответ.',
                                'Dictionary unavailable. Retry or type your reply.'));
      }
    }
    function insert(text){
      reset();
      api.insert(text);
    }
    function present(text,groups){
      if(text){
        output.append(node('p',text?api.form(text):'','form'),
          button(tr('Вставить фразу','Insert phrase'),()=>insert(text),'primary'));
      }
      if(!groups.some(group=>group.length))return;
      output.append(node('p',tr('Похожие слова. Пропусти лишние.',
                                'Similar words. Skip any you don’t need.')));
      const choices=[];
      const put=button(tr('Добавить в черновик','Add to draft'),()=>{
        const selected=choices.map(el=>el.value).filter(Boolean);
        if(selected.length)insert(selected.join(' '));
      });
      put.disabled=true;
      for(const [i,candidates] of groups.entries()){
        const label=node('label',tr('Слово ','Word ')+(i+1)+' ');
        const select=node('select');
        // A long dictionary gloss must not set the intrinsic width of a
        // flex item. Put the control on its own line at the available width.
        label.style.minWidth='0';
        label.style.width='100%';
        select.style.display='block';
        select.style.width='100%';
        select.add(new Option(tr('Пропустить','Skip'),''));
        for(const word of candidates){
          const gloss=api.en?window.LAIU.en[word]:window.LAIU.words[word].d;
          select.add(new Option(api.form(word)+' · '+gloss,word));
        }
        choices.push(select);
        select.onchange=()=>{put.disabled=!choices.some(s=>s.value)};
        label.append(select);
        const row=node('div','','row');
        row.append(label);
        output.append(row);
      }
      output.append(put);
    }
    async function recognise(id){
      if(id!==version)return;
      const audio=new Blob(chunks,{type:recorder.mimeType});
      release();
      display('decode',tr('Сопоставляю звуки…','Matching sounds…'));
      wait=setTimeout(failed,15000);
      try{
        if(!audio.size||audio.size>4000000)throw Error('Empty or oversized audio');
        const decoded=await decoder().decodeAudioData(await audio.arrayBuffer());
        if(id!==version)return;
        const pcm=decoded.getChannelData(0);
        if(!spans(pcm,false).length){
          reset(tr('Не слышу слова. Попробуй ещё раз чуть ближе к микрофону.',
                   'No word detected. Try again a little closer to the microphone.'));
          return;
        }
        let text='';
        if(canDictate){
          try{
            const value=window.LiaDictate.decode(pcm,RATE);
            if(typeof value==='string' && value.length<=500 &&
               (api.rough || !value.split(/[^а-я]+/i).some(w=>restricted(w.toLowerCase()))))
              text=value.trim();
          }catch{} // Word lookup remains available without the continuous decoder.
        }
        const groups=index?lookup(pcm,index,api.rough):[];
        clearTimeout(wait);
        if(!text && !groups.some(group=>group.length)){
          reset(tr('Не разобрала. Попробуй по одному слову или напиши ответ.',
                   'I missed that. Try one word at a time or type your reply.'));
          return;
        }
        display('idle',tr('Проверь долготу гласных и границы слов.',
                          'Check vowel lengths and word boundaries.'));
        present(text,groups);
      }catch{if(id===version)failed()}
    }
    function finish(){
      if(state!=='record')return;
      clearTimeout(limit);clearInterval(watch);
      display('finish',tr('Завершаю запись…','Finishing recording…'));
      wait=setTimeout(failed,4000);
      try{
        recorder.stop();
        stream.getTracks().forEach(track=>track.stop());
      }catch{failed()}
    }
    async function begin(){
      if(state!=='idle')return;
      reset();
      api.stop();
      const id=++version;
      display('ask',tr('Разреши доступ к микрофону для этой записи.',
                       'Allow microphone access for this recording.'));
      wait=setTimeout(()=>reset(tr('Запрос микрофона истёк.','Microphone request timed out.')),45000);
      try{
        const source=await navigator.mediaDevices.getUserMedia({audio:{channelCount:1},video:false});
        if(id!==version){source.getTracks().forEach(track=>track.stop());return}
        clearTimeout(wait);
        stream=source;
        recorder=new MediaRecorder(stream);
        recorder.ondataavailable=e=>{if(id===version && e.data.size)chunks.push(e.data)};
        recorder.onerror=()=>{if(id===version)failed()};
        recorder.onstop=()=>recognise(id);
        recorder.start();
        const began=performance.now();
        const update=()=>{
          const left=Math.max(0,LENGTH-Math.floor((performance.now()-began)/1000));
          status.textContent=tr('Слушаю · ещё '+left+' с','Listening · '+left+' s left');
        };
        display('record');
        update();
        stop.focus();
        watch=setInterval(update,500);
        limit=setTimeout(finish,LENGTH*1000);
      }catch(e){
        if(id!==version)return;
        if(e.name==='NotAllowedError')reset(tr(
          'Нет доступа к микрофону. Можно изменить разрешение в браузере или написать ответ.',
          'Microphone access denied. Change the browser permission or type your reply.'));
        else reset(tr('Микрофон недоступен. Проверь устройство или напиши ответ.',
                      'Microphone unavailable. Check your device or type your reply.'));
      }
    }
    function leave(){if(state!=='idle')reset()}
    function hide(){if(document.hidden)leave()}
    function escape(e){if(e.key==='Escape')leave()}
    window.addEventListener('pagehide',leave);
    document.addEventListener('visibilitychange',hide);
    document.addEventListener('keydown',escape);
    display('idle');
    return {destroy(){
      reset();
      window.removeEventListener('pagehide',leave);
      document.removeEventListener('visibilitychange',hide);
      document.removeEventListener('keydown',escape);
      root.replaceChildren();
    }};
  }
  window.LiaMic=Object.freeze({mount,prepare,lookup});
})();
