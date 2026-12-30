// Compact phonetic CTC reader. Only the user's chosen draft goes into the chat.
(() => {
  'use strict';
  const {abc, n, step, bins, layers} = window.LiaAcoustic;
  const net = layers.map(([d,k,bias,scale,encoded]) => ({
    d,k,bias,scale,weights:Int8Array.from(atob(encoded), c=>c.charCodeAt(0))
  }));
  const edges=Array.from({length:bins+2},(_,i)=>780*(8400/780)**(i/(bins+1))-700);
  const filters=edges.slice(0,-2).map((lo,i)=>{
    const mid=edges[i+1], hi=edges[i+2], result=[];
    for(let j=0;j<=n/2;j++){
      const hz=16000*j/n;
      if(hz>lo && hz<hi)result.push([j,Math.min((hz-lo)/(mid-lo),(hi-hz)/(hi-mid))]);
    }
    return result;
  });
  const windowing=Float32Array.from({length:n},(_,i)=>.5-.5*Math.cos(2*Math.PI*i/(n-1)));
  const reverse=Uint16Array.from({length:n},(_,i)=>{
    let r=0;
    for(let size=n; size>1;size>>=1){r=(r<<1)|(i&1);i>>=1}
    return r;
  });
  const sin=Float32Array.from({length:n},(_,i)=>Math.sin(-2*Math.PI*i/n));
  const cos=Float32Array.from({length:n},(_,i)=>Math.cos(-2*Math.PI*i/n));

  function features(samples,frames){
    const re=new Float32Array(n), im=new Float32Array(n);
    const out=new Float32Array(frames*bins), mean=new Float64Array(bins);
    let peak=1e-8;
    for(let f=0;f<frames;f++){
      im.fill(0);
      for(let i=0;i<n;i++)re[reverse[i]]=samples[f*step+i]*windowing[i];
      for(let size=2;size<=n;size*=2){
        const half=size/2;
        for(let base=0;base<n;base+=size){
          for(let j=0;j<half;j++){
            const l=base+j,r=l+half, idx=j*n/size;
            const a=re[r]*cos[idx]-im[r]*sin[idx], b=re[r]*sin[idx]+im[r]*cos[idx];
            re[r]=re[l]-a;im[r]=im[l]-b;re[l]+=a;im[l]+=b;
          }
        }
      }
      for(let i=0;i<=n/2;i++)re[i]=re[i]*re[i]+im[i]*im[i];
      for(let i=0;i<bins;i++){
        let sum=0;
        for(const [j,gain] of filters[i])sum+=re[j]*gain;
        peak=Math.max(peak,sum);
        out[f*bins+i]=sum;
      }
    }
    for(let i=0;i<out.length;i++){
      out[i]=Math.log(out[i]/peak+1e-5);
      mean[i%bins]+=out[i]/frames;
    }
    for(let i=0;i<out.length;i++)out[i]=(out[i]-mean[i%bins])/3;
    return out;
  }

  function run(x,frames){
    let input=bins;
    for(const {d,k,bias,scale,weights} of net){
      const size=bias.length, next=new Float32Array(frames*size);
      for(let i=0;i<frames;i++)for(let o=0;o<size;o++){
        let total=0;
        for(let j=0;j<k;j++){
          const frame=i+(j-(k>>1))*d;
          if(frame<0 || frame>=frames)continue;
          const at=frame*input, start=(o*k+j)*input;
          for(let c=0;c<input;c++)total+=x[at+c]*weights[start+c];
        }
        const value=total*scale[o]+bias[o];
        next[i*size+o]=k===1?value:Math.max(0,value);
      }
      input=size;
      x=next;
    }
    return x;
  }

  function decode(samples,rate){
    if(rate!==16000 || samples.length<1600 || samples.length>16*rate)return '';
    let peak=0;
    for(const v of samples)peak=Math.max(peak,Math.abs(v));
    if(!Number.isFinite(peak)||peak<.004)return '';
    let start=0,end=samples.length;
    const floor=peak*.035;
    while(start<end && Math.abs(samples[start])<floor)start++;
    while(end>start && Math.abs(samples[end-1])<floor)end--;
    if(end-start<800)return '';
    samples=samples.subarray(Math.max(0,start-1320),end+1620);
    const frames=Math.floor((samples.length-n)/step)+1;
    const y=run(features(samples,frames),frames);
    let last=0,result='';
    for(let i=0;i<y.length;i+=abc.length){
      let best=0;
      for(let j=1;j<abc.length;j++)if(y[i+j]>y[i+best])best=j;
      if(best && best!==last)result+=abc[best];
      last=best;
    }
    return result.trim().replace(/ +/g,' ');
  }
  window.LiaDictate=Object.freeze({decode});
})();
