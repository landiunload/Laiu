/* One retained edge bitmap for the overview. Labels and selection are drawn
   in CSS pixels, with no simulation or animation loop when the map is idle. */
window.atlasRenderer=function(canvas,api){
  const ctx=canvas.getContext('2d');
  const bitmap=document.createElement('canvas'),ink=bitmap.getContext('2d');
  const pi=Math.PI*2;
  const camera={x:0,y:0,k:1},target={...camera};
  let w=0,h=0,ratio=1,fit=1,scene,selected,hover='',labels=[],cache;
  let frame=0,timer=0,moving=false,gesture=null,moved=false,down=null,mini=null;
  const fingers=new Map(),scale=document.getElementById('scale');
  const hint=document.getElementById('hint');
  const here=(x,y)=>[(x-w/2)/camera.k+camera.x,(y-h/2)/camera.k+camera.y];
  const sx=x=>(x-camera.x)*camera.k+w/2,sy=y=>(y-camera.y)*camera.k+h/2;
  function refresh(){if(!frame)frame=requestAnimationFrame(draw)}
  function motion(){
    moving=true;clearTimeout(timer);
    timer=setTimeout(()=>{moving=false;refresh()},125);
    refresh();
  }
  function focus(x,y,k,instant=false){
    target.x=x;target.y=y;target.k=Math.max(fit*.45,Math.min(14,k));
    if(instant)Object.assign(camera,target);
    refresh();
  }
  function zoom(x,y,delta){
    const k=Math.max(fit*.45,Math.min(14,target.k*delta));
    focus(target.x+(x-w/2)*(1/target.k-1/k),target.y+(y-h/2)*(1/target.k-1/k),k);
    motion();
  }
  function size(){
    const width=canvas.clientWidth,height=canvas.clientHeight,density=Math.min(devicePixelRatio||1,2);
    // load() sizes the canvas before the observer's first notification.
    // Avoid clearing the canvas and rebuilding the edge cache twice.
    if(!width||!height||(width===w&&height===h&&density===ratio))return false;
    const prev=fit,wasFit=Math.abs(target.k-fit)<.0001;
    w=width;h=height;ratio=density;
    canvas.width=Math.round(w*ratio);canvas.height=Math.round(h*ratio);
    ctx.setTransform(ratio,0,0,ratio,0,0);
    if(scene){
      measure();
      if(scene.paths.length>220)buildCache();
      if(wasFit)reset(true);else focus(target.x,target.y,target.k*fit/prev,true);
    }
    return true;
  }
  function measure(){
    if(scene.radial&&scene.points.length>4){
      const factor=Math.min(2.2,Math.max(1,(w-128)/Math.max(175,h-169)));
      for(const p of scene.points){p.originalX??=p.x;p.x=p.originalX*factor}
      const xs=scene.points.map(p=>p.x);
      scene.bounds[0]=Math.min(...xs);scene.bounds[2]=Math.max(...xs);
    }
    const [x,y,a,b]=scene.bounds;
    fit=Math.max(.02,Math.min(Math.max(100,w-112)/Math.max(1,a-x),Math.max(85,h-(scene.local?169:120))/Math.max(1,b-y),scene.points.length<3?2.5:3.3));
  }
  function reset(instant=false){
    const [x,y,a,b]=scene.bounds;
    focus((x+a)/2,(y+b)/2+(scene.local?17:0)/fit,fit,instant);
  }
  function center(id,closer=true){
    const p=scene.positions.get(id);
    if(p)focus(p.x,p.y,closer?Math.max(fit*1.1,target.k,2.1):target.k);
  }
  function strokes(c,projectX,projectY,resolution,bounded){
    const sparse=scene.paths.length<180;
    c.lineCap='round';
    for(const [name,list] of scene.layers){
      const large=list.length>750;
      c.beginPath();
      for(const {a,b} of list){
        const x=projectX(a.x),y=projectY(a.y),u=projectX(b.x),v=projectY(b.y);
        if(bounded&&((x<0&&u<0)||(x>w&&u>w)||(y<0&&v<0)||(y>h&&v>h)))continue;
        c.moveTo(x,y);c.lineTo(u,v);
      }
      c.lineWidth=(sparse?1.2:large?.65:.9)*resolution;
      c.globalAlpha=sparse?.53:name==='form'?.35:name==='length'?.54:large?.077:.15;
      c.strokeStyle=api.colors[name];c.stroke();
    }
    c.globalAlpha=1;
  }
  function buildCache(){
    const [x,y,a,b]=scene.bounds;
    const k=Math.min(3,2400/Math.max(a-x+20,b-y+20));
    // A card or split view can borrow the screen without overwriting the
    // bitmap. Only overview coordinates are fixed for a given layer set.
    const resolution=Math.min(k/fit,2.5),key=scene.overviewKey;
    if(key && cache?.key===key && cache.resolution===resolution)return;
    cache={x:x-10,y:y-10,k,key,resolution};
    bitmap.width=Math.ceil((a-x+20)*k);bitmap.height=Math.ceil((b-y+20)*k);
    strokes(ink,v=>(v-cache.x)*k,v=>(v-cache.y)*k,resolution,false);
  }
  function load(next,id,refit){
    selected=id;hover='';hint.hidden=true;
    if(next!==scene){
      scene=next;scene.layers=new Map();mini=null;
      for(const path of scene.paths){
        if(!scene.layers.has(path.e.layer))scene.layers.set(path.e.layer,[]);
        scene.layers.get(path.e.layer).push(path);
      }
      // A toolbar change can alter the height before the next observer delivery.
      if(!size()&&w){
        measure();
        if(scene.paths.length>220)buildCache();
      }
      if(refit)reset(true);
    }
    refresh();
  }
  function draw(){
    frame=0;
    if(!w||!scene||!canvas.isConnected||canvas.closest('[hidden]'))return;
    let animating=false;
    for(const k of ['x','y','k']){
      const delta=target[k]-camera[k];
      if(Math.abs(delta)*(k==='k'?w/camera.k:camera.k)>.25){
        camera[k]+=delta*.34;animating=true;
      }else camera[k]=target[k];
    }
    if(animating)refresh();
    const fast=moving||animating;
    const k=camera.k,rel=k/fit;
    const percent=Math.round(rel*100)+'%';
    if(scale.textContent!==percent)scale.textContent=percent;
    ctx.clearRect(0,0,w,h);
    const active=hover||selected;
    const local=scene.local;
    const neighbours=new Set(),rays=[];
    const pivot=scene.split?null:scene.positions.get(active);
    if(pivot)for(const edge of nodes.get(active).edges){
      if(!scene.keys.has(edge.key))continue;
      neighbours.add(edge.id);
      rays.push([scene.positions.get(edge.id),edges[edge.key]]);
    }
    if(!local)for(const d of scene.disks){
      const cx=sx(d.x),cy=sy(d.y),rad=d.r*k;
      if(cx+rad<0||cy+rad<0||cx-rad>w||cy-rad>h)continue;
      ctx.fillStyle=d.color+'09';ctx.strokeStyle=d.color+'21';ctx.lineWidth=1;
      ctx.beginPath();ctx.arc(cx,cy,rad,0,pi);ctx.fill();ctx.stroke();
    }
    if(scene.paths.length>220&&cache&&(fast||rel<2.8)){
      ctx.drawImage(bitmap,sx(cache.x),sy(cache.y),bitmap.width*k/cache.k,bitmap.height*k/cache.k);
    }else strokes(ctx,sx,sy,1,true);
    if(pivot){
      const x=sx(pivot.x),y=sy(pivot.y);
      ctx.lineWidth=rays.length>65?.8:1.55;ctx.globalAlpha=rays.length>65?.24:.87;
      for(const [p,e] of rays){
        const u=sx(p.x),v=sy(p.y);
        ctx.strokeStyle=api.colors[e.layer];ctx.beginPath();ctx.moveTo(x,y);
        ctx.lineTo(u,v);ctx.stroke();
      }
      ctx.globalAlpha=1;
    }
    const candidates=[];
    for(const p of scene.points){
      const x=sx(p.x),y=sy(p.y);
      if(x<-15||x>w+15||y<-15||y>h+15)continue;
      const chosen=p.id===active||p.id===selected,neighbor=neighbours.has(p.id);
      const radius=chosen?7:Math.max(1.7,Math.min(8,(2.25+p.rank*.75)*Math.sqrt(Math.max(.58,k))))+(neighbor?1:0);
      if(chosen||neighbor){
        ctx.fillStyle=p.color+(chosen?'44':'26');ctx.beginPath();ctx.arc(x,y,radius+(chosen?7:3),0,pi);ctx.fill();
      }
      ctx.fillStyle=chosen?'#fffefa':p.color;
      ctx.beginPath();ctx.arc(x,y,radius,0,pi);ctx.fill();
      if(chosen||neighbor){
        ctx.strokeStyle=chosen?p.color:'#fffefa';ctx.lineWidth=chosen?2:1;ctx.stroke();
      }
      if(chosen||local||k>1.3||neighbor&&rel>1.5||k>.62&&p.rank>0){
        candidates.push({p,x,y,radius,priority:(chosen?100:neighbor?20:0)+p.rank});
      }
    }
    labels=[];
    // Reserve each rectangle before painting. Stable order avoids label chatter.
    function caption(text,x,y,color,priority,glyph='',face=''){
      if(y<12||y>h-9||x<0||x>w)return;
      if(!priority&&labels.length>(fast?44:90))return;
      ctx.font=(priority?'600 13px':'12px')+' "Segoe UI",sans-serif';
      let tw=ctx.measureText(text).width;
      const font=ctx.font;
      let gw=0;
      if(glyph){ctx.font='19px '+face;gw=ctx.measureText(glyph).width+8}
      const width=tw+gw+14,height=glyph?29:22;
      const a=Math.max(2,Math.min(w-width-2,x-width/2)),b=y-height/2;
      if(labels.some(r=>a<r.x+r.w+3&&a+width+3>r.x&&b<r.y+r.h+3&&b+height+3>r.y))return;
      const box={x:a,y:b,w:width,h:height};labels.push(box);
      ctx.beginPath();ctx.roundRect(a,b,width,height,6);
      ctx.fillStyle='#fffefaef';ctx.fill();
      ctx.strokeStyle=color+(priority?'a0':'44');ctx.lineWidth=1;ctx.stroke();
      ctx.textBaseline='middle';ctx.fillStyle=color;
      if(glyph)ctx.fillText(glyph,a+7,y);
      ctx.font=font;ctx.fillStyle=priority?'#163c34':color;ctx.fillText(text,a+7+gw,y);
      return box;
    }
    const font=document.getElementById('font').value;
    const ipaFont=document.documentElement.style.getPropertyValue('--ipa-font');
    candidates.sort((a,b)=>b.priority-a.priority);
    function label({p,x,y,radius,priority}){
      const n=nodes.get(p.id);
      const full=local&&scene.points.length<=24&&w>500||k>=3.4||priority>90&&!scene.pairs;
      const text=api.title(n);
      const glyph=full?n.glyph:'';
      const face=n.kind==='ipa'?ipaFont:font;
      const offset=radius+(glyph?20:16);
      const bottom=x<258?h-64:h-16;
      let pos=caption(text,x,y+offset>bottom?y-offset:y+offset,p.color,priority>=20,glyph,face);
      if(!pos&&local)pos=caption(text,x,y-offset,p.color,true);
      if(pos)pos.id=p.id;
    }
    for(const item of candidates)if(item.priority>=100)label(item);
    if(!local&&rel<2.9){
      for(const d of scene.disks){
        if(d.r*k<20)continue;
        const name=api.t(d.ru,d.english);
        const text=api.short(name);
        const pos=caption(text,sx(d.x),sy(d.y),d.color,false);
        if(pos)pos.cluster=d;
      }
    }
    for(const item of candidates)if(item.priority<100)label(item);
    if(scene.split)for(const {a,b,e} of scene.paths){
      const join=e.layer==='join';
      caption(join?'+':api.t('стык','split'),sx((a.x+b.x)/2),sy((a.y+b.y)/2),api.colors[e.layer],false);
    }
    if(scene.trace&&!fast){
      for(const {a,b,e} of scene.paths){
        const rel=scene.trace.find(s=>s.key===e.key).rel;
        const x=(sx(a.x)+sx(b.x))/2,y=(sy(a.y)+sy(b.y))/2;
        caption(api.tr(rel),x,y,api.colors[e.layer],false);
        const direction=a.x<b.x?1:-1;
        const px=sx(direction===1?b.x:a.x),py=sy(direction===1?b.y:a.y);
        ctx.save();ctx.translate(px,py);ctx.rotate(Math.atan2(py-y,px-x));
        ctx.fillStyle=api.colors[e.layer];ctx.beginPath();
        ctx.moveTo(-11,0);ctx.lineTo(-19,4);ctx.lineTo(-19,-4);ctx.closePath();ctx.fill();ctx.restore();
      }
    }else if(local&&pivot&&rays.length<=12&&!fast){
      for(const [p,e] of rays){
        const rel=e.a===active?e.rel:e.inverse;
        caption(api.tr(rel),(sx(p.x)+sx(pivot.x))/2,(sy(p.y)+sy(pivot.y))/2,api.colors[e.layer],false);
      }
    }
    mini=null;
    if(rel>1.45&&scene.points.length>24&&w>405&&h>260){
      const [x,y,a,b]=scene.bounds;
      const s=Math.min(122/(a-x||1),86/(b-y||1));
      const left=w-20-(a-x)*s,top=h-20-(b-y)*s;
      mini={left,top,s,x,y,right:w-20,bottom:h-20};
      const dx=v=>left+(v-x)*s,dy=v=>top+(v-y)*s;
      ctx.save();ctx.beginPath();ctx.roundRect(left-7,top-7,(a-x)*s+14,(b-y)*s+14,9);
      ctx.fillStyle='#fffefaf5';ctx.fill();ctx.strokeStyle='#739485';ctx.lineWidth=1;ctx.stroke();ctx.clip();
      ctx.fillStyle='#73948584';
      for(const p of scene.points)ctx.fillRect(dx(p.x),dy(p.y),1.2,1.2);
      const topLeft=here(0,0);
      ctx.strokeStyle='#145b49';ctx.strokeRect(dx(topLeft[0]),dy(topLeft[1]),w*s/k,h*s/k);
      if(pivot){ctx.fillStyle='#fff';ctx.fillRect(dx(pivot.x)-2,dy(pivot.y)-2,4,4)}
      ctx.restore();
    }
  }
  function hit(x,y,touch=false){
    if(mini&&x>=mini.left-5&&x<=mini.right+5&&y>=mini.top-5&&y<=mini.bottom+5)
      return {location:[mini.x+(x-mini.left)/mini.s,mini.y+(y-mini.top)/mini.s]};
    const tag=labels.find(r=>x>=r.x&&x<=r.x+r.w&&y>=r.y&&y<=r.y+r.h&&(r.id||r.cluster));
    if(tag)return tag;
    const [a,b]=here(x,y);
    let winner=null,best=((touch?18:10)/camera.k)**2;
    for(const p of scene.points){
      const d=(p.x-a)**2+(p.y-b)**2;
      if(d<best){best=d;winner=p}
    }
    return winner;
  }
  const pointer=e=>{const r=canvas.getBoundingClientRect();return [e.clientX-r.left,e.clientY-r.top]};
  function preview(id){
    if(hover!==id){hover=id;refresh()}
    if(!id)hint.hidden=true;
  }
  function pinch(){
    const [[x,y],[a,b]]=[...fingers.values()];
    return {x:(x+a)/2,y:(y+b)/2,d:Math.hypot(x-a,y-b)||1};
  }
  canvas.onpointerdown=e=>{
    if(e.button!==0)return;
    canvas.setPointerCapture(e.pointerId);
    const [x,y]=pointer(e);fingers.set(e.pointerId,[x,y]);
    down={x,y,cx:camera.x,cy:camera.y};moved=fingers.size>1;
    Object.assign(target,camera);preview('');canvas.style.cursor='grabbing';
    gesture=fingers.size>=2?pinch():null;
  };
  canvas.onpointermove=e=>{
    const [x,y]=pointer(e);
    if(fingers.has(e.pointerId)){
      fingers.set(e.pointerId,[x,y]);
      if(gesture&&fingers.size>=2){
        const next=pinch(),[a,b]=here(gesture.x,gesture.y);
        const k=Math.min(14,Math.max(fit*.45,camera.k*next.d/gesture.d));
        focus(a-(next.x-w/2)/k,b-(next.y-h/2)/k,k,true);
        gesture=next;motion();return;
      }
      if(down&&(moved||Math.hypot(x-down.x,y-down.y)>3)){
        moved=true;focus(down.cx-(x-down.x)/camera.k,down.cy-(y-down.y)/camera.k,camera.k,true);motion();
      }
      return;
    }
    if(e.pointerType==='touch')return;
    const item=hit(x,y),id=item?.id||'';
    canvas.style.cursor=item?'pointer':'grab';
    if(id!==hover&&id)hint.innerHTML=api.tooltip(nodes.get(id));
    preview(id);
    if(id){
      hint.hidden=false;
      hint.style.left=Math.max(4,Math.min(w-hint.offsetWidth-5,x+15))+'px';
      hint.style.top=Math.max(4,y+hint.offsetHeight+20<h?y+14:y-hint.offsetHeight-10)+'px';
    }
  };
  canvas.onpointerup=canvas.onpointercancel=canvas.onlostpointercapture=e=>{
    if(!fingers.delete(e.pointerId))return;
    gesture=null;
    if(fingers.size){
      const [x,y]=[...fingers.values()][0];down={x,y,cx:camera.x,cy:camera.y};moved=true;return;
    }
    canvas.style.cursor='grab';
    if(!moved&&down&&e.type==='pointerup'){
      const item=hit(...pointer(e),e.pointerType==='touch');
      if(item?.location)focus(...item.location,camera.k);
      else if(item?.cluster){
        const d=item.cluster;focus(d.x,d.y,.39*Math.min(w,h)/d.r);
      }else if(item?.id)api.pick(item.id);
    }
    down=null;
  };
  canvas.onpointerleave=()=>preview('');
  canvas.onwheel=e=>{
    e.preventDefault();preview('');
    zoom(...pointer(e),Math.exp(-Math.max(-.6,Math.min(.6,e.deltaY*(e.deltaMode?17:1)*.0019))));
  };
  canvas.onkeydown=e=>{
    const k=e.key;
    if(['+','=','-','0','Home','ArrowUp','ArrowDown','ArrowLeft','ArrowRight','Enter'].includes(k))e.preventDefault();
    if(k==='0'||k==='Home')reset();
    else if(k==='Enter')center(selected);
    else if(['+','=','-'].includes(k))zoom(w/2,h/2,k==='-'?.77:1.3);
    else if(k.startsWith('Arrow'))focus(target.x+((k==='ArrowRight')-(k==='ArrowLeft'))*80/target.k,target.y+((k==='ArrowDown')-(k==='ArrowUp'))*80/target.k,target.k);
  };
  new ResizeObserver(size).observe(canvas);
  document.fonts.addEventListener('loadingdone',refresh);
  return {load,refresh,reset,center,preview,zoom:delta=>zoom(w/2,h/2,delta)};
};
