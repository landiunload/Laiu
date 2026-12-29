/* Geometry is computed only on a change of focus. World positions survive filtering,
   translation and camera motion. All points are stored in graph units. */
globalThis.atlasLayout=(()=>{
  const {nodes,edges}=laiuGraph;
  const tau=Math.PI*2;
  const groups=new Map();
  const palette=['#654694','#ad4266','#007264','#45568c','#995722','#246b91','#805492','#377846','#b34f31','#91651a','#93447b','#3a6891','#13765a','#ac4052','#116c77','#56548d'];
  const extras={letter:['Звуки','Sounds','#126555'],ipa:['Имена','Names','#26578b'],image:['Образы','Imagery','#95601c'],
    field:['Смыслы','Meanings','#86500e'],affix:['Состав','Word building','#a34149'],repeat:['Письмо','Script','#166784']};
  function groupOf(n){
    const type=n.kind==='motif'?'image':n.kind;
    const topic=n.kind==='theme'?n.id.slice(1):words[n.id]?.theme;
    const key=topic?'#'+topic:type;
    if(!groups.has(key)){
      const [ru,english,color]=topic?[nodes.get(key).ru,nodes.get(key).english,palette[groups.size%palette.length]]:extras[key];
      groups.set(key,{key,ru,english,color,members:[]});
    }
    return groups.get(key);
  }
  const styles=new Map();
  for(const n of nodes.values()){
    const group=groupOf(n);
    const r=words[n.id];
    const rank=n.kind==='theme'?4:n.kind==='letter'||n.kind==='affix'?3:r?.base?0:r?2:1;
    group.members.push(n);
    styles.set(n.id,{rank,color:group.color,group});
  }
  // Place large disks first. A bounded sequence of tangent candidates avoids
  // a physics simulation and prevents one busy hub from swallowing its neighbours.
  const angles=Array.from({length:32},(_,i)=>[Math.cos(i*tau/32),Math.sin(i*tau/32)]);
  function pack(items,gap,aspect){
    const placed=[];
    const open=[];
    items.sort((a,b)=>b.r-a.r);
    for(const item of items){
      // A radius change moves all tangencies. At equal radii only the
      // newest disk adds candidates, in the same pivot and angle order.
      const same=item.r===placed.at(-1)?.r;
      if(!same)open.length=0;
      const limit=placed.length*angles.length;
      for(let slot=same?limit-angles.length:0;slot<limit;slot++)open.push(slot);
      let best=Infinity,bx=0,by=0,kept=0;
      candidates: for(const slot of open){
        const angle=angles[slot%angles.length];
        const pivot=placed[Math.floor(slot/angles.length)],d=item.r+pivot.r+gap;
        const x=pivot.x+d*angle[0],y=pivot.y+d*angle[1];
        const score=(x/aspect)**2+y*y;
        if(score<best){
          for(let j=placed.length-1;j>=0;j--){
            const p=placed[j];
            if((p.x-x)**2+(p.y-y)**2<(p.r+item.r+gap-.001)**2)continue candidates;
          }
          best=score;bx=x;by=y;
        }
        // Only a collision rules out this slot for later disks.
        open[kept++]=slot;
      }
      open.length=kept;
      item.x=bx;item.y=by;placed.push(item);
    }
    const cx=(Math.min(...items.map(p=>p.x-p.r))+Math.max(...items.map(p=>p.x+p.r)))/2;
    const cy=(Math.min(...items.map(p=>p.y-p.r))+Math.max(...items.map(p=>p.y+p.r)))/2;
    for(const p of items){p.x-=cx;p.y-=cy}
    return Math.max(...items.map(p=>Math.hypot(p.x,p.y)+p.r));
  }
  const point=(id,x,y)=>({id,x,y,...styles.get(id)});
  function ring(ids,spacing){
    const list=[];
    for(let i=0;i<ids.length;){
      const orbit=1+Math.floor(Math.sqrt(list.length/Math.PI));
      const count=Math.min(ids.length-i,6*orbit);
      for(let j=0;j<count;j++){
        const theta=tau*j/count+orbit*1.72;
        list.push(point(ids[i++],Math.cos(theta)*orbit*spacing,Math.sin(theta)*orbit*spacing));
      }
    }
    return list;
  }
  function world(){
    const disks=[];
    for(const g of groups.values()){
      const families=new Map();
      for(const n of g.members){
        let key=n.id;
        while(words[key]?.base && styles.get(words[key].base).group===g)key=words[key].base;
        if(!families.has(key))families.set(key,[]);
        if(n.id!==key)families.get(key).push(n.id);
      }
      const blocks=[];
      for(const [root,ids] of families){
        const leaf=ring(ids,29);
        blocks.push({r:Math.max(0,...leaf.map(p=>Math.hypot(p.x,p.y)))+14,points:[point(root,0,0),...leaf]});
      }
      const r=pack(blocks,5,1);
      const points=blocks.flatMap(b=>b.points.map(p=>({...p,x:p.x+b.x,y:p.y+b.y})));
      disks.push({...g,r:r+10,points});
    }
    pack(disks,12,1.35);
    const positions=new Map();
    for(const d of disks)for(const p of d.points)positions.set(p.id,{...p,x:p.x+d.x,y:p.y+d.y});
    return {positions,disks};
  }
  const base=world();
  function select(id,enabled,depth,path=[]){
    const allow=e=>enabled.has(e.layer);
    let links=edges.filter(allow);
    const visible=new Set();
    if(path.length){
      const keys=new Set(path.map(p=>p.key));
      links=links.filter(e=>keys.has(e.key));
      path.forEach(p=>visible.add(p.id));
    }else if(depth){
      visible.add(id);
      let frontier=[id];
      for(let i=0;i<depth;i++){
        const next=[];
        for(const v of frontier)for(const e of nodes.get(v).edges)
          if(allow(edges[e.key])&&!visible.has(e.id)){visible.add(e.id);next.push(e.id)}
        frontier=next;
      }
      links=links.filter(e=>visible.has(e.a)&&visible.has(e.b));
    }else for(const e of links){visible.add(e.a);visible.add(e.b)}
    let positions=new Map(),disks=[];
    if(path.length){
      path.forEach((v,i)=>positions.set(v.id,point(v.id,i*160,Math.sin(i*Math.PI/2)*55)));
    }else if(depth){
      const near=[...visible].slice(1);
      positions.set(id,point(id,0,0));
      const radius=near.length<=8?135:near.length<=22?102:54;
      const pts=near.length<=12?near.map((key,i)=>{
        const angle=i*tau/near.length-Math.PI/2;
        return point(key,Math.cos(angle)*radius,Math.sin(angle)*radius);
      }):ring(near,radius);
      for(const p of pts)positions.set(p.id,p);
    }else if(enabled.size===1&&(enabled.has('length')||enabled.has('role'))){
      // Separate each equivalence class so unrelated pairs remain distinguishable.
      const todo=new Set(visible);
      const columns=Math.ceil(Math.sqrt(links.length*1.1));
      let slot=0;
      for(const id of todo){
        const family=new Set([id]);
        for(const v of family){
          todo.delete(v);
          for(const e of nodes.get(v).edges)if(allow(edges[e.key]))family.add(e.id);
        }
        let i=0;
        for(const v of family)positions.set(v,point(v,(slot%columns)*330+(i++-(family.size-1)/2)*112,Math.floor(slot/columns)*196));
        slot++;
      }
    }else{
      for(const key of visible)positions.set(key,base.positions.get(key));
      disks=base.disks.filter(d=>d.points.some(p=>visible.has(p.id)));
    }
    const paths=links.map(e=>({e,a:positions.get(e.a),b:positions.get(e.b)}));
    const points=[...positions.values()].sort((a,b)=>b.rank-a.rank);
    const xs=points.map(p=>p.x),ys=points.map(p=>p.y);
    const bounds=points.length?[Math.min(...xs),Math.min(...ys),Math.max(...xs),Math.max(...ys)]:[0,0,0,0];
    return {positions,points,disks,paths,bounds};
  }
  function boundaries(id){
    const rows=splits.get(id);
    const root=point(id,0,0),points=[root],paths=[];
    rows.forEach(([a,b],i)=>{
      const y=(i-(rows.length-1)/2)*125;
      const first=point(a,185,y),second=point(b,330,y);
      points.push(first,second);
      paths.push({a:root,b:first,e:{layer:'boundary'}},{a:first,b:second,e:{layer:'join'}});
    });
    const maxY=(rows.length-1)*62.5;
    return {points,positions:new Map(points.map(p=>[p.id,p])),paths,bounds:[0,-maxY,330,maxY],split:true,local:true,disks:[],keys:new Set()};
  }
  return {select,styles,base,boundaries};
})();
