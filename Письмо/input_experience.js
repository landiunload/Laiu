// An episode is one explicitly shared past event, not a belief about a
// person. This reader is local to one scene. No profile or browser storage.
window.inputExperience = (() => {
  'use strict';
  const labels = {
    "Событие из ответа":"Event from reply",
    "Что оба помнят":"What both remember",
    "Общие события до начала разговора":"Shared events before the conversation",
    "В группе подпиши обоих, например Mia → Lia. Вдвоём пиши от лица первого говорящего. По одному событию в прошедшем времени на строку.":"In a group, name both people, for example Mia → Lia. In a pair, write from the first speaker’s perspective. Use one past event per line.",
    "Только для первой сцены. Эти строки остаются в открытой вкладке.":"First scene only. These lines stay in the open tab.",
    "Пример с общим прошлым":"Shared memory example",
    "Очистить события":"Clear events",
    "Ранее вдвоём":"Shared event",
    "Подтверждение в реплике":"Confirmed in turn",
    "Сначала передать предысторию, гласных долей":"Vowel beats to state the background first",
    "Проверь предысторию. Укажи обоих собеседников и по одному прошедшему действию на строку.":"Check the background. Specify both speakers and one past action per line.",
    "Не больше 16 общих событий и 2 048 знаков.":"Use at most 16 shared events and 2,048 characters.",
    "Уточни, какое действие повторить. Назови предмет, место или всю фразу.":"Which action should happen again? Name an object, a place or the whole action.",
    "Сохраняются участники и детали события. Время задано в вопросе.":"The question keeps the participants and details of the event and supplies its own time.",
    "Роли «я» и «ты» даны со стороны того, кто сейчас спрашивает.":"The current speaker sets the meaning of “I” and “you”.",
    "Время нового действия":"Time of the new action",
    "Подсказка к событию":"Event clue"
  };
  const time=new Set(['ло','лэ','лу']);
  const actors=new Set(['и','а','ила']);
  const error='Проверь предысторию. Укажи обоих собеседников и по одному прошедшему действию на строку.';
  const clarify='Уточни, какое действие повторить. Назови предмет, место или всю фразу.';
  // Input identity is checked before any claim is compared. The return
  // value distinguishes an exact duplicate from a competing new action.
  function decision({revoked,shared,addressed,denied,linked,same,complete}) {
    if(revoked || !addressed) return 'skip';
    if(denied) return 'withdraw';
    if(shared) return !linked?'skip':same?'keep':'withdraw';
    return complete?'confirm':'skip';
  }
  function prepare(stock,{layout,check,analyse,decode,flip,topics,fullAnswer,verb,spell,strip,beats,boundary}) {
    // Limit recall to literal, affirmative events whose roles can all
    // be reconstructed. Treat a malformed candidate as a competing one.
    function past(row) {
      const w=row.body;
      if(row.reading!=='ok' || row.question || row.kind!=='statement' || !w ||
          row.end!=='.' || row.named || row.quotes || row.expanded || row.text!==spell(w)+'.' ||
          !actors.has(w[0]) || !verb(w[1]) || w[2]!=='ло') return false;
      return w.slice(3).every(x=>actors.has(x) ||
        ['Существительные','Прилагательные','Предлоги'].includes(stock[x]?.group));
    }
    function load(text,group) {
      const events=[];
      let cost=0, issue='', unbound=false;
      if(!text) return {events,cost};
      if(typeof text!=='string' || text.length>2048 || text.split('\n').filter(line=>line.trim()).length>16)
        return {events,cost,unbound:true,issue:'Не больше 16 общих событий и 2 048 знаков.'};
      for(const [i,line] of text.split('\n').entries()) {
        if(!line.trim()) continue;
        const h=group?layout.header(line):{speaker:'A',listener:'B',skip:0};
        if(!h.listener) {issue=error;unbound=true;continue;}
        const entry={speaker:h.speaker,listener:h.listener,key:'m'+(i+1)};
        const tokens=h.error || /[«»“”„"‹›]/u.test(line)?[]:check(decode(line.slice(h.skip)));
        const row=tokens.length && tokens.length<=64 && analyse(tokens,false);
        if(!row || !past(row)) {
          issue=error;
          events.push({...entry,ok:false,topics:[]});
          continue;
        }
        cost+=beats(row.text);
        events.push({...entry,ok:true,topics:topics(row),body:row.body});
      }
      return {events,cost,issue,unbound};
    }
    function samePair(event,pair) {
      return !!layout.sharedEpisode([{...event,ok:true}],pair.speaker,pair.listener);
    }
    function active(events,pair,topic) {
      // Preserve the existing return to a named turn when the clue
      // does not refer to any background event at all.
      return events.some(e=>e.key && (!topic || !e.ok || e.topics.includes(topic)) && samePair(e,pair));
    }
    // Only the proposition, without an address or courtesy, belongs
    // to the common ground. Validate the entire answer before stripping it.
    function statement(row) {
      if(!row.ws || row.named || row.quotes || row.anchor || row.reading!=='ok') return;
      const full=row.expanded?analyse(check(row.expanded),false):row;
      if(full.reading!=='ok' || full.kind!=='statement' || full.end!=='.' || full.expanded) return;
      const {prefix,suffix,body}=strip(full.ws);
      if(prefix.length && suffix.length) return;
      const claim=prefix.length || suffix.length?analyse(check(spell(body)+'.'),false):full;
      if(past(claim)) return claim;
    }
    function answerEvent(events,history,turn,pair,valid) {
      if(!events.length) return;
      const substantive=turn.rows.filter(r=>r.kind!=='greeting' && r.kind!=='courtesy');
      const row=substantive[0];
      if(!row) return;
      const ref=row.target?.[0] || turn.source;
      const prior=history[ref-1]?.turn;
      if(!prior) return;
      const pending=events.find(e=>e.question===prior || e.answer===prior);
      if(!pending) return;
      const fromAnswer=pending.answer===prior;
      const direction=layout.sharedEpisode([{...pending,ok:true}],pair.speaker,pair.listener);
      const addressed=direction===(fromAnswer?1:-1);
      const denied=substantive.some(r=>r.body?.length===1 && r.body[0]==='ли');
      const claim=valid && substantive.length===1 && statement(row);
      const body=claim && (fromAnswer?claim.body:flip(claim.body));
      const q=pending.question.rows[0], polar=q.gap==='polar';
      const linked=!!(row.target || turn.reference && !row.question);
      const same=!!(body && pending.body && spell(body)===spell(pending.body));
      const complete=polar?same:!!(body && row.target?.[1]===1 && fullAnswer(q,claim));
      const action=decision({revoked:!!pending.revoked,shared:!!pending.key,addressed,denied,linked,same,complete});
      if(action==='keep') return true;
      if(action==='withdraw') Object.assign(pending,{ok:false,revoked:true});
      if(action!=='confirm') return;
      Object.assign(pending,{body,ok:true,answer:turn,topics:topics(claim),key:(polar?'t':'a')+turn.number});
      return true;
    }
    function record(events,history,turn,pair,valid) {
      if(!pair.speaker || !pair.listener) return;
      if(answerEvent(events,history,turn,pair,valid)) return;
      for(const r of turn.rows) {
        if(r.quotes || r.memory || r.kind==='reply') continue;
        // An ordinary action can compete with the same "again?" even
        // without a past marker. It never authenticates an episode.
        const action=r.kind==='statement' || r.gap==='polar';
        if(!(action && r.body?.some(verb)) && !r.tokens.some(t=>['ло','тумло','лоло'].includes(t.word))) continue;
        const event={...pair,topics:topics(r),ok:false};
        events.push(event);
        const w=r.body;
        if(!valid || turn.rows.length!==1 || turn.reference || r.named ||
           !r.question || r.end!=='?' || !w || !r.ws) continue;
        const {prefix,suffix,body:said}=strip(r.ws);
        if(prefix.length && suffix.length) continue;
        if(r.expanded) {
          // A direct "you" has a fixed listener. Never import an
          // implicit date or other inferred material into the episode.
          const i=r.gap==='polar'?0:1;
          if(spell(w)!==spell([...said.slice(0,i),'а',...said.slice(i)])) continue;
        }
        if(r.gap==='polar' && w[2]==='ло' && w.at(-1)==='эм') {
          const claim=analyse(check(spell(w.slice(0,-1))+'.'),false);
          if(past(claim)) Object.assign(event,{question:turn,body:claim.body});
        } else if(['object','place','goal','source'].includes(r.gap) &&
                  actors.has(w[1]) && verb(w[2]) && w[3]==='ло') {
          event.question=turn;
        }
      }
    }
    function request(row,marker) {
      const {prefix,suffix,body:w,end}=strip(row.ws);
      if(end!=='?' || w.at(-1)!=='эм' || w.at(-2)!=='ролу' || !time.has(w[0]) ||
          !(w.length===3 || w.length===4 && w[1]==='ли') || row.tokens.some(t=>t.error)) return;
      // The address goes before the topic. Keep precisely one pause at
      // either edge and never fold an address into the remembered event.
      if(marker && prefix.length || marker?.at && marker.at!==2) return;
      if(marker?.at) prefix.push(...marker.marker.slice(0,marker.at).map(t=>t.word || t.raw));
      if(prefix.length && suffix.length) return;
      return {time:w[0],negative:w.length===4,prefix,suffix};
    }
    function whole(event,reverse,when,negative,{prefix,suffix}) {
      const words=reverse?flip(event.body):event.body;
      if(!words) return;
      const [actor,action,,...rest]=words;
      const body=[actor,...(negative?['ли']:[]),'ролу',action,when,...rest,'эм'];
      const expanded=spell([...prefix,...body,...suffix])+'?';
      const parsed=analyse(check(expanded),false);
      if(parsed.reading==='ok' && parsed.gap==='polar' && parsed.question && !parsed.expanded &&
          spell(parsed.body)===spell(body)) return {body,expanded};
    }
    function choose(events,pair,topic) {
      if(events.some(e=>!e.ok && e.key && samePair(e,pair))) return;
      const n=layout.sharedEpisode(events,pair.speaker,pair.listener,topic);
      if(n) return {event:events[Math.abs(n)-1],reverse:n<0};
    }
    function recover(events,pair,row,marker,issue) {
      const wanted=request(row,marker);
      if(!wanted) return;
      const picked=!issue && choose(events,pair,marker?.topic);
      if(!picked) return {reading:'context',notes:[issue || clarify],kind:'group',parts:[]};
      const {event,reverse}=picked;
      const answer=whole(event,reverse,wanted.time,wanted.negative,wanted);
      if(!answer) return {reading:'context',notes:[clarify],kind:'group',parts:[]};
      const {prefix,suffix}=wanted;
      const lead=marker?.marker || [], offset=lead.length || prefix.length;
      const parts=[];
      if(prefix.length) parts.push([prefix.length>2 || window.inputCheck.nickname(stock,prefix[0])?'Обращение':'Приветствие',0,prefix.length-2]);
      if(lead.length) parts.push(['Подсказка к событию',prefix.length,offset-2]);
      parts.push(['Время нового действия',offset,offset]);
      if(wanted.negative) parts.push(['Отрицание',offset+1,offset+1]);
      const last=lead.length+row.tokens.length-1, end=last-suffix.length;
      parts.push(['Повтор',end-2,end-2],['Вопрос',end-1,suffix.length?end-1:end]);
      if(suffix.length) parts.push([window.inputCheck.nickname(stock,suffix[1])?'Обращение':'Вежливая реплика',last-1,last-1]);
      const notes=['Сохраняются участники и детали события. Время задано в вопросе.'];
      if(reverse && event.body.some(x=>x==='и' || x==='а')) notes.push('Роли «я» и «ты» даны со стороны того, кто сейчас спрашивает.');
      return {...answer,memory:event.key,reading:'ok',kind:'question',question:true,gap:'polar',
        tokens:[...lead,...row.tokens],parts,notes};
    }
    function shorten(events,pair,row) {
      const w=row.body;
      if(row.reading!=='ok' || !row.question || row.expanded || row.gap!=='polar' ||
          !w || !actors.has(w[0])) return;
      const address=strip(row.ws);
      if(address.prefix.length && address.suffix.length) return;
      const negative=w[1]==='ли', i=negative?2:1;
      if(w[i]!=='ролу' || !time.has(w[i+2])) return;
      const tail=[w[i+2],...(negative?['ли']:[]),'ролу','эм'];
      if(!boundary.safe(tail)) return;
      // Try the empty cue and every spoken topic, charging the marker
      // and the whole cue. Exact wording must survive the reconstruction.
      const cues=['',...topics(row)].sort((a,b)=>beats(a)-beats(b)||a.length-b.length);
      for(const cue of cues) {
        const picked=choose(events,pair,cue);
        if(!picked || cue && !boundary.safe(['лэм',...cue.split(' ')])) continue;
        const {event,reverse}=picked;
        const answer=whole(event,reverse,w[i+2],negative,address);
        if(answer?.expanded!==row.text) continue;
        const clue=cue?['лэм',cue,',']:[];
        const short=spell([...address.prefix,...clue,...tail,...address.suffix])+'?';
        if(beats(short)<beats(row.text)) return {memory:event.key,short};
      }
    }
    return {load,record,active,recover,shorten};
  }
  return {labels,prepare,decision};
})();
