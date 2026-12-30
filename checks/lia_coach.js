// A tutor on top of the course readers. A suggestion is an alternative,
// never a rewrite of the learner's line or the speaker's intended meaning.
window.LiaCoach = (() => {
  'use strict';
  const alphabet = /^[аиоуэпбтквсмнрл]+$/u;
  const unsafe = /[\p{Cf}\p{Cs}\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]/u;
  const tense = new Set(['ло','лэ','лу']);
  const motion = new Set(['ки','ру','роки','пунат']);
  const collapse = w => w.replace(/(.)\1+/gu,'$1');
  const normal = raw => window.laiuInput(raw.normalize('NFC').trim().replace(/[\r\n\u2028\u2029]+/gu,' ')).replace(
    /‹[^›]*(?:›|$)|[\p{L}\p{M}]+|\s+/gu,
    w => w.startsWith('‹') ? w : /^\s/u.test(w) ? ' ' : w.toLowerCase());
  // One insertion, removal, substitution or adjacent transposition.
  function near(a,b) {
    if(Math.abs(a.length-b.length)>1 || a===b)return false;
    let i=0;
    while(a[i]===b[i])i++;
    if(a.length!==b.length)return a.slice(i+Number(a.length>b.length))===b.slice(i+Number(b.length>a.length));
    return a.slice(i+1)===b.slice(i+1) ||
      (a[i]===b[i+1] && a[i+1]===b[i] && a.slice(i+2)===b.slice(i+2));
  }
  function restricted(word){
    const row=window.LAIU.words[word];
    return !!row?.register || row?.group==='Бранные междометия' ||
      row?.group==='Обсценная лексика' || row?.theme==='Обсценная лексика';
  }
  function prepare(){
    const stock=window.LAIU.words, roman=window.laiuRoman;
    const known=w=>Object.hasOwn(stock,w);
    const check=window.inputCheck.prepare(stock);
    const syntax=window.inputDialogue.prepare(stock,window.inputSyntax.prepare(stock));
    const readers=['Numbers','Relations','Roles','Links','Turns'].map(n=>window['input'+n].prepare(stock));
    const parser=window.inputTalk.prepare(stock,{check,syntax,readers,
      complete:window.inputComplete.prepare(stock),compact:window.inputShort.prepare(stock)});
    const person=w=>['Местоимения','Ясные формы'].includes(stock[w]?.group);
    const verb=w=>stock[w]?.group==='Глаголы';
    const adjective=w=>stock[w]?.group==='Прилагательные';
    const noun=w=>!!window.inputNumbers.noun(stock,w);
    const gentle=w=>known(w) && !restricted(w);
    const glossary=Object.keys(stock).filter(gentle);
    function inspect(raw,previous=''){
      const notes=[],fixes=[];
      const answer={text:'',state:'invalid',expanded:'',shorter:'',notes,fixes,words:[]};
      function tell(ru,en){notes.push([ru,en]);return answer}
      if(typeof raw!=='string' || !raw.trim())return tell(
        'Начни со слова или короткой фразы.','Start with a word or a short phrase.');
      if(raw.length>4096)return tell('Раздели сообщение на части до 4096 знаков.',
        'Split your message into parts of up to 4,096 characters.');
      if(unsafe.test(raw))return tell('В тексте скрытый знак. Попробуй набрать фразу заново.',
        'There is a hidden character. Try retyping the line.');
      const text=answer.text=normal(raw);
      if(!/[\p{L}\p{N}]/u.test(text))return tell(
        'Добавь слово, чтобы я поняла смысл.','Add a word so I can follow.');
      const tokens=check(text,true);
      answer.words=Array.from(new Set(tokens.map(t=>t.word).filter(w=>w && alphabet.test(w))));
      // One message always belongs to one participant, even after a paste.
      // An incomplete quotation in Lia’s turn must not capture the reply.
      let prefix='';
      if(typeof previous==='string' && previous.trim() && previous.length+raw.length+1<=4096 &&
          !unsafe.test(previous)){
        const before=normal(previous);
        if(!check(before,true).some(t=>t.error && !t.word))prefix=before+'\n';
      }
      function read(line,offer){
        const result=parser.read(prefix+line,true,true,offer);
        if(result?.error || result?.turns?.length!==(prefix?2:1))return [];
        return result.turns.at(-1).rows;
      }
      const rows=read(text,true);
      const allGood=items=>items.length>0 && items.every(r=>r.reading==='ok');
      const one=rows.length===1 ? rows[0] : null;
      const body=one?.body || [];
      const single=answer.words[0];
      if(single && gentle(single) && (text===single || text===single+'.') && !one?.expanded &&
          (!prefix || one?.kind==='group')){
        notes.push(['«'+single+'» — '+stock[single].d+'.',
          '“'+roman(single)+'” means “'+roman(window.LAIU.en[single])+'”.']);
      }
      if(allGood(rows)){
        answer.state='ok';
        if(rows.some(r=>r.expanded))answer.expanded=rows.map(r=>r.expanded||r.text).join(' ');
        if(one?.short){
          // The core may have shortened Lia's line too. Re-read just the
          // proposed answer against the *original* spoken prompt.
          const back=read(one.short,false);
          if(back.length===1 && allGood(back) &&
              (back[0].expanded||back[0].text)===(one.expanded||one.text))answer.shorter=one.short;
        }
        if(/^(?:а )?(?:пи|би) [иэ] эм$/u.test(body.join(' ')))return tell(
          'Произнеси «ас» перед местоимением, если собеседник может спутать «меня» и «его или её».',
          'Say “as” before the pronoun if the listener might confuse “me” with “him or her”.');
        if(body[0]==='ии')return tell(
          'В «ии» две доли. Одна «и» превратит «мы» в «я».',
          'Give “ii” two beats. A single “i” changes “we” to “I”.');
        if(body[1]==='бис' && body.length===2)return tell(
          'Если уточнишь, кого или что слушаешь, мне будет проще понять.',
          'It helps to say who or what you are listening to.');
        if(one?.kind==='reply' && one.expanded && one.notes?.includes('В ответе меняются роли «я» и «ты».'))return tell(
          'Вопрос был с моей точки зрения. В ответе «и» и «а» меняются местами.',
          'The question used my point of view. In your reply “i” and “a” trade places.');
        if(body.filter(w=>w==='ли').length===1 && body.includes('ам') && body[body.indexOf('ам')-1]==='ли')
          return tell('«Ли ам» значит «не все». Это оставляет открытым вопрос, сколько именно.',
            '“Li am” means “not all”. It leaves the exact number open.');
        return answer;
      }
      const missing=tokens.filter(t=>t.error && t.word && !t.source && !/^\d+$/u.test(t.word));
      answer.state=missing.length?'unknown':rows.length && rows.every(r=>r.reading!=='outside')?'context':'outside';
      if(answer.state==='context'){
        const when=/^эмлу а (ки|ру|роки|пунат) (ло|лэ|лу)\??$/u.exec(prefix.trim());
        if(when && /^(тумлу|тумло)\.?$/u.test(text) && single!=='тум'+when[2])
          return tell('«Тумло» относится к прошлому, «тумлу» к будущему. Если хочешь изменить время, повтори действие.',
            '“Tumlo” is in the past and “tumlu” in the future. If you mean to change the tense, repeat the action.');
        const hint=rows.find(r=>r.reading==='context')?.notes?.find(s=>window.inputTalk.labels[s]);
        if(hint)return tell(hint,roman(window.inputTalk.labels[hint]));
        if(notes.length)return answer;
        return tell('Добавишь, о ком или о чём речь?','Can you say who or what you mean?');
      }

      // Suggest a single local edit in a simple clause. No changes inside
      // quotations, explicit names, embedded frames or a longer exchange.
      const simple=one && tokens.length<=32 && tokens.every((t,i)=>t.word ||
        (i===tokens.length-1 && ['.','!','?'].includes(t.raw)));
      const ws=tokens.filter(t=>t.word).map(t=>t.word);
      const end=tokens.at(-1)?.word?'':tokens.at(-1)?.raw;
      let budget=12;
      function propose(parts,ru,en){
        const candidate=parts.join(' ')+end;
        if(!simple || budget--<=0 || fixes.length>=3 || candidate===text ||
            fixes.some(f=>f.text===candidate) || prefix.length+candidate.length>4096)return;
        const after=read(candidate,false);
        if(after.length===1 && allGood(after))fixes.push({text:candidate,ru,en});
      }
      function replace(i,n,...words){
        const result=ws.slice();
        result.splice(i,n,...words);
        return result;
      }
      if(missing.length){
        const bad=missing[0], w=bad.word, i=tokens.indexOf(bad);
        if(simple && w.length<=32){
          for(let j=Math.max(i-1,0);j<=i && j+1<ws.length;j++){
            const joined=ws[j]+ws[j+1];
            if(gentle(joined))propose(replace(j,2,joined),
              'Возможно, «'+joined+'» — одно слово.','Did you mean the single word “'+roman(joined)+'”?');
          }
          if(missing.length===1){
            for(let j=1;j<w.length;j++){
              const left=w.slice(0,j), right=w.slice(j);
              if(gentle(left) && gentle(right))propose(replace(i,1,left,right),
                'Проверь границу между «'+left+'» и «'+right+'».',
                'Check the space between “'+roman(left)+'” and “'+roman(right)+'”.');
            }
            if(!fixes.length && /^[аиоуэпбтквсмнрле]+$/u.test(w)){
              const similar=glossary.filter(x=>collapse(x)===collapse(w));
              for(const x of similar)propose(replace(i,1,x),
                'Сверь долготу в «'+x+'» ('+stock[x].d+').',
                'Check the length in “'+roman(x)+'” ('+roman(window.LAIU.en[x])+').');
              if(!fixes.length && w.length>=4){
                for(const x of glossary)if(near(w,x))propose(replace(i,1,x),
                  'Может быть, «'+x+'» ('+stock[x].d+')?',
                  'Did you mean “'+roman(x)+'” ('+roman(window.LAIU.en[x])+')?');
              }
            }
          }
        }
        if(fixes.length)return tell('Проверь, какой вариант подходит по смыслу.',
          'See which version fits what you meant.');
        if(!alphabet.test(w))return tell('Имена можно заключить в ‹…›. Для слов Laiu используй буквы азбуки.',
          'Put names inside ‹…›. Use letters of the Laiu alphabet for other words.');
        return tell('Пока не узнаю «'+w.slice(0,40)+'». Объясни его через знакомые слова.',
          'I don’t recognise “'+roman(w.slice(0,40))+'” yet. Can you describe it with familiar words?');
      }

      if(simple && !ws.some(w=>['тэ','эт','на','бу'].includes(w))){
        const [p,v,x]=ws;
        if(end==='?' && stock[p]?.group!=='Вопросительные слова' && !['эм','лам','лим'].includes(ws.at(-1))){
          if(person(p) && adjective(v) && ws.length===2)propose([p,'ри',v,'эм'],
            'Связка «ри» соединяет участника с признаком, «эм» превращает фразу в вопрос.',
            '“Ri” links the subject and the quality. “Em” makes this a question.');
          else propose([...ws,'эм'],
            'Если ждёшь «да» или «нет», заверши вопрос частицей «эм».',
            'If you expect yes or no, end the question with “em”.');
        }
        if(ws.length>1 && (p==='мали' || window.inputCheck.nickname(stock,p)))propose(replace(0,1,p+','),
          'После приветствия или обращения сделай паузу и поставь запятую.',
          'Pause after a greeting or address and mark it with a comma.');
        if(person(p)){
          if(tense.has(v) && verb(x))propose(replace(1,2,x,v),
            'Поставь показатель времени сразу после действия.',
            'Put the tense marker just after the verb.');
          if(verb(v) && x==='ли' && !ws.includes('ам'))propose(replace(1,2,x,v),
            'Если отрицаешь действие, поставь «ли» перед ним.',
            'To negate the action, put “li” before it.');
          if(verb(v) && ws.length===3 && ['тумло','тумлэ','тумлу'].includes(x))
            propose([x,p,v],'Назови день в начале фразы.','Put the day first.');
          if(verb(v) && ws.length===3 && p===x && ['и','а'].includes(p))
            propose([p,v,'сии'],'Если действие направлено на себя, попробуй «сии».',
              'If the subject acts on themselves, try “sii”.');
          const at=tense.has(x)?3:2;
          const tail=ws.at(-1)==='эм'?ws.length-1:ws.length;
          if(motion.has(v) && tail===at+1 && (noun(ws[at]) || person(ws[at]))){
            propose(replace(at,0,'куа'),'Если это цель движения, добавь «куа».',
              'If this is your destination, add “kua”.');
            propose(replace(at,0,'ин'),'Если говоришь о месте, где идёшь, добавь «ин».',
              'If this is where you are walking, add “in”.');
            propose(replace(at,0,'эн'),'Если идёшь оттуда, добавь «эн».',
              'If this is where you started, add “en”.');
          }
          if(v==='му' && tail===at+2 && noun(ws[at]) && person(ws[at+1]))
            propose(replace(at+1,0,'куа'),'Перед получателем поставь «куа».','Put “kua” before the recipient.');
          if(verb(v) && tail===at+2 && noun(ws[at]) && adjective(ws[at+1]))
            propose(replace(at,2,ws[at+1],ws[at]),'Если признак описывает предмет, назови его перед предметом.',
              'If the quality describes the object, put it before the noun.');
        }
      }
      if(fixes.length)return tell('Можно попробовать так, если я верно поняла твою мысль.',
        'If I understood you correctly, try one of these readings.');
      if(tokens.some(t=>t.error && (t.word==='эт' || t.word==='тэ')))return tell(
        'Проверь «тэ … эт». Внутри нужна мысль, и каждое «эт» закрывает одну рамку.',
        'Check “te … et”. Put a thought inside. Each “et” closes one frame.');
      if(tokens.some(t=>t.error && t.close))return tell('Проверь границы имени или цитаты.',
        'Check the opening and closing marks around a name or quote.');
      return tell('Я пока не могу разобрать эту фразу целиком. Скажешь её по частям?',
        'I can’t parse this whole line yet. Could you break it into smaller parts?');
    }
    return {inspect};
  }
  return Object.freeze({prepare,restricted});
})();
