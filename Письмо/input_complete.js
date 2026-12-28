// Independent readers are optional. A failed component must never disable
// dictionary lookup or the other grammars. Links are added after parsing.
window.inputComplete = (() => {
  const labels = {
    "Бранное междометие":"Expletive",
    "Пожелание":"Wish",
    "Полный ответ":"Full reply",
    "Развёртка написанной фразы":"Expansion of the written phrase",
    "Краткая форма для речи":"Spoken alternative",
    "Гласные доли":"Vowel beats",
    "Правило охватывает несколько действий с общим временем.":"Several actions share one tense here.",
    "Одинаковое отношение относится к каждому предмету по отдельности.":"The same claim holds for each object separately.",
    "Значение зависит от контекста.":"Meaning depends on context.",
    "Слово":"Word",
    "Проверить краткость ↗":"Check spoken length ↗",
    "Несколько предложений":"Several sentences",
    "Ввести свой пример":"Try your own example",
    "Открыть упражнение":"Open exercise"
  };
  function prepare(stock) {
    const optional = init => {
      try { return init(); } catch { return undefined; }
    };
    const scope = optional(() => window.inputScope.prepare(stock));
    const meaning = optional(() => window.inputMeaning.prepare(stock));
    const nominal = optional(() => window.inputNominal.prepare(stock));
    const condition = optional(() => window.inputCondition.prepare(stock));
    const composition = optional(() => window.inputComposition.prepare(stock));
    const speech = optional(() => window.speechCodec(/* speech rules */ {}));
    const codec = optional(() => window.numberCodec(/* place words */ {}));
    function alternatives(tokens) {
      if (!speech || tokens.some(t => t.error || (!t.word && t.raw!=='.'))) return;
      const text = tokens.map(t=>t.word || t.raw).join(' ').replace(/ \.$/,'.');
      const full = speech.expand(text);
      if (full) return {full};
      const pair = speech(text) || speech.actions(text);
      if (pair) return {text, ...pair};
    }
    function parse(tokens, prior) {
      if (!tokens.length || tokens.some(t=>t.error)) return;
      const suggestion = optional(() => alternatives(tokens));
      if (prior === 'ok') {
        const response = tokens.some(t=>t.raw==='?') && optional(()=>scope?.(tokens));
        return response?.reply?.full ? {result:response,suggestion} : {suggestion};
      }
      const readers = [scope,meaning,condition,nominal?.read,composition];
      for (const read of readers) {
        if (!read) continue;
        const result = optional(()=>read(tokens));
        if (result) return {result,suggestion};
      }
      if (suggestion) {
        const words = tokens.filter(t => t.word).map(t=>t.word);
        const parts = words.map((w,i) => [({на:'Соединение',тэ:'Действия одного участника',эт:'Рамка закончена',
          лу:'Время сказуемого',лэ:'Время сказуемого',ло:'Время сказуемого'})[w] ||
          (stock[w].group==='Глаголы' ? 'Сказуемое' :
           i===0 || stock[words[i+1]]?.group==='Глаголы' ? 'Действующее лицо' : 'Прямое дополнение'),i,i]);
        const actions = (suggestion.short || words.join(' ')).includes(' тэ ');
        return {result:{parts,kind:'statement',notes:[actions
          ? 'Правило охватывает несколько действий с общим временем.'
          : 'Одинаковое отношение относится к каждому предмету по отдельности.']},suggestion};
      }
    }
    function numbers(tokens) {
      // Retain original positions even for several rank words written as one
      // block. Validate the entire input before changing a single token.
      if (!codec || !tokens.some(t=>/^[0-9]+$/.test(t.word || ''))) return;
      const text = tokens.map((t,i) => (i && t.start>tokens[i-1].end ? ' ' : '') +
        (t.word || t.raw)).join('');
      if (!optional(()=>codec.expand(text))) return;
      const source=[], spans=[];
      for (const [i,t] of tokens.entries()) {
        if (!/^[0-9]+$/.test(t.word || '')) {
          source.push(t);
          spans.push(i);
          continue;
        }
        const spoken = codec.expand(t.word);
        for (const word of spoken.split(' ')) {
          source.push({word,raw:word,source:'Атлас',start:t.start,end:t.end,notes:[]});
          spans.push(i);
        }
      }
      const result = window.inputNumbers.prepare(stock)(source) || parse(source)?.result;
      if (!result) return;
      for (const t of tokens) if (/^[0-9]+$/.test(t.word || '')) {
        delete t.error;
        t.source='Грамматика';
        t.gloss=codec.expand(t.word);
      }
      return {...result,parts:result.parts.map(([label,i,j])=>[label,spans[i],spans[j]])};
    }
    const brief = optional(()=>window.inputBrief.prepare(stock));
    function listener(tokens) {
      const phrase=tokens.map(t=>t.word || t.raw);
      const vocative=nominal?.address(phrase);
      const previous=phrase.slice(0,-1).indexOf('?');
      const start=vocative || previous+1;
      const first=phrase[start], command=first==='мо';
      const end=phrase.at(-1)==='?' ? phrase.at(-2) : phrase.at(-1);
      const open=['эмкуа','эмэн','эмбо'].includes(first) && phrase.at(-1)==='?';
      if (!command && !open && (!['эм','лам','лим'].includes(end) ||
        !(stock[first]?.group==='Глаголы' || first==='ли'))) return;
      if (previous>=0 && (!open || vocative || phrase[1]!=='а')) return;
      if (phrase.slice(start).includes(',') || phrase.slice(start,-1).some(w=>['!','?','.'].includes(w))) return;
      const at=start+(open ? (phrase[start+1]==='бу'?2:1) : 0);
      if (open && !['ролу','ли','ри','ки','ру','роки','пунат','кэ','му'].includes(phrase[at])) return;
      const filled=tokens.slice();
      filled.splice(at,0,{word:'а',raw:'а',source:'Атлас'});
      const parsed=composition?.(filled);
      if (!parsed || parsed.kind!==(previous>=0?'sequence':command?'directive':open?'open':'question')) return;
      const shift=i=>i>at ? i-1 : i;
      const parts=parsed.parts.filter(([,a])=>a!==at).map(([label,a,b])=>[label,shift(a),shift(b)]);
      phrase.splice(at,0,'а');
      return {...parsed,parts,restored:phrase.join(' ').replace(/ ([,.?!])/g,'$1')};
    }
    function withListener(tokens) {
      return optional(()=>brief?.(tokens,true)) || optional(()=>listener(tokens));
    }
    function interjection(tokens) {
      const word=tokens[0]?.word;
      const act=stock[word]?.act || (word==='кэс'?'startle':word==='вэкта'?'disaster':null);
      if (!act || tokens.length>4 || tokens[0].source!=='Атлас' || tokens.some(t=>t.error)) return;
      const marks=tokens.slice(1);
      if (marks.some((t,i)=>i && marks[i-1].end!==t.start)) return;
      const tail=marks.map(t=>t.raw).join('');
      // A rhetorical protest may look like a question but does not open a question slot.
      if (tail && !/^(?:!{1,3}|[.…])$/u.test(tail) && !(act==='protest' && /^\?!{0,2}$/u.test(tail))) return;
      return {kind:'interjection',act,register:stock[word].register || 'taboo',
        parts:[['Бранное междометие',0,0]],notes:[]};
    }
    function recognise(tokens,single=false) {
      const reaction=interjection(tokens);
      if (reaction) return reaction;
      if ((tokens.length===1 || tokens.length===2 && ['.','!'].includes(tokens[1].raw)) &&
          !tokens.some(t=>t.error) && window.inputCheck.nickname(stock,tokens[0].word))
        return {kind:'greeting',parts:[['Обращение',0,0]],notes:[]};
      const decimal=optional(()=>numbers(tokens));
      if (decimal) return decimal;
      const result=single ? withListener(tokens) : optional(()=>brief?.(tokens));
      if (!result) return;
      for (const i of result.grammar || []) {
        const t=tokens[i];
        delete t.error;
        t.source='Грамматика';
        t.gloss=result.restored;
      }
      return result;
    }
    return {parse,recognise,brief,withListener,interjection,address:nominal?.address};
  }
  return {prepare,labels};
})();
