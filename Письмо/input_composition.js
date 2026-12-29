// Compose clauses with the same word spans used by the lexical checker.
// A rule succeeds only after consuming its entire constituent. No dictionary
// lookup, by itself, is evidence of a well-formed sentence.
window.inputComposition = (() => {
  'use strict';
  const labels = {
    "Объект действия":"Patient",
    "На чём сосредотачиваются":"Focus of attention",
    "От чего отличают":"What it is distinguished from",
    "Дополнение к сказанному":"Addition to a previous statement",
    "Действие нужно уточнить по предыдущей реплике.":"The action must be recovered from the previous turn.",
    "Группа сравнения":"Comparison phrase",
    "Ответ о времени":"Time clause",
    "Каждый вопрос разбирается отдельно.":"Each question is read separately.",
    "Другой участник":"Co-subject",
    "Другой исполнитель":"Induced actor",
    "Группа предметов":"Object group",
    "Пример":"Example",
    "Число зависимых действий":"Dependent action count",
    "Желание относится к названному предложению.":"The wish refers to the preceding proposal.",
    "Действующее лицо":"Actor",
    "Названный предмет":"Named item",
    "Внешний вопрос":"Outer question",
    "Внутренний вопрос":"Embedded question",
    "Указатель вопроса":"Question focus",
    "Обращение":"Address",
    "Слова ответа":"Reply",
    "Участник из предыдущей части":"Subject from the preceding clause",
    "Источник сообщения":"Information source",
    "Условие":"Condition",
    "Нереальное условие":"Counterfactual condition",
    "Причина":"Reason",
    "Цель":"Purpose",
    "Уступка":"Concession",
    "Одновременные события":"Time relation",
    "Предшествующее событие":"Earlier event",
    "Противопоставление":"Contrast",
    "Действия одного участника":"Actions of one participant",
    "Только эта группа":"Only this constituent",
    "Степень сравнения":"Degree of comparison",
    "С чем сравнивают":"Comparison reference",
    "Степень признака":"Intensity",
    "Признак":"Property",
    "Количество повторений":"Repetition count",
    "Снова":"Again",
    "Продолжение":"Continuation",
    "Отрицается возможность":"Possibility denied",
    "Возможность события":"Event possibility",
    "Отрицание действия":"Predicate negation",
    "Два отрицания снимают друг друга.":"Two negations cancel each other.",
    "Начало или конец":"Start or end",
    "Указание на результат":"Result marker",
    "Пассив":"Passive",
    "Исполнитель":"Agent",
    "Побуждение":"Directive",
    "Сказуемое":"Predicate",
    "Зависимое действие":"Dependent action",
    "Время сказуемого":"Predicate tense",
    "Действие наследует время рамки.":"The action inherits the tense of its frame.",
    "Участник опущен и совпадает с действующим лицом предыдущей части.":"The omitted subject is the actor of the preceding clause.",
    "Действие относится к получателю сообщения.":"The recipient of the message performs the action.",
    "Общее дополнение":"Shared object",
    "Прямое дополнение":"Direct object",
    "Метка дополнения":"Object marker",
    "Получатель":"Recipient",
    "Источник":"Source",
    "От чего зависит":"Depends on",
    "Замена":"Replacement",
    "К чему подключают":"Connection target",
    "Направление":"Destination",
    "Место":"Location",
    "Ориентир":"Landmark",
    "Обстоятельство":"Adverbial",
    "О чём речь":"Topic",
    "Время события":"Event time",
    "Содержание":"Content",
    "Описание имени":"Noun modifier",
    "Ссылка на имя":"Reference to a noun",
    "Рамка закончена":"End of frame",
    "Последняя рамка содержания закрывается в конце реплики.":"The final content frame closes at the end of the utterance.",
    "Соединение":"Conjunction",
    "Хотя бы один вариант":"At least one option",
    "Ровно один вариант":"Exactly one option",
    "Словарная форма":"Dictionary entry",
    "Здесь показано одно слово. Его роль в предложении зависит от соседних слов.":"This is a single word. Its role in a sentence depends on the surrounding words.",
    "Восстанавливается связка «ри».":"Restore the copula “ri”.",
    "Восстанавливается союз «на».":"Restore the conjunction “na”.",
    "Короткое обстоятельство":"Short adverbial",
    "Две формы называют один и тот же предмет восприятия.":"Both clauses refer to the same perceived object.",
    "Порядок событий определяется каждым глаголом отдельно.":"Each verb carries its own tense.",
    "Указатель источника":"Source marker",
    "Именная группа":"Noun phrase",
    "Группа с предлогом":"Prepositional phrase",
    "Чтение числа":"Number in words",
    "Условие чтения":"Reading condition",
    "Общее время не задаёт точной одновременности.":"A shared tense does not force exact simultaneity."
  };
  const set = text => new Set(text.split(' '));
  const conjunction = {на:'Соединение', эу:'Хотя бы один вариант', эла:'Ровно один вариант'};
  const links = {им:'Условие', ним:'Нереальное условие', риа:'Причина', каи:'Цель', эни:'Уступка',
                 луа:'Одновременные события', оту:'Предшествующее событие', эна:'Противопоставление'};
  const moments = {лоло:'ло', лэлэ:'лэ', лулу:'лу'};
  const time = set('ло лэ лу'), question = set('эм лам лим'), motion = set('ки ру роки пунат');
  const modals = set('ми мэру лип тал тил');
  const thoughts = set('та мит ра тим ро нэм мэу ми мэло рис тэпо мэти мэрис мэво тэмис пэсон');
  const simple = set('но ки ру роки вэри нэпо буван витус нэсу киран вукон викис нобэр норэс нэлис бакэр пунат мэпэн ровун налут вэпук лавок нумок вэми микапо мупор');
  const needsObject = set('сум му кэ бис вэл тун пум рувэ лэром пунар рупан вэма мэла мэба мопэр кунус попут нэрэ кусил мэпу рибапо мэрис бивос пубарэ кэнис кэрот каман рэтан нэрук мэво сэкур тусэ корус рулак ронат субоми миполу супир вэпис килот кобон нэлэр мэки кубир мэбиру рэбат руком посэко вэпо нэкути помэ пэсон рупэс лирок кулэр тикот лувату рэкону лорик соват нувапо кубэна паку вэкато вилэс суколэ бусэр тэсэр тувори');
  const requiredTarget = {
    рупэс:['куа','Замена',2], лирок:['куа','К чему подключают',2],
    тикот:['эн','От чего отличают',1], микапо:['куа','На чём сосредотачиваются',2],
    мупор:['лэм','О чём речь',3]
  };
  // A shipment has a route, but it does not license a chain of motion verbs.
  const takesRoute = v => motion.has(v) || v==='бусэр';
  const transfer = set('кэ му мит мэба бэрэ бипун бэкис бэран мэкэс тэлон тавэр лэку минок мукос мэтэл рибапо');
  const comparison = set('ув ов нал');
  const quantity = set('ам иам нэ мэви');
  const scopeRoles = {'Глагол':'Сказуемое','Время':'Время сказуемого','Результат':'Указание на результат',
    'Повтор':'Снова','Перед объектом':'Метка дополнения','О ком речь':'Действующее лицо'};
  const locative = set('боу ниу ину эну тоу воу');
  const spatial = set('ин ба бо ни лав нэн бэпул сапэр синэс');
  const limit = 192;

  function prepare(stock) {
    const nominal = window.inputNominal.prepare(stock);
    const reporting = set('мит тули би бис');
    let scope;
    try { scope=window.inputScope?.prepare(stock); } catch { /* Other clauses stay available. */ }
    const group = w => stock[w]?.group;
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(group(w));
    const adjective = w => group(w) === 'Прилагательные' || stock[w]?.op === 'долгота';
    const verb = w => group(w) === 'Глаголы';
    const deictic = set('то том во вом');
    const predicateStart = w => verb(w) || ['мо','сэ','ли','тиа','нэо','ролу'].includes(w) ||
      stock[w]?.op === '-вэ' || group(w) === 'Числительные';
    const noun = w => group(w) === 'Существительные' ||
      ['-ур','-ас','-ив','-ум','-ри','-эвэ','-ал','-ам'].includes(stock[w]?.op) ||
      ['савак','тусар','пэкат'].includes(w);
    const cls = word => stock[word]?.alias || word;
    const numeric = w => group(w) === 'Числительные' && !['ит','тэл'].includes(w);
    const at = (table,key) => Object.hasOwn(table,key) && table[key];

    return tokens => {
      if (!tokens.length || tokens.length > limit || tokens.some(t => t.error)) return null;
      const words = tokens.map(t => t.word || t.raw);
      if (tokens.some((t,i) => t.word ? t.source !== 'Атлас' &&
          !(t.source==='Грамматика' && window.inputCheck.nickname(stock,t.word)) :
          !t.quote && !(t.raw===':' && tokens[i+1]?.quote) && !/^[,.!?]$/.test(t.raw))) return null;
      const parts = [], notes = new Set(), owners = [];
      const fail = Symbol();
      const require = ok => {if (!ok) throw fail;};
      let pos = 0, depth = 0;
      const peek = (n=0) => words[pos+n];
      function label(name, start, end) {
        require(end >= start && end < words.length);
        parts.push([name,start,end]);
      }
      function take(name, size=1) {
        const w = peek();
        label(name,pos,pos+size-1);
        pos += size;
        return w;
      }
      function eat(w, name) {
        if (peek() !== w) return false;
        take(name);
        return true;
      }
      function nested(fn) {
        require(++depth <= 16);
        const value = fn();
        --depth;
        return value;
      }
      function negative(name) {
        let n = 0;
        while (peek() === 'ли') {take(name); n++;}
        if (n > 1) notes.add('Два отрицания снимают друг друга.');
        return n % 2;
      }
      function restrict(ctx) {
        if (eat('бу','Только эта группа')) require(++ctx.focus === 1);
      }
      function reference() {
        let level = 1;
        take('Ссылка на имя');
        if (numeric(peek())) {
          const start = pos;
          while (numeric(peek())) ++pos;
          level = Number(window.inputNumbers.integer(words.slice(start,pos))?.digits);
          label('Ссылка на имя',start,pos-1);
        }
        require(level >= 1 && level <= owners.length);
        const owner = owners[owners.length-level];
        owner.refs++;
        label('Ориентир',owner.start,owner.end);
        return owner.head;
      }
      // A nominal constituent must be consumed completely by the noun grammar.
      // Never cross a verb, preposition, clause boundary or independent subject.
      function argument(role, allowDescription=true) {
        const start = pos;
        if (peek()==='тэр') return reference();
        if (person(peek()) || deictic.has(peek()) && !noun(peek(1)) && !adjective(peek(1)))
          return take(role);
        // Keep ownership, coordinated adjectives and pointed groups together.
        // The noun grammar itself decides which prefixes are complete.
        let end=pos;
        while (end<words.length && end-pos<50 && !['.',',','?','!'].includes(words[end])) end++;
        let item;
        while (end>pos && !(item=nominal.group(words,pos,end))) --end;
        require(item);
        label(role,start,end-1);
        if (end > start+1) parts.push(...item.parts);
        for (const note of item.notes) notes.add(note);
        pos=end;
        if (allowDescription && (peek()==='тэр' || peek()==='тэ' && words.slice(pos+1).includes('тэр'))) {
          const frame = eat('тэ','Описание имени');
          const binder={head:item.head,start,end:end-1,refs:0};
          owners.push(binder);
          nested(()=>clause({relative:true}));
          require(binder.refs);
          owners.pop();
          if (frame) require(eat('эт','Рамка закончена'));
          else require(!peek() || ['.','!','?'].includes(peek()));
        }
        return item.head;
      }
      function repetitions(dependent) {
        let i=pos;
        while (numeric(words[i])) ++i;
        if (stock[words[i]]?.op!=='-вэ') return;
        require(window.inputNumbers.integer([...words.slice(pos,i),stock[words[i]].base]));
        take(dependent?'Число зависимых действий':'Количество повторений',i-pos+1);
      }
      function feature() {
        if (['ааму','виу','ооу','иииу','мии','вио'].includes(peek())) take('Степень признака');
        const cmp = comparison.has(peek()) && take('Степень сравнения');
        require(adjective(peek()));
        const adj=take('Признак');
        if (cmp==='нал' || (cmp && eat('эн','С чем сравнивают')) ||
            (stock[adj].op==='долгота' && eat('ин','С чем сравнивают')))
          argument('С чем сравнивают',false);
      }
      function adjuncts(action, ctx) {
        let rank=action.adjunctRank||0;
        while (pos<words.length) {
          const w=peek();
          let order,role;
          if (w==='эн' && (takesRoute(action.verb) || transfer.has(action.verb) || ['варэ','пи','би','бис'].includes(action.verb)))
            [order,role]=[1,'Источник'];
          else if (w==='куа' && action.verb==='мэпу') [order,role]=[2,'Направление'];
          else if (w==='куа' && (takesRoute(action.verb) || transfer.has(action.verb)))
            [order,role]=[2,takesRoute(action.verb)?'Направление':'Получатель'];
          else if (w==='лэм' && ['мит','бипун','тэнус','мэба','бэран'].includes(action.verb))
            [order,role]=[3,'О чём речь'];
          else if (spatial.has(w)) [order,role]=[5,'Место'];
          else if (['лан','лэмэ','кувис','лупу','нуку','лэсик','лэсан'].includes(w)) [order,role]=[4,'Обстоятельство'];
          else if (w==='рэв'||w==='лурос') [order,role]=[6,'Время события'];
          else if (['луви','вилу'].includes(w)) [order,role]=[6,'Обстоятельство'];
          else if (locative.has(w)) [order,role]=[5,'Место'];
          else if (at(moments,w) || ['аруу','нуу','катии','нэлу','локу','лэпэс','мэс'].includes(w))
            [order,role]=[7,'Время события'];
          else if (['ааму','виу','ооу','иииу','мии','вио'].includes(w) &&
                   (stock[peek(1)]?.op==='-у' || peek(1)==='сиу')) {
            require(rank<4);
            take('Степень признака');
            continue;
          }
          else if (stock[w]?.op==='-у' || group(w)==='Другие наречия' && !['бэбон','ролу','наау','пору','лэпо'].includes(w))
            [order,role]=[4,'Обстоятельство'];
          else break;
          require(rank<order && !(rank>=3 && w==='куа'));
          require(ctx.open!=='эмбо' || role!=='Место');
          action.adjunctRank=rank=order;
          take(role);
          if (group(w)==='Предлоги') {
            const target=argument('Ориентир');
            if (role==='Получатель') action.recipient=target;
            if (w==='ин') action.inside=target;
            if (w==='синэс') require(!person(target));
            if (action.verb==='мэпу' && w==='куа') require(!person(target));
            if (w==='эн' && ['пи','би','бис'].includes(action.verb)) require(!person(target));
            if (w==='лэсик') {
              require(eat('на','Соединение'));
              argument('Ориентир');
            }
          }
          if (role==='Обстоятельство' && order===4) {
            while (peek()==='на' && (stock[peek(1)]?.op==='-у' || peek(1)==='сиу')) {
              take('Соединение');
              take('Обстоятельство');
            }
          }
          if (at(moments,w)) {
            require(!action.time || action.time===moments[w]);
            action.time=moments[w];
          }
          restrict(ctx);
        }
      }

      function frame(ctx, dependent=false, command=false, sharedObject=null) {
        require(ctx.open!=='эмас' || dependent);
        take(dependent?'Действия одного участника':'Содержание');
        const owner=command ? ctx.action.recipient : ctx.who;
        const child=nested(()=>sequence({inherit:dependent || command ? owner : null,
          locked:dependent, inFrame:true, command, shared:dependent, sharedObject}));
        if (dependent && time.has(peek())) {
          take('Время сказуемого');
          notes.add('Общее время не задаёт точной одновременности.');
        }
        if (command) notes.add('Действие относится к получателю сообщения.');
        if (question.has(peek())) take('Внутренний вопрос');
        if (!eat('эт','Рамка закончена')) {
          require(!peek() || peek()==='.');
          notes.add('Последняя рамка содержания закрывается в конце реплики.');
        }
        if (dependent && ctx.action.time && !child.action.time)
          notes.add('Действие наследует время рамки.');
      }
      function finishObject(ctx, action) {
        const name = action.verb;
        const marked=eat('ас','Метка дополнения');
        const start=pos;
        if (peek()==='сии'||peek()==='наа') {
          require(['мил','пи','би','бис','ко','та'].includes(name));
          if (peek()==='наа') require(['ии','аа','ила','инэ','уу','оо','ээ'].includes(cls(ctx.who)) ||
                                      stock[ctx.who]?.op==='-ам');
          action.object=take('Прямое дополнение');
        } else if (person(peek()) || noun(peek()) || adjective(peek()) || numeric(peek()) ||
                   deictic.has(peek()) || peek()==='тэр' || ['ит','морэ','лэпо'].includes(peek())) {
          require(!quantity.has(peek()));
          action.object=argument('Прямое дополнение');
          require(!(['и','а'].includes(ctx.who) && action.object===ctx.who));
          require(!(person(action.object) && ['ко','ву','нум','му','кэ','сум'].includes(name)));
          if (['му','кэ'].includes(name)) {
            while (peek()==='на' && noun(peek(1)) && !predicateStart(peek(2))) {
              take('Соединение');
              argument('Прямое дополнение');
            }
          }
        }
        if (pos===start) {
          require(!marked);
          if (needsObject.has(name) && ctx.open!=='эмас') {
            // Sharing a subject does not license a missing object. Only a
            // coordinated action frame can supply that object after эт.
            require(ctx.sharedObject);
            ctx.sharedObject.required=true;
          }
        }
        if (action.object) {
          if (ctx.sharedObject) ctx.sharedObject.explicit=true;
          require(ctx.open!=='эмас');
          restrict(ctx);
        }
        // Only a distinct final recipient after an unmodified noun. The seam
        // is tested against every entry, including words with lexical-only use.
        if (['му','мит'].includes(name) && pos===start+1 && noun(action.object) &&
            person(peek()) && cls(ctx.who)!==cls(peek()) && !marked &&
            (!peek(1) || ['эм','.','?'].includes(peek(1))) &&
            window.shortSeams.prepare(stock).goal(action.object,peek())) {
          action.recipient=take('Получатель');
        }
      }
      function predicate(ctx, dependent=false) {
        if ((dependent || ctx.omitted) && quantified(ctx,dependent)) return ctx;
        const directive=eat('мо','Побуждение');
        if (ctx.command) require(directive);
        if (directive && !ctx.command) require(['а','аа','ааа','ии','ила'].includes(cls(ctx.who)));
        const neg=negative('Отрицание действия');
        repetitions(dependent);
        eat('ролу','Снова');
        const passive=eat('сэ','Пассив');
        if (peek()==='тиа'||peek()==='нэо') take('Начало или конец');
        require(verb(peek()));
        const v=take(dependent?'Зависимое действие':'Сказуемое');
        const tense=time.has(peek()) ? take('Время сказуемого') : null;
        require(!(directive && tense==='ло'));
        const ongoing=eat(v,'Продолжение');
        if (!ongoing) eat('ка','Указание на результат');
        const action={verb:v,time:tense,negative:neg,passive,directive};
        ctx.action=action;
        restrict(ctx);
        if (passive) {
          require(!simple.has(v) && !modals.has(v) && v!=='ри');
          if (ctx.subjectPart) ctx.subjectPart[0]='Объект действия';
          if (eat('рэн','Исполнитель')) {
            action.agent=argument('Исполнитель');
            require(!['и','а'].includes(cls(ctx.who)) || cls(ctx.who)!==cls(action.agent));
          }
        } else if (v==='мут') {
          require(!dependent);
          const actor=peek()==='наа' || peek()==='сии' ? take('Другой исполнитель') : argument('Другой исполнитель');
          if (actor==='наа') require(['ии','аа','ила','инэ','уу','оо','ээ'].includes(cls(ctx.who)) ||
                                      stock[ctx.who]?.op==='-ам');
          if (['а','и'].includes(cls(ctx.who))) require(cls(ctx.who)!==cls(actor));
          const inner=nested(()=>predicate({focus:0,who:actor,inFrame:ctx.inFrame},true));
          require(!inner.action.directive);
          if (tense && !inner.action.time) notes.add('Действие наследует время рамки.');
        } else if (v==='сум' && peek()==='тэ') {
          take('Группа предметов');
          action.object=argument('Прямое дополнение');
          require(peek()==='на');
          while (eat('на','Соединение')) argument('Прямое дополнение');
          require(eat('эт','Рамка закончена'));
          restrict(ctx);
        } else if (v==='ри') {
          if (eat('нилом','Обстоятельство')) { /* The person's state is complete. */ }
          else if (locative.has(peek())) take('Место');
          else if (adjective(peek()) && !noun(peek(1)) || comparison.has(peek()) ||
                   ['ааму','ооу','иииу','мии','вио'].includes(peek())) feature();
          else if (noun(peek()) || person(peek()) || adjective(peek()) || deictic.has(peek()) ||
                   numeric(peek())) action.object=argument('Именная группа');
          else require(spatial.has(peek()) || ctx.open==='эмбо');
        } else if (reporting.has(v) && (tokens[pos]?.quote || tokens[pos+1]?.quote ||
                   v==='мит' && peek()==='куа' && tokens.slice(pos).some(t=>t.quote))) {
          if (v==='мит' && peek()==='куа') adjuncts(action,ctx);
          require(ctx.open!=='эмас');
          action.quoted=true;
          const framed=eat('тэ','Содержание');
          if (!framed) eat(':','Границы цитаты');
          require(tokens[pos]?.quote);
          take('Дословная цитата');
          if (framed && !eat('эт','Рамка закончена')) {
            require(!peek() || peek()==='.');
            notes.add('Последняя рамка содержания закрывается в конце реплики.');
          }
        } else if (v==='лавок') {
          require(eat('эн','От чего зависит'));
          if (peek()==='тэ') frame(ctx);
          else argument('Ориентир');
          action.adjunctRank=1;
        } else if (v==='тэбун' || v==='тэмис' && peek()!=='тэ') {
          require(eat('лэм','О чём речь'));
          if (v==='тэбун' && peek()==='тэ') frame(ctx);
          else argument('Ориентир');
          action.adjunctRank=3;
        } else if (peek()==='тэ' && (thoughts.has(v) || modals.has(v))) {
          // Initial нэ can quantify the explicit subject, even though it also names zero.
          const implicit = predicateStart(peek(1)) && peek(1)!=='ли' && !quantity.has(peek(1)) ||
            peek(1)==='ли' && verb(peek(2));
          require(!implicit || modals.has(v) || v==='мэу');
          if (!['ми','мэу'].includes(v) && modals.has(v)) require(implicit);
          frame(ctx,implicit);
        } else if ((modals.has(v) || v==='мэу') && predicateStart(peek())) {
          require(!dependent);
          const inner={...ctx,subjectPart:null,proposal:false};
          nested(()=>predicate(inner,true));
          if (tense && !inner.action.time) notes.add('Действие наследует время рамки.');
        } else if (modals.has(v) && v!=='ми') {
          require(ctx.reply && ['тал','тил','лип'].includes(v));
        } else if (!simple.has(v)) {
          finishObject(ctx,action);
          if (v==='ми' && !action.object) {
            require(ctx.proposal && ctx.who==='а' && !neg && !tense && !ongoing && (!peek() || peek()==='.'));
            notes.add('Желание относится к названному предложению.');
          }
        }
        // A required relation survives the passive. Its landmark can
        // never fill the direct object, even when both are nouns.
        const relation=at(requiredTarget,v);
        if (relation) {
          const [marker,role,rank]=relation;
          require(eat(marker,role));
          argument('Ориентир');
          action.adjunctRank=rank;
          restrict(ctx);
        }
        const beforeLinks=pos;
        adjuncts(action,ctx);
        // The container belongs to this action even when the object is the passive subject.
        if (v==='кубир') require(action.inside);
        if (ctx.open==='эмкуа' || ctx.open==='эмэн') {
          const marker=ctx.open==='эмкуа' ? 'куа' : 'эн';
          require(takesRoute(v)||transfer.has(v)||v==='мэпу' && marker==='куа');
          require(!words.slice(beforeLinks,pos).includes(marker) && !(marker==='куа' && action.recipient));
        }
        if (peek()===',' && peek(1)==='пору') {
          require(action.object);
          take('Пример',2);
          argument('Пример',false);
        }
        if (ctx.inFrame) require(!ctx.focus);
        if (v==='мит' && !action.quoted && action.recipient && peek()==='тэ') frame(ctx,false,peek(1)==='мо');
        if (ctx.frontTime) require(!action.time || !moments[ctx.frontTime] || moments[ctx.frontTime]===action.time);
        if (!ctx.shared && !passive && !directive && !neg && !ongoing && person(ctx.who) && verb(peek())) {
          const travel=motion.has(v) && motion.has(peek()) && peek()!==v;
          const afterObject=['кэ','ву','нум','ко'].includes(v) && noun(action.object) && motion.has(peek());
          require(travel || afterObject);
          require(!['ки ру','ру ки'].includes(v+' '+peek()));
          take('Зависимое действие');
          if (time.has(peek())) take('Время сказуемого');
          eat('ка','Указание на результат');
          notes.add('Восстанавливается союз «на».');
          notes.add('Порядок событий определяется каждым глаголом отдельно.');
        }
        return ctx;
      }
      function quantified(ctx,dependent=false) {
        if (!scope || !(ctx.inFrame || dependent) || ctx.open || ctx.command) return false;
        const shared=dependent || ctx.omitted;
        if (shared ? !person(ctx.who) : ctx.locked) return false;
        // Give the scope reader one complete clause. The containing frame owns
        // question markers, conjunctions and closing words, never a reply.
        let end=pos, hasQuantity=false;
        while (end<words.length) {
          const w=words[end];
          if (!tokens[end].word || w==='эт' || w==='тэ' || question.has(w) || at(conjunction,w)) break;
          if (quantity.has(w)) hasQuantity=true;
          ++end;
        }
        if (!hasQuantity) return false;
        // A modal or a conjunction can supply a known subject. Use it only
        // for validation, keeping every displayed span in the original text.
        const source=tokens.slice(pos,end);
        if (shared) source.unshift({word:ctx.who,raw:ctx.who,source:'Атлас'});
        const row=scope(source);
        if (row?.kind!=='statement') return false;
        const offset=shared ? pos-1 : pos;
        const passive=row.parts.some(([role])=>role==='Пассив');
        const action={passive};
        for (const [role,i,j] of row.parts) {
          if (shared && !i) continue;
          const w=words[offset+i];
          if (role==='Время') action.time=w;
          if (role==='Глагол') action.verb=w;
          const name=dependent && role==='Глагол' ? 'Зависимое действие' :
            role==='Кто действует' ? (passive?'Исполнитель':'Действующее лицо') :
            role==='Кого или что' ? (passive?'Объект действия':'Прямое дополнение') :
            scopeRoles[role] || role;
          label(name,offset+i,offset+j);
        }
        if (at(moments,ctx.frontTime) && action.time) require(moments[ctx.frontTime]===action.time);
        for (const note of row.notes) notes.add(note);
        ctx.action=action;
        if (!shared) ctx.who=person(peek()) ? peek() : null;
        pos=end;
        return true;
      }
      function clause(opts={}) {
        const ctx={focus:0,...opts};
        if (group(peek())==='Вопросительные слова' || peek()==='эмкивэ') {
          ctx.open=take('Указатель вопроса');
          if (ctx.open==='эмир') ctx.who=ctx.open;
          if (['эмкуа','эмэн'].includes(ctx.open)) restrict(ctx);
          if (ctx.open==='эмки' || ctx.open==='эмси') ctx.who=argument('Названный предмет',false);
        }
        eat('луви','Обстоятельство');
        if (at(moments,peek()) || ['нуу','аруу','тумло','тумлэ','тумлу'].includes(peek()))
          ctx.frontTime=take('Время события');
        let i=pos;
        while (words[i]==='ли') ++i;
        if (words[i]==='эли') {
          negative('Отрицается возможность');
          take('Возможность события');
          ctx.possible=true;
          if (peek()==='тэ') {
            take('Содержание');
            const shared=nested(()=>sequence({inFrame:true}));
            require(eat('эт','Рамка закончена'));
            return {...shared,possible:true};
          }
        }
        if (quantified(ctx)) return ctx;
        const subjectStart=parts.length;
        if (!ctx.who) {
          if (ctx.inherit && predicateStart(peek())) {
            ctx.who=ctx.inherit;
            ctx.omitted=true;
            if (!ctx.locked && !ctx.command) notes.add('Участник опущен и совпадает с действующим лицом предыдущей части.');
          } else {
            require(!ctx.locked && !ctx.command && !quantity.has(peek()));
            ctx.who=argument('Действующее лицо');
            if (parts[subjectStart]?.[0]==='Действующее лицо') ctx.subjectPart=parts[subjectStart];
            if (person(ctx.who) && at(conjunction,peek()) && person(peek(1))) {
              const join=peek(), subjects=new Set([cls(ctx.who)]);
              while (peek()===join && person(peek(1))) {
                take(conjunction[join]);
                require(!subjects.has(cls(peek())));
                subjects.add(cls(take('Другой участник')));
              }
              ctx.who=null;
              if (!peek() && !ctx.open && !ctx.inFrame && !ctx.relative && !ctx.frontTime &&
                  !ctx.possible && !opts.inherit && !ctx.focus) return {...ctx,fragment:true,action:{}};
            }
            restrict(ctx);
          }
        }
        if (!ctx.inFrame && !ctx.relative && !ctx.open && !ctx.possible && !ctx.omitted &&
            !ctx.focus && owners.length===0 && (!peek() || peek()==='.') &&
            parts.slice(subjectStart).some(([label])=>label==='Описание имени')) {
          ctx.action={};
          ctx.fragment=true;
          return ctx;
        }
        if (peek()==='тэ' && !ctx.locked && person(ctx.who)) {
          const start=pos;
          ctx.action={};
          const sharedObject={required:false,explicit:false};
          frame(ctx,true,false,sharedObject);
          const inner = words.slice(start+1,pos-1);
          require(inner.some(w=>at(conjunction,w)));
          if (time.has(peek())) ctx.action.time=take('Время сказуемого');
          if (noun(peek()) || adjective(peek())) {
            require(!sharedObject.explicit && inner.filter(verb).every(w=>!simple.has(w)) && !inner.some(noun));
            argument('Общее дополнение');
          } else require(!sharedObject.required);
          notes.add('Общее время не задаёт точной одновременности.');
          return ctx;
        }
        return predicate(ctx);
      }
      function sequence(opts={}) {
        let c=clause(opts), join;
        while (at(conjunction,peek())) {
          const op=peek();
          require(!join || op===join);
          join=take(conjunction[op]);
          if (opts.shared && noun(peek()) && !predicateStart(peek(1))) {
            require(c.action.object && !c.action.negative && !c.action.passive);
            argument('Прямое дополнение');
            continue;
          }
          const next=clause({...opts,inherit:c.who});
          if (c.possible || next.possible) require(c.possible && next.possible && !next.omitted);
          c=next;
        }
        return c;
      }
      function sentence(inherit) {
        let reply=false;
        if (['мэнос','бэбон'].includes(peek()) && peek(1)===',') {
          take('Обстоятельство');
          ++pos;
        }
        if (peek()==='мэн') {
          take('Указатель источника');
          argument('Источник сообщения',false);
          require(eat(',','Источник сообщения'));
        }
        const prefix=nominal.address(words,pos);
        if (prefix) take('Обращение',prefix);
        if (['ла','ли'].includes(peek()) && peek(1)===',' && window.inputCheck.nickname(stock,peek(2)) &&
            (!peek(3) || peek(3)==='.')) {
          take('Слова ответа',2);
          take('Обращение');
          notes.add('Значение зависит от контекста.');
          return {kind:'answer',action:{}};
        }
        if (['ла','ли','мали','малу'].includes(peek()) && peek(1)===',') {
          const cue=take('Слова ответа',2);
          // Separate the pet name from a joint invitation or a report of
          // movement towards the person who called, including productive -ун.
          if (!prefix && ['ла','ли'].includes(cue) && peek(1)===',' && window.inputCheck.nickname(stock,peek())) {
            const invitation=peek(2)==='ила' && peek(3)==='мо';
            const approach=peek(2)==='и' && motion.has(peek(3)) && peek(4)==='куа' && peek(5)==='а';
            if (invitation || approach) take('Обращение',2);
          }
          reply=true;
        }
        if (['мали','малу','ла','ли'].includes(peek()) && (!peek(1)||['.','!'].includes(peek(1)))) {
          take('Слова ответа');
          return {kind:'answer',action:{}};
        }
        if (at(links,peek()) && peek()!=='эна') {
          const op=take(links[peek()]);
          if (['луа','оту'].includes(op) && stock[peek()]?.op==='-ри' && peek(1)===',') take('Время события');
          else {
            const framed=eat('тэ','Содержание');
            const condition=sequence({inFrame:framed});
            if (framed) require(eat('эт','Рамка закончена'));
            if (op==='луа' && !peek() && !framed && !condition.fragment) {
              label('Ответ о времени',0,pos-1);
              return {kind:'group',action:{}};
            }
            if (['им','ним','луа'].includes(op) && person(condition.who)) inherit=condition.who;
          }
          require(eat(',','Соединение'));
        }
        if (peek()==='на' && !reply && pos===0) {
          take('Дополнение к сказанному');
          const marker=['эн','куа'].includes(peek()) && take('Ориентир');
          require(person(peek()));
          if (marker || !peek(1) || peek(1)==='.') {
            take(marker ? marker==='куа'?'Получатель':'Источник' : 'Другой участник');
            require(!peek() || peek()==='.' && !peek(1));
            notes.add('Действие нужно уточнить по предыдущей реплике.');
            return {kind:'group',action:{}};
          }
        }
        let c=sequence({inherit,reply});
        if (peek()===',' && at(links,peek(1))) take('Соединение');
        if (at(links,peek())) {
          const op=take(links[peek()]);
          const dependent=op==='каи' ? c.who : null;
          if (peek()==='тэ') {
            take('Содержание');
            nested(()=>sequence({inherit:dependent,inFrame:true}));
            require(eat('эт','Рамка закончена'));
            if (at(conjunction,peek())) {
              take(conjunction[peek()]);
              sequence();
            }
          } else {
            const proposal=op==='им' && !c.action.negative && (c.who==='ила' ||
              c.who==='и' && c.action.recipient==='а');
            const other=sequence({inherit:dependent,proposal});
            if (op==='эна' && !other.action.object && c.action.object && c.action.verb===other.action.verb &&
                c.action.negative!==other.action.negative && ['пи','би'].includes(c.action.verb))
              notes.add('Две формы называют один и тот же предмет восприятия.');
            else if (op==='эна') require(!(other.action.verb==='пи' && !other.action.object));
          }
        }
        if (peek()===',' && peek(1)==='малу' && (!peek(2) || peek(2)==='.')) {
          require(!c.open && !c.fragment);
          take('Слова ответа',2);
        }
        if (question.has(peek())) {
          require(!c.open);
          take('Внешний вопрос');
          c.kind='question';
        } else c.kind=c.fragment ? 'group' : c.open ? 'open' : c.action.directive ? 'directive' : 'statement';
        return c;
      }
      try {
        if (peek()==='тэ' && words.at(-1)==='эт' && noun(peek(1))) {
          take('Группа предметов');
          argument('Названный предмет',false);
          require(peek()==='на');
          while (eat('на','Соединение')) argument('Названный предмет',false);
          require(eat('эт','Рамка закончена') && !peek());
          return {parts,kind:'group',notes:['Значение зависит от контекста.']};
        }
        if (words.length===2 && peek(1)==='бу' && (person(peek()) || ['эмкуа','эмэн'].includes(peek()))) {
          take(person(peek())?'Названный предмет':'Указатель вопроса');
          take('Только эта группа');
          return {parts,kind:'group',notes:['Значение зависит от контекста.']};
        }
        if (['ув','ов'].includes(peek())) {
          feature();
          require(!peek());
          return {parts,kind:'group',notes:['Значение зависит от контекста.']};
        }
        if (words.length===2 && peek()==='ли' && ['иам','нэ','эли'].includes(peek(1))) {
          take(peek(1)==='эли'?'Отрицается возможность':'Отрицание количества');
          take(peek()==='эли'?'Возможность события':'Количество');
          return {parts,kind:'group',notes:['Значение зависит от контекста.']};
        }
        if (words.length===1 && stock[peek()] && !['тэ','эт'].includes(peek())) {
          take('Словарная форма');
          return {parts,kind:'group',notes:['Здесь показано одно слово. Его роль в предложении зависит от соседних слов.']};
        }
        if (group(peek())==='Предлоги' && !['мэн','си','рэн','ас'].includes(peek())) {
          take('Группа с предлогом');
          argument('Ориентир');
          require(!peek());
          return {parts,kind:'group',notes:[]};
        }
        let s=sentence(), multiple=false;
        while (peek()) {
          const mark=peek();
          require(['.','!','?'].includes(mark));
          require((mark==='?')===['question','open'].includes(s.kind));
          ++pos;
          if (!peek()) break;
          if (mark==='?' && ['question','open'].includes(s.kind)) {
            s=sentence();
            require(['question','open'].includes(s.kind) && peek()==='?');
            notes.add('Каждый вопрос разбирается отдельно.');
            multiple=true;
            continue;
          }
          require(mark==='.' && s.kind!=='question');
          const inherit=person(s.who) && !s.action.passive && !s.action.directive &&
            !s.action.negative && !s.frontTime && (motion.has(s.action.verb) || s.omitted) ? s.who : null;
          // A separate question may have several antecedents. Only the
          // contextual reader can resolve them before filling a subject.
          s=sentence(inherit);
          require(!(s.omitted && ['question','open'].includes(s.kind)));
          multiple=true;
        }
        require(pos===words.length);
        return {parts,kind:multiple?'sequence':s.kind,notes:[...notes]};
      } catch (e) {
        if (e!==fail) throw e;
        return null;
      }
    };
  }
  return {prepare,labels,spatial:Object.freeze([...spatial])};
})();
