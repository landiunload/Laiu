// Optional experiment. One explicit clause, optionally one content frame.
// Input tokens belong to input_check; keep original offsets and stock glosses.
window.inputSyntax = (() => {
  'use strict';
  const questions = new Set(['эм', 'лам', 'лим']);
  const answers = new Set(['ла', 'ли']);
  const times = new Set(['ло', 'лэ', 'лу']);
  const motion = new Set(['ки', 'ру', 'роки']);
  const withoutObject = new Set([...motion, 'но', 'мэу']);
  const transfer = new Set(['му', 'кэ']);
  const needsObject = new Set([...transfer, 'сум']);
  const nominalOnly = new Set([...needsObject, 'нум', 'ву', 'ко']);
  const content = new Set(['та', 'мит', 'ра', 'тим', 'ро', 'нэм', 'мэу']);
  // Voice.readVerb and Modality.emotionalVerbs in this fragment.
  const independent = new Set(['пи','би','бис','ко','мил','та','тим','ро','мэло','рэл','нэм','мэу']);
  const verbs = new Set([...withoutObject, ...nominalOnly, ...content, ...independent, 'ри']);
  const places = new Set(['там', 'тив', 'ти']);
  const locations = new Set(['боу', 'ниу', 'ину', 'эну', 'тоу', 'воу']);

  class Stop {
    constructor(status, text, token) { Object.assign(this, {status, text, token}); }
  }
  function outside(text, token) { throw new Stop('outside', text, token); }
  function check(text, token) { throw new Stop('check', text, token); }

  function prepare(stock) {
    const person = t => t && stock[t.word]?.theme === 'Местоимения' &&
      ['Местоимения', 'Ясные формы'].includes(stock[t.word].group);
    const noun = t => t && stock[t.word]?.group === 'Существительные';
    function clause(tokens, hasFrame) {
      let i = 0;
      const who = tokens[i++];
      if (!person(who))
        outside('Здесь нужен явный участник в начале. Краткие реплики без местоимения требуют контекста.', who);
      const negative = tokens[i]?.word === 'ли' ? tokens[i++] : null;
      const verb = tokens[i++];
      if (!verb) outside('Здесь для разбора нужен глагол. Краткий ответ одним местоимением требует контекста.', negative || who);
      const v = verb.word;
      if (times.has(v)) outside('В этом образце время стоит сразу после глагола. Раннее «лэ» в EXPR разбирается отдельно.', verb);
      if (!verbs.has(v))
        outside('Здесь проверяются бытовые действия и чувства. Модальные глаголы и составные сказуемые пока за границей разбора.', verb);
      const time = times.has(tokens[i]?.word) ? tokens[i++] : null;
      const part = {who, negative, verb, time};
      if (hasFrame && !content.has(v))
        outside('Рамка содержания проверяется только после «та», «мит», «ра», «тим», «ро», «нэм» и «мэу».', verb);
      if (v === 'ри') {
        const t = tokens[i];
        if (locations.has(t?.word)) part.role = {kind:'location', value:tokens[i++]};
        else if (t?.word !== 'ин')
          outside('После «ри» здесь проверяется место, например «тоу» или «ин тив».', t || verb);
      } else if (!hasFrame && !withoutObject.has(v)) {
        if (tokens[i]?.word === 'ас') part.mark = tokens[i++];
        const obj = tokens[i];
        if (person(obj) || noun(obj)) {
          if (person(obj) && nominalOnly.has(v))
            outside('С этим глаголом здесь проверяется одно существительное в роли объекта.', obj);
          if (independent.has(v) && obj.word === who.word && ['и','а'].includes(who.word))
            check('Повтор того же «и» или «а» не обозначает самостоятельный объект. Самоссылки проверяются отдельно.', obj);
          part.object = tokens[i++];
        } else if (part.mark) check('После «ас» ожидается одно местоимение или существительное.', part.mark);
        else if (needsObject.has(v) && (!obj || ['куа','эн','ин'].includes(obj.word)))
          check('Для «' + v + '» сначала назовите объект, например «ил».', verb);
      }
      const marker = tokens[i];
      if (!hasFrame && !part.role && ['куа','эн','ин'].includes(marker?.word)) {
        const value = tokens[i+1];
        if (!value) check('После «' + marker.word + '» ожидается участник или место.', marker);
        if (marker.word === 'ин' && places.has(value.word)) {
          part.role = {kind:'place', marker, value};
        } else if (motion.has(v) && places.has(value.word)) {
          part.role = {kind: {куа:'goal', эн:'source', ин:'place'}[marker.word], marker, value};
        } else if (transfer.has(v) && marker.word !== 'ин' && person(value)) {
          part.role = {kind: marker.word === 'куа' ? 'recipient' : 'giver', marker, value};
        } else if (v === 'мит' && noun(part.object) && !part.mark && marker.word === 'куа' && person(value)) {
          part.role = {kind:'recipient', marker, value};
        } else outside('После движения проверяются «там», «тив» и «ти». При передаче нужны предмет и явное местоимение.', marker);
        i += 2;
      }
      const extra = tokens[i];
      if (extra) {
        if (extra.word === 'ли') check('Отрицание «ли» ставят перед глаголом своего уровня.', extra);
        if (times.has(extra.word)) check('На этом уровне проверяется одна частица времени сразу после глагола.', extra);
        if (questions.has(extra.word)) check('Частица вопроса завершает свой уровень.', extra);
        if (!hasFrame && withoutObject.has(v) && (noun(extra) || person(extra) || extra.word === 'ас'))
          check('У «' + v + '» здесь нет прямого объекта. Для цели движения есть «куа», для содержания надежды — «тэ».', extra);
        outside('В этой части осталось слово. Здесь поддерживаются один объект и не более одной дополнительной роли.', extra);
      }
      return part;
    }

    function utterance(tokens, ending) {
      const first = tokens[0];
      if (tokens.length === 1 && (answers.has(first.word) || ['мали','малу'].includes(first.word))) {
        if (ending?.raw === '?') outside('Переспрос одним словом требует контекста.', first);
        return answers.has(first.word) ? {kind:'answer', answer:first} : {kind:'courtesy', courtesy:first};
      }
      const open = tokens.findIndex(t => t.word === 'тэ');
      const close = tokens.findIndex(t => t.word === 'эт');
      const complete = open >= 0 && close < 0;
      if (open >= 0 && tokens.slice(open+1).some(t => t.word === 'тэ'))
        outside('Здесь разбирается одна вложенная мысль. Границы остальных рамок видны ниже.', tokens[open]);
      const question = !complete && questions.has(tokens.at(-1)?.word) ? tokens.at(-1) : null;
      const end = tokens.length - Number(!!question);
      if (close >= 0 && close !== end-1)
        outside('После целой рамки здесь возможна только частица внешнего вопроса.', tokens[close+1]);
      const main = clause(tokens.slice(0, open < 0 ? end : open), open >= 0);
      main.question = question;
      const result = {kind:question ? 'question' : 'statement', main, complete};
      if (open >= 0) {
        const until = complete ? end : close;
        const q = questions.has(tokens[until-1]?.word) ? tokens[until-1] : null;
        if (q && main.verb.word !== 'та')
          outside('Внутренний вопрос здесь поддержан только при «та». Для внешнего вопроса верните «эт» перед частицей.', q);
        result.child = clause(tokens.slice(open+1, until-Number(!!q)), false);
        result.child.question = q;
      }
      if (!question && ending?.raw === '?')
        check(result.child?.question
          ? 'Вопрос внутри мысли. Чтобы спросить о всей реплике, закройте её «эт» и добавьте внешнее «эм».'
          : 'Знак вопроса сам не задаёт вид вопроса. В этом образце в конце ожидается «эм», «лам» или «лим».', ending);
      return result;
    }

    return tokens => {
      try {
        if (!tokens.length) return {status:'empty'};
        const issue = tokens.find(t => t.error);
        if (issue) outside('Сначала проверьте выделенное место. ' + issue.error, issue);
        const unknown = tokens.find(t => t.word && t.source !== 'Атлас');
        if (unknown) outside('Слово из пробы. Его значение доступно ниже, в разборе участвуют только слова Атласа.', unknown);
        const list = tokens.slice();
        const ending = ['.', '!', '?'].includes(list.at(-1).raw) ? list.pop() : null;
        // A separated leading answer has no visible antecedent here.
        // It never becomes a negation or an argument of the next clause.
        let answer, preface;
        if (list.length >= 3 && answers.has(list[0].word) && [',','.'].includes(list[1].raw)) {
          preface = list[0];
          list.splice(0, 2);
        }
        if (list.at(-2)?.raw === '?' && answers.has(list.at(-1)?.word) && ending?.raw !== '?')
          answer = list.pop();
        const boundary = answer ? list.pop() : ending;
        const other = list.find(t => !t.word);
        if (other) outside('Проверьте одну фразу без цитат и вставок. После вопроса можно добавить «ла» или «ли».', other);
        if (!list.length) outside('Введите слова реплики.', boundary);
        const result = utterance(list, boundary);
        if (preface) {
          if (result.kind === 'answer' || answer) outside('Проверяется один короткий ответ за раз.', preface);
          result.preface = preface;
        }
        if (answer) result.answer = answer;
        return {status:'ok', ...result};
      } catch (e) {
        if (e instanceof Stop) return e;
        throw e;
      }
    };
  }
  return {prepare};
})();
