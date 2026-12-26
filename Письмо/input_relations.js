// A personal scale, a list of destinations or a single explicit relative.
// Preserve indices of the written words, including clear pronouns.
window.inputRelations = (() => {
  'use strict';
  const places = new Set(['тив','там','ти']);
  const movement = new Set(['ки','ру','роки']);
  const transitive = new Set(['пи','би','бис','ко','мил','та']);
  const times = new Set(['ло','лу','лэ']);
  const register = new Set(['савак','тусар','пэкат']);
  const roles = {
    subject:'Кто действует', object:'На кого или что направлено действие',
    recipient:'Кому дают', direction:'Куда', location:'Где'
  };
  function routes(ws) {
    const link = ws[2];
    if (!['эла','эу'].includes(link) || ![5,8].includes(ws.length)) return;
    const dest = [], parts = [];
    for (let i=0; i<ws.length; i+=3) {
      if (i && ws[i-1] !== link) return;
      if (ws[i] !== 'куа' || !places.has(ws[i+1]) || dest.includes(ws[i+1])) return;
      dest.push(ws[i+1]);
      if (i) parts.push(['Выбор',i-1,i-1]);
      parts.push(['Путь ' + dest.length,i,i+1]);
    }
    const enough = count => link === 'эла' ? count === 1 : count >= 1;
    const notes = [enough(2) ? 'Выберите хотя бы один путь. Можно выбрать и все.'
      : 'Нужен ровно один путь из всего списка. Два пути сразу исключены.'];
    // Evaluate the whole list. Pairwise exclusive disjunction fails for three.
    const truth = Array.from({length:2**dest.length}, (_,mask) => {
      const n = dest.filter((_,k) => mask & (1<<k)).length;
      return Number(enough(n));
    }).join('');
    return {kind:'group',parts,notes,reading:[link,...dest,truth]};
  }
  function prepare(stock) {
    const person = w => stock[w]?.theme === 'Местоимения' &&
      ['Местоимения','Ясные формы'].includes(stock[w].group);
    const noun = w => stock[w]?.group === 'Существительные' || register.has(w);
    const normal = w => person(w) ? stock[w].alias || w : w;
    function compare(ws) {
      const [a,,d,adj] = ws, b = ws.at(-1);
      if (!person(a) || !person(b) || stock[adj]?.group !== 'Прилагательные') return;
      if (d === 'нал' ? ws.length !== 5 :
        !['ув','ов'].includes(d) || ws[4] !== 'эн' || ws.length !== 6) return;
      const scale = {ув:'выше',ов:'ниже',нал:'такая же'};
      const parts = [['Кого сравниваем',0,0],['Связка',1,1],['Степень',2,2],
        ['Признак',3,3],['С кем сравниваем',4,ws.length-1]];
      return {kind:'statement',parts,reading:[normal(a),d,adj,normal(b)],
        notes:['У первого участника степень признака ' + scale[d] +
          (d === 'нал' ? ', как и у второго.' : ', чем у второго.'),
          d === 'нал' ? 'При равенстве ориентир идёт сразу за признаком.' : '«Эн» вводит ориентир сравнения.']};
    }
    function relative(ws) {
      const [head,,who,v] = ws;
      if (!['ир','ор','ур','ти','тив','там'].includes(head) || ws[1] !== 'тэ') return;
      const end = ws.indexOf('эт');
      const i = times.has(ws[4]) ? 5 : 4;
      if (end <= i) return;
      const statement = end < ws.length-1;
      if (statement && (!movement.has(ws[end+1]) ||
          ws.length !== end+2 + Number(times.has(ws[end+2])))) return;
      const parts = [['О ком или о чём',0,0],['Начало описания',1,1]];
      let role;
      if (who === 'тэр' && transitive.has(v) && noun(ws[i]) && end === i+1) role = 'subject';
      else if (person(who) && ws[end-1] === 'тэр') {
        if (transitive.has(v) && end === i+1) role = 'object';
        if (movement.has(v) && end === i+2)
          role = ws[i] === 'ин' ? 'location' : ws[i] === 'куа' ? 'direction' : undefined;
        if (v === 'му' && end === i+3 && noun(ws[i]) && ws[i+1] === 'куа') role = 'recipient';
      }
      if (!role) return;
      parts.push([role === 'subject' ? roles[role] : 'Участник',2,2],['Действие в описании',3,i-1]);
      if (role === 'subject' || role === 'recipient') parts.push(['Предмет',i,i]);
      if (role !== 'subject') parts.push([roles[role],role === 'recipient' ? i+1 : i,end-1]);
      parts.push(['Конец описания',end,end]);
      if (statement) parts.push(['Главное действие',end+1,ws.length-1]);
      const notes = ['«Тэр» отсылает к «' + head + '». Его роль внутри описания — «' +
        roles[role].toLowerCase() + '».', statement ? 'После «эт» снова говорится о «' + head + '».'
        : 'Описание закончилось. Главного действия здесь нет.'];
      return {kind:statement ? 'statement' : 'group',parts,notes,reading:[role,ws.map(normal).join(' ')]};
    }
    return tokens => {
      if (!tokens?.length || tokens.length > 13 || tokens.at(-1).end > 4096) return;
      const body = tokens.at(-1).raw === '.' ? tokens.slice(0,-1) : tokens;
      if (body.some(t => !t.word || t.error || t.source !== 'Атлас')) return;
      const ws = body.map(t => t.word);
      if (ws[0] === 'куа') return routes(ws);
      return ws[1] === 'ри' ? compare(ws) : relative(ws);
    };
  }
  return {prepare};
})();
