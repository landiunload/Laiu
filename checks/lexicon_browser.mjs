// From the repository root: node checks/lexicon_browser.mjs docs
// Exercise the offline release via the same input, search and role buttons as a reader.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root = resolve(process.argv[2] || 'docs');
const url = (file, lang) => pathToFileURL(resolve(root, file)).href + '?lang=' + lang;

const entries = new Map();
for (const [name, size] of [
  ['everyday',100],['practical',100],['friendly',63],['company',57],
  ['moments',75],['living',90],['daily',81],['scenes',97],['together',100],['discovery',100],['kindness',64],['cozy',57],['cuddly',16],['nearby',27],['picnic',16]
]) {
  const file = new URL('../Корпус/' + name + '.tsv', import.meta.url);
  const [header,...lines] = readFileSync(file,'utf8').trimEnd().split(/\r?\n/);
  assert.equal(header,'form\tgroup\tru\ten\tbase');
  assert.equal(lines.length,size);
  for (const line of lines) {
    const [word,group,ru,en,base] = line.split('\t');
    assert.ok(!entries.has(word),word);
    entries.set(word,{group,ru,en,base});
  }
}

// Build the expected spans without calling any of the readers. The outer
// object and the words inside it are both clickable on the page.
const cases = [];
const object = text => ['Прямое дополнение',text];
const landmark = text => ['Ориентир',text];
const property = text => ['Признак',text];
function clause(word, subject, predicate, tail='', ...roles) {
  const text = [subject,predicate,tail].filter(Boolean).join(' ') + '.';
  assert.ok(entries.has(word) && text.split(/[ ,.]+/).includes(word),word);
  cases.push({word,text,roles:[['Действующее лицо',subject],['Сказуемое',predicate],...roles]});
}

// Select verbs appropriate to the objects. For instance, plan a week,
// measure a minute, teach a language, or notice a change.
const objects = {
  тути:'тумо нулэс тумэр бимус тувома тувэлри пэбак бивосри тукирэ',
  толус:'мэту табус томис тилис',
  пэтис:'тосу мэпи косан рэнэр нупан лупор рувэри вуконри комэ нэкус нэкусам нэтипо бинат нипока рамэр',
  лэпу:'моту мэро вэвар бэпор мабэр вэтасу вэбипа вэтало вэпан вэварам бэпорам биросур вабон васан вакос тулиур тувэлур',
  кусил:'тува вэки сутил лирэ вэтом кэлом тэлут лэбаку',
  тувэл:'туку токума тэмок нулот суниво лурат поли тавис бимосу панок савэ туваам тулири',
  тукин:'нимэк буман болум пивут мэтар пасэр',
  бэкис:'туми бапэр солук бивак мэпонам луном пэтан бомэк мэвату бэпэс бэсат',
  тавэр:'тукор мэкол тупи мапик лусот тутиум тэнусум тэпоум типус тупоку типусам',
  мэтэл:'набум вакуба сэпату вумот сипу помэр',
  кунус:'бэком билут вэс',
  пэнос:'тасон тулэ тисан тулиум мэпабу мэсэр мэпуум мэбари тасонам тулэам мэсэрам бамисам бипунум тубика',
  тули:'биром бамис',
  тиром:'росута мэтом тэлак туран моку бавупо томак бовэр мэпак кунон тинэс кипос лису турэ кусут вэрири киранри тумоам кипосам кэнанри тусокэ',
  вэма:'вэбол',
  рис:'ласус вэпил мабанал лотэс балом бурик ниван',
  пунар:'кумо мибус лукун нупо рутис русон мэпон кунэ сутэм татэс бипо вэмаур вэмаив тэлонив матук ломук суна пулэ сув сукэн бирэпу томипу бипоам',
  вэл:'малон',
  нум:'мупу нэпу вирот',
  ву:'пува вабупо васик',
  мил:'нувэ нусат вукипу',
  пи:'нопуво ванэк бавик ватис вунос вобик виком вумаку сипон вэви нувак тунис сибум',
  рибапо:'мотак бопук',
  бис:'биросри биромам',
  би:'бакэрри бапуло',
  лэром:'напори',
  ро:'бэкисри'
};
function testObjects(groups) {
  for (const [verb, words] of Object.entries(groups)) {
    for (const word of words.split(' ')) clause(word,'и',verb,word,object(word));
  }
}
testObjects(objects);
testObjects({
  ву:'вимису вакул пулика капу сэвун мэмуку порим', ми:'милуку мукан пиман',
  нум:'нубон нопуту', пи:'покэн тубу сунита вэлуку'
});
testObjects({
  пи:'вубан вумипо вабум випуна пипу мибом булэр вилум нэван лумипу',
  ми:'мэбим нобипу мулупо', би:'муром нумису', нум:'пувир'
});
testObjects({
  ро:'нэрон бунэс бинэк тутон ровунри',
  тиром:'вэкут кунусри',
  рис:'молат мэлут мэпани',
  пэтис:'литон номик нэтипоам лупорам',
  тукин:'тувир',
  пи:'рапус нобату сапику супо сэпула нопуса сопуба нипута сотапо суно вилон ватисам нопувоам супоам сапикуам',
  бис:'биван',
  би:'бунак',
  лэпу:'мэкару манот мотуам лэромур',
  тувэл:'бэрус бэвот сэпол вуносам путулри',
  рэтан:'сукиро нитак',
  кунус:'бупат',
  лэром:'лутик',
  пэнос:'мэпабуам нэрукри тиромри',
  пунар:'бирэпуам сутэмам',
  тути:'пунарри',
  бэкис:'кутоал тосуам'
});
testObjects({
  пи:'сибэр сэлон синук бупон пуноби сутилам суноам вэвиам сибумам бупонам',
  кусил:'накуса лэмун',
  кунус:'румос бирук пибом лулон',
  мэтэл:'сипак бокул',
  рэтан:'субати',
  лэпу:'битэс кимат куро каманур мэтэлур тусэур',
  пунар:'рамос тират ламэк лэкипо рунок рамосам',
  бэкис:'пибэр луван пибэрам мибот',
  тувэл:'тувэмо вабус кура курису',
  тиром:'турим лоран рупик рэкос кувот тэном кунэам риполаам мэтэлри мукосри кунонам',
  пэнос:'топан тунэк татан мэкэсум лэкэрум',
  тукин:'сэтус либэс лисат',
  тавэр:'тасук',
  толус:'типули',
  тути:'римук росук сэкурри рулакри росукам',
  мил:'вику масан',
  пэтис:'нипэс литонам рэпэнри',
  ро:'рипола комэам пасэрам рату'
});
testObjects({
  лэпу:'васот вэтак макус вунопу',
  вэл:'випор вэнису',
  пи:'мэбоси пусано волут вукату сэнис викомам нупоам',
  пэтис:'мэбон рунис вэтэр нэрэри',
  ро:'мосэк лусопу литук мопэрри викисри тукинри полэва',
  пунар:'лунус',
  тиром:'мисут мэсуту мупол тосик копу мубат лакис вивэм копуам лукунам табусам тукуам',
  тавэр:'мэлубэ ропу тилок лунэр тэпуам тубил',
  тувэл:'тикис толэр лопор сином вубэку',
  пэнос:'пирак типубо татанам',
  тути:'путэса рэкита',
  бис:'бивапу',
  би:'басун',
  мэтэл:'вупора вонэс вимэр',
  рэтан:'лупис',
  толус:'пулом',
  кунус:'рэмус бэмик',
  мил:'бэнок мэтиум',
  кусил:'вэкиам'
});
testObjects({
  пи:'салот савоку сутаки сонут пунэко вэбона сэсу линапо вупак кэвут',
  тувэл:'лупону нивук тукиво сэрат тукова купэм сутэру вэтора лусак лэмунам',
  тути:'букус тэмипо рипуки тукэм букусам пувул',
  рэтан:'нимапу',
  пэтис:'варипу силэр сонэк бомат нэлат тапул нэбок нэпэс рэбэл',
  бэкис:'поламо понати понатиам',
  ро:'ротан равон касэр рэпо куроам',
  мил:'карут',
  мэтэл:'самис саток сэпос пулимо',
  пэнос:'туба кула кулаам тисанам',
  кунус:'мипоса тапису',
  тукин:'тамик тусаки кумэ',
  тавэр:'тавэку лэкон',
  тиром:'лапэс вэтаби тавук тован лэрут татэсам лапэсам ласом',
  лэпу:'лимак конэр вэбим вокат кулу конэрам',
  пунар:'луман кулос',
  бис:'бурапу'
});
testObjects({
  тувэл:'вэпико батус лотапу мэпоти талос булок сэпик лэвапо лэвапоам',
  лэпу:'вэмули курэти ларэсу тубипэ вибос киранур вабонам вакосам вэпанам битэсам',
  пи:'сибан сунэт сумэк наполэ вукапо сэпатуам пунобиам нувэам',
  ро:'ворук повира табок натубо сэнон вэтири томисам мэбилам нэронам',
  рис:'нэкан',
  бис:'лэнак бэранри',
  пэнос:'сэпони тапорэ бэрэум',
  би:'бипула бипуто',
  пэтис:'типэр тэман рапол норэсри',
  тиром:'турива рилэк кэпул кэпулам либэсам тэсомам',
  тавэр:'тибук кэбэс тукинум',
  тути:'банут тусэри нулэсам',
  кунус:'кубонэ кибан сукит кибэр сутолу',
  мэтэл:'нэтос',
  пунар:'сурол рупэсри',
  кусил:'тусони тусониам',
  мил:'тэлонри',
  бэкис:'луванам посэкоум суролам',
  рибапо:'бопукам'
});

testObjects({
  рис:'нивэр нурэк намук',
  пи:'сивот вубук сэнаку нирус вурон вэбул сивэку сунэтам раполам',
  тувэл:'бавон випут вэбаки винис сэвэр симис сикул сэтупо косанам тапулам вэболам рэконури соватри кубэнари пакури налутри сипобиам кэмикри лисуам лотапуам сибэрам лопорам вэтабиам сунивоам',
  пунар:'субако бэпэсам',
  кунус:'бупул сэмос сувок сибэс сурапо бупову купива',
  тути:'волак пувол кирэс',
  рэтан:'сиван сорак',
  ро:'натуви путаси нолом',
  пэтис:'нэкупэ рапокэ',
  мил:'рипот',
  мэтэл:'сури собан сэрок сурон сурови висуро вабупоам набумам помэрам бомэкам',
  бэкис:'сипоби расэк лопус сэтусам',
  пэнос:'мэпэнри',
  тиром:'субос бовис сэрипо нипубэ сэлус'
});

for (const [verb, target] of Object.entries({
  бэкис:'тасон', кунус:'бипо', тукин:'тутиум', бэрэ:'мапик', бипун:'тинэс',
  тули:'тулэ', попут:'сутил', лэпу:'вэвар', кэнан:'кусут', бибон:'вэвар',
  рэку:'мэтар', лэку:'кипос', курин:'нэкус', тэнус:'тэнусум', пэтис:'рувэри',
  кэмик:'рутис', тавэр:'лусот', толус:'табус', мопэр:'у', мэла:'вэвар',
  бэран:'а', вэма:'бэпор', тути:'тумэр', мэкэс:'тутиум', табэр:'тулиум',
  пунар:'бипо', рупан:'бапэр', тувэл:'лурат', тэлон:'лурат', пэнос:'тасон',
  тиром:'тисан', вэти:'бимус', минок:'мэкол', мукос:'вакуба', мэтэл:'набум', кусил:'моту',
  бивос:'мон', пубарэ:'мэсэр', кэнис:'тасон',
  кэрот:'и', каман:'у', рэтан:'нитак', нэрук:'тулиум',
  сэкур:'там', тусэ:'туку', корус:'тунэк', рулак:'вус', ронат:'бирук', субоми:'суно',
  миполу:'а', супир:'лунус', вэпис:'вимэр',
  килот:'бэсат', кобон:'сэпату', нэлэр:'сипу', мэки:'мэсэр',
  мэбиру:'поламо', рэбат:'сумэк', руком:'рутис', посэко:'супо',
  кулэр:'ил', лувату:'ирам', рэкону:'вус', лорик:'тутиум', соват:'там', кубэна:'там', паку:'и'
})) clause(verb,'о',verb,target,object(target));
for (const [verb, subject] of Object.entries({
  киран:'бивак', вукон:'ти', викис:'вэпан', нобэр:'и', норэс:'ил', нэлис:'о', бакэр:'вэвар',
  ровун:'и', буван:'и', витус:'виком', нэсу:'мупу', налут:'ил', нумок:'нупо', вэми:'о'
})) clause(verb,subject,verb);
clause('рэпэн','бовэр','рэпэн','рэнэр',object('рэнэр'));
clause('нэрэ','вэпил','нэрэ','и',object('и'));
clause('варэ','и','варэ','эн тува',['Источник','эн'],landmark('тува'));
clause('мэба','и','мэба','ил куа а',object('ил'),['Получатель','куа'],landmark('а'));
clause('мэпу','и','мэпу','а куа там',object('а'),['Направление','куа'],landmark('там'));
clause('рибапо','и','рибапо','тулэ куа а',object('тулэ'),['Получатель','куа'],landmark('а'));
clause('мэрис','и','мэрис','тэ и роки лу эт',['Содержание','тэ'],['Действующее лицо','и'],
  ['Сказуемое','роки'],['Время сказуемого','лу'],['Рамка закончена','эт']);
clause('бирос','и','бирос');
clause('путул','и','путул','мэпабу',object('мэпабу'));
clause('пунат','и','пунат','куа там',['Направление','куа'],landmark('там'));
clause('мэпэн','и','мэпэн');
clause('сикат','сикат','мэво','лэбаку',object('лэбаку'));
clause('мэво','то','мэво','тэ ила мил наа эт',['Содержание','тэ'],['Действующее лицо','ила'],
  ['Сказуемое','мил'],object('наа'),['Рамка закончена','эт']);
const topic = ['О чём речь','лэм'];
const returnFrame = [['Содержание','тэ'],['Действующее лицо','а'],['Сказуемое','роки'],
  ['Время сказуемого','лу'],['Рамка закончена','эт']];
clause('мэбил','и','тэбун','лэм мэбил',topic,landmark('мэбил'));
clause('пувилал','и','тэмис','лэм пувилал',topic,landmark('пувилал'));
clause('тэбун','и','тэбун','лэм тэ а роки лу эт',topic,...returnFrame);
clause('тэмис','и','тэмис','тэ а роки лу эт',...returnFrame);
const depends = ['От чего зависит','эн'];
clause('тувос','тувос','лавок','эн а',depends,landmark('а'));
clause('лавок','то','лавок','эн тэ а роки лу эт',depends,...returnFrame);
clause('кубир','и','кубир','вэс ин пулэ',object('вэс'),['Место','ин'],landmark('пулэ'));
clause('вэпук','и','вэпук','ин сутил',['Место','ин'],landmark('сутил'));
clause('синэс','и','ки','синэс или',['Место','синэс'],landmark('или'));
clause('вэпо','там','вэпо','нувэ',object('нувэ'));
clause('нэкути','и','нэкути','помэр ин ил',object('помэр'),['Место','ин'],landmark('ил'));
clause('помэ','мэсуту','помэ','кити тумо',object('кити тумо'),['Количество · 2','кити'],['Имя','тумо']);
clause('тэсом','тэсом','пэсон','тэпоум',object('тэпоум'));
clause('пэсон','то','пэсон','тэ а роки лу эт',...returnFrame);
for (const [verb,role,left,right] of [
  ['рупэс','Замена','санак','саток'], ['лирок','К чему подключают','тукэра','пибом']
]) {
  clause(verb,'и',verb,left+' куа '+right,object(left),[role,'куа'],landmark(right));
  clause(left,'и',verb,right+' куа '+left,object(right),[role,'куа'],landmark(left));
}

for (const [word, [verb,head]] of Object.entries({
  току:['пэнос','тулэ'], кавэ:['тавэр','мэтар'], тикос:['мэтэл','сутэм'],
  ларос:['тукин','мэтар'], мэтан:['пэтис','лупор'], тусанэ:['пэтис','нупан'],
  нивэ:['толус','табус'], мабан:['лэпу','вэвар'], мулом:['мэтэл','вакуба'],
  рэмэ:['тиром','комэ'], лурэ:['тути','тумэр'], калус:['тукин','кумо'],
  куто:['пунар','вэмаур'], вэрос:['пэтис','рувэри'], бонис:['пэнос','тулэ'],
  тисэк:['пэнос','тулиум'], лэвис:['тиром','турэ'],
  молэс:['вэл','мабэр'], малис:['лэпу','ир'], мэнат:['лэпу','вэвар'],
  мэкун:['пэнос','мэсэр'], восэр:['мэтэл','набум'], бакум:['тукин','пулэ'],
  висук:['пи','ватис'], панис:['тукин','сув'], пэлос:['пи','бавик'], палэк:['пи','вобик'],
  лату:['ро','тум'], баман:['пи','вабон'], висубэ:['лэпу','тулиур'], мэнэр:['вэл','вэвар'],
  путэву:['пэнос','мэсэр'], рэвон:['пунар','бирэпу'], тэсак:['тукин','мэтар'],
  тусало:['пунар','бамис'], бэрипу:['пэтис','бипунум'], нисэку:['пэнос','тулэ'],
  лэрэ:['ро','тум'], тусом:['тукин','вус'], лумус:['ро','тумэр'], нэсак:['лэпу','вэвар'],
  нолис:['пэнос','мэсэр'], минэр:['лэпу','тулиур'], кунол:['лэпу','манот'],
  ваном:['пи','нопуво'], вокум:['пи','вэви'], рибун:['тувэл','бэрус'],
  рэто:['пи','суно'], топику:['тукин','тосу'],
  тарон:['тукин','лэкипо'], пувил:['тукин','сутэм'], туси:['бэкис','пибэр'],
  лаку:['пи','сэтус'], ритапу:['ро','рупик'], миван:['лэпу','вэвар'], тувэру:['пэтис','нипэс'],
  павун:['пи','волут'], тонис:['тукин','тэпу'], нутан:['пэтис','вэви'],
  мэбэс:['вэл','вэвар'], ливос:['лэпу','тулиур'],
  тэбос:['тиром','кувот'], рэнэс:['тувэл','литук'], кусэн:['тувэл','толэр'],
  лопак:['пи','суно'], бэтапо:['пи','сутаки'], вэмо:['пунар','кунон'], лавут:['тувэл','лурат'],
  побил:['пэнос','мэсэр'], нипул:['пэтис','тапул'], тэбэр:['тиром','лапэс'],
  нисот:['пэнос','тулэ'], тэсон:['пэнос','сэпони'], пэбот:['ву','васик'], тэбик:['тукин','мэту'],
  викан:['лэпу','вэвар'], нусик:['нум','ил'], мулис:['лэпу','тулиур'],
  памус:['тувэл','бэрус'], бусу:['мэтэл','нэтос'],
  ватан:['тувэл','лэмун'], лабук:['тиром','лису'], босу:['пэнос','бипунум'], сэвос:['пи','вунос'],
  сутаво:['пи','ти'], рэкил:['кунус','кубонэ'], нэвик:['рэтан','са'], нупэр:['бис','биром'],
  випэк:['тувэл','тапул'], вупул:['тиром','рувэри'],
  лакот:['тувэл','лоран'], рэсуми:['пи','рури'], микон:['тукин','туми'],
  тикан:['пи','кам'], тукабо:['пи','кам'],
  барэс:['пэнос','типубо'], лобун:['тувэл','лоран'], сурэ:['тиром','тинэс']
})) {
  const phrase = word + ' ' + head;
  clause(word,'и',verb,phrase,object(phrase),property(word),['Имя',head]);
}

const adverb = word => ['Обстоятельство',word];
const time = word => ['Время события',word];
testObjects({
  тути:'тупа тупол тупэн тибон турибэ тутал тупоси туроми тубом турику танэс таунис тубис тобум тапоки',
  тувэл:'ритис випукэ тувипо вэбилэ нурэсу бавонам вэписри',
  тиром:'кутэ марок тувикэ ротанам пуломам луватури',
  пи:'вопу сарук булис локос сунику тавапо локосам вумакуам нобатуам',
  тукин:'субар супим купэро мэтарам', кунус:'сутира', рэтан:'сэпубо',
  вэл:'випорам мабэрам', кусил:'лирэам', лэпу:'кусилур вунопуам',
  лэром:'пэтанам мэватуам', мэтэл:'лумусал сэсуам', пэнос:'лусопуам', ро:'ратуам'
});
clause('топу','и','тувэл','тумо си топу',object('тумо си топу'),['Что принадлежит','тумо'],['Владелец','си топу']);
clause('вэкато','и','вэкато','вабупоам',object('вабупоам'));
clause('вилэс','ила','вилэс','малон ин там',object('малон'),['Место','ин'],landmark('там'));
clause('суколэ','ила','суколэ','тив',object('тив'));
clause('руват','и','ки','руват',adverb('руват'));
testObjects({
  тувэл:'сэпути саром сутонэ сукопи вэтуви сэбом рипэс курита бикута типони рэкибу рамис саромам',
  тиром:'сакон сипову субирэ пувобу силус сэбус сутибу болэс мэвэм лакипу мисак топо вибосам лакисам туранам ласомам минокри топоам',
  пи:'вукэр куру ламупо бапэрам наполэам', кунус:'пунитэ бокусо пулан сэмак',
  лэпу:'пирон литис кули мопу литисам кулиам мопуам', мил:'кумул',
  тавэр:'рамисам рупанри рэтанри', пэнос:'кулосам'
});
testObjects({
  лэпу:'киранурам тувэлурам мэтэлурам кусилурам биросурам вэмаурам тулиурам тусэурам',
  пэнос:'тулиумам бипунумам мэкэсумам мэбариам мэпэнриам',
  тавэр:'туло тулоам тэпоумам кунусриам', тиром:'кису каван тутиумам',
  пэтис:'тонук', тути:'румапу', пунар:'кумоам тэлонивам', ро:'бэкисриам', рис:'нэрэриам'
});
clause('тувори','и','тувори','вэви',object('вэви'));
clause('бусэр','и','бусэр','мэватуам эн ламупо куа там',object('мэватуам'),
  ['Источник','эн'],landmark('ламупо'),['Направление','куа'],landmark('там'));
clause('тэсэр','и','тэсэр','туку',object('туку'));
clause('кувис','и','тули','тулэ кувис бипо',object('тулэ'),adverb('кувис'),landmark('бипо'));
clause('лупу','и','киран','лупу вэмаур',adverb('лупу'),landmark('вэмаур'));
clause('нуку','и','ки','нуку бипо',adverb('нуку'),landmark('бипо'));
clause('лурос','и','киран','лурос пур',time('лурос'),landmark('пур'));
clause('лэсик','и','ки','лэсик там на тив',adverb('лэсик'),landmark('там'),['Соединение','на'],landmark('тив'));
clause('микапо','и','микапо','куа бэ',['На чём сосредотачиваются','куа'],landmark('бэ'));
clause('мупор','и','мупор','лэм тутиум',topic,landmark('тутиум'));
clause('тикот','и','тикот','симис эн сурон',object('симис'),['От чего отличают','эн'],landmark('сурон'));
clause('нувапо','вунос','нувапо','ил',object('ил'));
clause('кавэу','и','пэнос','тасонам кавэу',object('тасонам'),adverb('кавэу'));
clause('нисоту','и','мит','нисоту',adverb('нисоту'));
clause('лэсан','и','мэтэл','вус лэсан вакуба',object('вус'),adverb('лэсан'),landmark('вакуба'));
clause('бэпул','и','ки','бэпул тэлонив',['Место','бэпул'],landmark('тэлонив'));
for (const [word,verb] of Object.entries({мэсо:'киран',тубэ:'роки',рэми:'киран',тисэку:'мит'}))
  clause(word,'и',verb,word,adverb(word));
for (const [word,verb,target] of [['вапок','пэнос','тасон'],['лувэ','рэку','мэтар'],['тэку','тувэл','поли']])
  clause(word,'и',verb,target + ' ' + word,object(target),adverb(word));
for (const word of ['локу','лэпэс']) clause(word,'и','роки',word,time(word));
clause('морэ','и','пэнос','морэ тасон',object('морэ тасон'),['Количество','морэ'],['Имя','тасон']);
clause('лэпо','и','пэнос','лэпо кити тасон',object('лэпо кити тасон'),
  ['Приблизительно','лэпо'],['Количество · 2','кити'],['Имя','тасон']);
clause('пору','и','мэтэл','вус, пору вакуба',object('вус'),['Пример',', пору'],['Пример','вакуба']);
clause('вавэ','и','сум','мупу вавэ',object('мупу'),adverb('вавэ'));
clause('ратэс','и','тули','тулэ ратэс',object('тулэ'),adverb('ратэс'));
clause('нилом','и','ри','нилом',adverb('нилом'));
clause('сирос','и','мит','сирос',adverb('сирос'));
clause('пувэ','ти','вукон','пувэ',adverb('пувэ'));
clause('лэрэу','и','мил','бунэс лэрэу',object('бунэс'),adverb('лэрэу'));
clause('лэкэр','и','лэкэр','лан а',adverb('лан'),landmark('а'));
clause('сапэр','и','ки','сапэр там',['Место','сапэр'],landmark('там'));
clause('тусому','и','ки','тусому',adverb('тусому'));
clause('тонису','и','ки','тонису',adverb('тонису'));
clause('кунолу','и','киран','кунолу',adverb('кунолу'));
clause('бонису','и','мит','бонису',adverb('бонису'));
for (const word of ['мэнос','бэбон'])
  cases.push({word,text:word+', и роки.',
    roles:[adverb(word),['Действующее лицо','и'],['Сказуемое','роки']]});
assert.deepEqual(new Set(cases.map(c=>c.word)),new Set(entries.keys()),'Every addition needs a sentence');
assert.equal(cases.length,entries.size);
assert.equal(new Set(cases.map(c=>c.text)).size,entries.size,'Use a distinct example for every addition');

const invalid = [
  'и пэнос морэ.', 'и пэнос морэ вэварам.', 'и пэнос лэпо.', 'и пэнос лэпо кити тиам.',
  'и мэтэл вус, пору.', 'и мэтэл вус пору.', 'и ки лэсик там.', 'и ки лэсик там на.',
  'и тули тулэ кувис.', 'и ри тисэку.', 'и пэнос тисэк.', 'и пэнос ви тисэку.',
  'и пэнос кити вэварам.', 'и пунар.', 'и вукон вакуба.',
  'и мэпу.', 'и мэпу а куа о.', 'и рибапо куа а.', 'и рибапо тулэ куа.',
  'и мэрис тэ и лу эт.', 'и пэнос кити тасонам.', 'и нум восэр.',
  'и бивос.', 'и пубарэ.', 'и кэнис.', 'и пунат там.', 'и пунат куа.', 'и мэпэн там.',
  'и пэнос кити бамисам.', 'и пэнос нисэку.', 'мэнос, и.', 'и рувэ ви.', 'и ру вэви.',
  'и ровун там.', 'и кэрот.', 'и каман.', 'и рэтан.', 'и нэрук.', 'то мэво.',
  'то мэво тэ ила лу эт.', 'и пи кити супоам.', 'и ри лэрэу.', 'и лэпу нэсак.',
  'бэбон, и.', 'и роки бэбон.',
  'и сэкур.', 'и тусэ.', 'и корус.', 'и рулак.', 'и ронат.', 'и субоми.',
  'и лэкэр лан.', 'и ки сапэр.', 'и ри тусому.', 'и пи кити бупонам.', 'и пэнос пувил.',
  'и миполу.', 'и супир.', 'и вэпис.', 'и буван а.', 'виком витус ам.', 'мупу нэсу лунус.',
  'и тэбун.', 'и тэмис.', 'и тэмис ил.', 'и тэбун лэм тэ а лу эт.',
  'и тэбун лэм.', 'и тэбун а.', 'и тэмис тэ а лу эт.', 'и тэмис лэм.',
  'и ри тонису.', 'и пи кити викомам.', 'и вэл мэбэс.',
  'и килот.', 'и кобон.', 'и нэлэр.', 'и мэки.', 'ил налут вэс.', 'и вэпук суно.',
  'и кубир вэс.', 'и кубир ин пулэ.', 'и кубир вэс ба пулэ.', 'вэс сэ кубир.',
  'тувос лавок а.', 'то лавок.', 'то лавок эн.', 'то сэ лавок.', 'то лавок эн тэ а лу эт.',
  'и ки синэс.', 'и ки синэс а.', 'и ки синэс лопак.', 'и пэнос кити кулаам.', 'и пи кити конэрам.',
  'и мэбиру.', 'и рэбат.', 'и руком.', 'и посэко.', 'там вэпо.', 'там вэпо куа нувэ.',
  'и нэкути ин ил.', 'мэсуту помэ.', 'нупо нумок бипо.', 'то пэсон.', 'то пэсон тэ а лу эт.',
  'и рупэс санак.', 'и рупэс куа саток.', 'и рупэс санак куа.', 'и рупэс санак эн саток.',
  'и лирок тукэра.', 'и лирок куа пибом.', 'и лирок тукэра куа.', 'и лирок тукэра эн пибом.',
  'и пи кити вабонам.', 'и ри кунолу.', 'и пэнос нисот.',
  'и микапо.', 'и микапо эн бэ.', 'и микапо куа.', 'и сэ микапо куа мон.',
  'и мупор.', 'и мупор куа тутиум.', 'и тикот симис.', 'и тикот эн сурон.', 'симис сэ тикот.',
  'и тикот симис куа сурон.', 'и кулэр.', 'и рэкону.', 'и соват.', 'и лорик.', 'и лувату.',
  'и кубэна.', 'и нувапо.', 'и паку.', 'и вэми а.', 'и пи кити сунэтам.',
  'и вилэс.', 'и вэкато.', 'и суколэ.', 'и вилэс ин тив.', 'и сэ вилэс ир.',
  'и суколэ ин тив.', 'и ми тэ вэкато эт.', 'ила вэл кити випорам.',
  'и тувори.', 'и тувори куа там.', 'и тувори вэви куа там.',
  'и бусэр.', 'и тэсэр.', 'и ми тэ тэсэр эт.', 'и бусэр куа там.', 'и тэсэр бупат куа там.',
  'и бусэр мэватуам куа там эн тив.', 'и бусэр мэватуам ки.', 'эмкуа а бусэр мэватуам куа там?'
];

const source = readFileSync(resolve(root,'Атлас/data.js'),'utf8').trim();
const {words,en} = JSON.parse(source.replace(/^window\.LAIU = /,'').replace(/;$/,''));
assert.equal(Object.keys(words).length,1916);
for (const [word,{group,ru,en:english,base}] of entries) {
  assert.equal(words[word]?.group,group,word);
  assert.equal(words[word].d,ru,word);
  assert.equal(en[word],english,word);
  if (base !== '—') assert.equal(words[word].base,base,word);
}
const labels = {
  'Действующее лицо':'Actor', 'Сказуемое':'Predicate', 'Прямое дополнение':'Direct object',
  'Что принадлежит':'What is owned', 'Владелец':'Owner',
  'Признак':'Property', 'Имя':'Noun', 'Ориентир':'Landmark', 'Получатель':'Recipient',
  'Время события':'Event time', 'Обстоятельство':'Adverbial', 'Место':'Place', 'Источник':'Source',
  'Пример':'Example', 'Количество':'Quantity', 'Количество · 2':'Quantity · 2',
  'Приблизительно':'Approximately', 'Соединение':'Conjunction', 'Направление':'Destination',
  'Содержание':'Content', 'Время сказуемого':'Predicate tense', 'Рамка закончена':'End of frame',
  'О чём речь':'Topic', 'От чего зависит':'Depends on',
  'Замена':'Replacement', 'К чему подключают':'Connection target',
  'На чём сосредотачиваются':'Focus of attention', 'От чего отличают':'What it is distinguished from'
};

const errors = [];
async function audit(browser, lang) {
  const page = await browser.newPage({offline:true});
  page.on('pageerror', err => errors.push([lang,err.message]));
  page.on('requestfailed', req => errors.push([lang,req.url()]));
  page.on('request', req => {
    if (!/^(file|data):/.test(req.url())) errors.push([lang,req.url()]);
  });
  const english = lang === 'en';
  const display = text => english
    ? text.replace(/[аэиоупбтквсмнрл]/gu,c => 'aeioupbtkvsmnrl'['аэиоупбтквсмнрл'.indexOf(c)]) : text;
  const cards = Object.entries(words).map(([word,d]) => {
    const gloss = english ? en[word] : d.d;
    assert.ok(gloss,word);
    return {word,term:display(word),gloss:display(gloss),group:english ? en[d.group] : d.group};
  });
  const samples = cases.map(({word,text,roles}) => ({
    word,text:display(text),roles:roles.map(([role,span])=>[english ? labels[role] : role,display(span)])
  }));
  await page.goto(url('Тетрадь.html',lang)+'#strong');
  const list=page.locator('#results p');
  assert.equal(await list.count(),19);
  assert.equal(await page.locator('#results .listen').count(),19);
  assert.ok(await page.locator('#tone').isVisible());
  await page.fill('#meaning',english?'strong profanity':'мат');
  assert.equal(await list.count(),7);
  await page.fill('#meaning',english?'admiration':'восхищение');
  assert.equal(await list.count(),1);
  assert.equal(await list.locator('code').getAttribute('data-utterance'),'бэрпо');
  await page.selectOption('#scope','0');
  assert.ok(await page.locator('#tone').isHidden());
  await page.goto(url('Письмо/Проверка.html',lang));
  for (const [word,title] of [['пувалун!',english?'Address':'Обращение'],['паксэ!',english?'Expletive':'Бранное междометие'],
      ['виспу?!',english?'Expletive':'Бранное междометие']]) {
    await page.fill('#phrase',display(word));
    await page.waitForFunction(t=>document.getElementById('syntaxTitle').textContent===t,title);
  }
  assert.equal(await page.getAttribute('html','lang'),lang);
  const inputs = await page.evaluate(async ({cards,samples,invalid,lang}) => {
    const input = document.getElementById('phrase');
    const status = () => document.getElementById('syntaxTitle').dataset.state;
    const bad = [];
    async function enter(text) {
      input.value = text;
      input.dispatchEvent(new Event('input'));
      await Promise.resolve();
      if (document.getElementById('fatal').textContent) bad.push(['input error',text]);
      if (lang === 'en') {
        for (const box of document.querySelectorAll('#syntaxPanel,#totals,#items')) {
          const attrs = [...box.querySelectorAll('[title],[aria-label]')].map(n=>n.title+' '+n.ariaLabel);
          if (/[а-яё]/iu.test([box.textContent,...attrs].join(' '))) bad.push(['untranslated',text]);
        }
      }
    }
    for (const {word,term,gloss} of cards) {
      await enter(term);
      const items = document.querySelectorAll('#items li');
      const li = items[0], a = li?.querySelector('a');
      // Opening/closing frame markers are words but are incomplete when entered alone.
      const incomplete = word === 'тэ' || word === 'эт';
      if (items.length !== 1 || li.querySelector('button')?.textContent !== term ||
          li.querySelector('p')?.textContent !== gloss || !!li.querySelector('.error') !== incomplete ||
          !a || decodeURIComponent(a.hash.slice(1)) !== word ||
          !decodeURIComponent(a.pathname).endsWith('/Атлас/index.html') ||
          new URL(a.href).searchParams.get('lang') !== lang) bad.push(['word card',word,li?.textContent]);
    }
    for (const {word,text,roles} of samples) {
      await enter(text);
      const buttons = [...document.querySelectorAll('#syntax .roles button')];
      const actual = buttons.map(b => [b.querySelector('small')?.textContent,b.querySelector('span')?.textContent]);
      if (status() !== 'ok' || document.querySelector('#items .error') ||
          JSON.stringify(actual) !== JSON.stringify(roles)) {
        bad.push(['sentence',word,text,status(),roles,actual]);
        continue;
      }
      for (const [index,button] of buttons.entries()) {
        button.click();
        if (input.value.slice(input.selectionStart,input.selectionEnd) !== actual[index][1])
          bad.push(['selection',word,actual[index]]);
      }
    }
    for (const text of invalid) {
      await enter(text);
      if (status() !== 'outside' || document.querySelector('#items .error'))
        bad.push(['invalid combination of known words',text,status()]);
    }
    return bad;
  },{cards,samples,invalid:invalid.map(display),lang});
  errors.push(...inputs.map(issue=>[lang,...issue]));

  await page.goto(url('Атлас/index.html',lang));
  assert.equal(await page.getAttribute('html','lang'),lang);
  const atlas = await page.evaluate(cards => {
    const find = document.getElementById('find'), bad = [];
    for (const {word,term,group,gloss} of cards) {
      find.value = term;
      find.dispatchEvent(new Event('input'));
      const first = document.querySelector('#results .row');
      // Exact spelling wins even when another entry has that spelling as its gloss.
      const meaning = gloss.replaceAll('`','');
      if (first?.dataset.id !== word || first.querySelector('strong')?.textContent !== term ||
          first.querySelector('em')?.textContent !== group || first.querySelector('small')?.textContent !== meaning) {
        bad.push(['exact search',word,first?.dataset.id,first?.textContent]);
        continue;
      }
      first.click();
      const head = document.querySelector('#inspector .head');
      if (head?.querySelector('h2')?.firstChild?.textContent.trim() !== term ||
          head.querySelector('p')?.textContent !== meaning ||
          head.querySelector('[data-utterance]')?.dataset.utterance !== word)
        bad.push(['atlas card',word,head?.textContent]);
    }
    return bad;
  },cards);
  errors.push(...atlas.map(issue=>[lang,...issue]));
  await page.close();
  console.log(lang, cards.length, 'word cards and Atlas lookups,', samples.length,
    'sentences,', invalid.length, 'negative controls,',inputs.length + atlas.length,'differences');
}

const browser = await chromium.launch({channel:'chrome',headless:true});
try {
  for (const lang of ['ru','en']) await audit(browser,lang);
  assert.equal(errors.length,0,JSON.stringify(errors.slice(0,20),null,2));
} finally {
  await browser.close();
}
