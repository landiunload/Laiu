// Exercise the teacher against the actual course keyboard, dictionary and grammar.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import vm from 'node:vm';
import {fileURLToPath} from 'node:url';

const root=resolve(process.argv[2]||'docs');
const context=vm.createContext({window:{},document:{documentElement:{},readyState:'loading',addEventListener(){}},
  URLSearchParams,location:{search:''}});
function run(path){vm.runInContext(readFileSync(path,'utf8'),context,{filename:path})}
const page=readFileSync(resolve(root,'Письмо/Проверка.html'),'utf8');
for(const filename of ['laiu.js','Атлас/data.js'])run(resolve(root,filename));
for(const [_,name] of page.matchAll(/src="((?:short_seams|input_[a-z_]+)\.js)"/g)){
  if(name!=='input_page.js')run(resolve(root,'Письмо',name));
}
run(fileURLToPath(new URL('./lia_coach.js',import.meta.url)));
const {inspect}=context.window.LiaCoach.prepare();

for(const typo of ['туусар','саавак','кээс']){
  const r=inspect(typo+'.');
  assert.ok(r.fixes.every(f=>!/(?:тусар|савак|кэс)/u.test(f.text)),typo);
}
assert.ok(inspect('и пи ли ам ир.').notes.some(([ru])=>ru.includes('не все')));
assert.ok(!inspect('и ли пи ас ли ам ир.').notes.some(([ru])=>ru.includes('не все')));
const tests=[
  ['i miil.', 'и ми ил.'],
  ['i mi nepuu.', 'и ми нэпу.'],
  ['i mi puli pu.', 'и ми пулипу.'],
  ['i mi pulippu.', 'и ми пулипу.'],
  ['i mi pulipu u.', 'и ми пулипуу.',false],
  ['i mi puliup.', 'и ми пулипу.'],
  ['и нум непу.', 'и нум нэпу.'],
  ['i ki il.', 'и ки куа ил.'],
  ['и ки ил.', 'и ки ин ил.'],
  ['и ки ил.', 'и ки эн ил.'],
  ['i lu ki.', 'и ки лу.'],
  ['i ki li.', 'и ли ки.'],
  ['i mu il a.', 'и му ил куа а.'],
  ['i pi i.', 'и пи сии.'],
  ['а сим?', 'а ри сим эм?'],
  ['a ki?', 'а ки эм?'],
  ['mali i ki.', 'мали, и ки.'],
  ['и пи вумипо ви.', 'и пи ви вумипо.'],
];
for(const [raw,want,yes=true] of tests){
  const r=inspect(raw);
  assert.notEqual(r.state,'ok',raw);
  assert.equal(r.fixes.some(x=>x.text===want),yes,JSON.stringify(r));
  for(const fix of r.fixes){
    assert.equal(inspect(fix.text).state,'ok',fix.text);
    assert.ok(fix.ru && fix.en);
    assert.doesNotMatch(fix.en,/[а-яё]/i);
  }
  assert.ok(r.notes.length,raw);
}
for(const [q,a,full] of [
  ['эмлу а роки лу?', 'tumlu.', 'тумлу и роки лу.'],
  ['a pi as i em?', 'li.', 'и ли пи ас а.'],
  ['эмкуа а ки лу?', 'tiv.', 'и ки лу куа тив.'],
  ['эМАС а НУМ?', 'нэпу.', 'и нум нэпу.'],
  ['', 'u nonki lo.', 'у нэо ки ло.'],
]){
  const r=inspect(a,q);
  assert.equal(r.state,'ok',JSON.stringify(r));
  assert.equal(r.expanded,full);
  assert.equal(r.fixes.length,0);
}
for(const [raw,state] of [
  ['mali','ok'],['ii ki.','ok'],['i ki.','ok'],['mali, i ki.','ok'],
  ['а пи и эм?','ok'],['i pi li am ir.','ok'],['a pi as e em?', 'ok'],
  ['i mit te «a ki em?» et.', 'ok'],['и ми ‹Nora›.', 'outside'],
  ['mali i mi nepu?', 'outside'],['и ки. и миил.', 'unknown'],
  ['ла.', 'context'],['тив.', 'context'],['и ми.','outside'],
  ['???','invalid'],['', 'invalid'],['и\u200b ки','invalid'],['и'.repeat(4097),'invalid'],
  [null,'invalid'],[{},'invalid']
]){
  const r=inspect(raw);
  assert.equal(r.state,state,JSON.stringify(r).slice(0,250));
  for(const [ru,en] of r.notes){
    assert.ok(ru&&en);
    assert.doesNotMatch(en,/[а-яё]/i);
  }
  if(state==='ok' || state==='invalid')assert.equal(r.fixes.length,0,raw);
}
assert.equal(inspect('MƐLI ‹Lia›, A pi NU em?').text,'мэли ‹Lia›, а пи ну эм?');
assert.notEqual(inspect('и ки.').text,inspect('ии ки.').text);
assert.equal(inspect('i ki.').words.join(' '),'и ки');
assert.equal(inspect('и ки. и ки.').words.join(' '),'и ки');
assert.equal(inspect('и ми ил.').shorter,'');
assert.equal(inspect('i mi il.','emas a mi?').shorter,'ил.');
assert.equal(inspect('тумло.','эмлу а роки лу?').state,'context');
assert.equal(inspect('тумло.','эмлу а роки лу?').expanded,'');
assert.equal(inspect('и мит тэ «и миил.» эт.').fixes.length,0);
assert.equal(inspect('тумлу.','эмлу а ки лу? эмлу а роки лу?').expanded,'');
assert.equal(inspect('и ми. и ки.').state,'outside');
assert.ok(inspect('а пи и эм?').notes.some(([ru])=>ru.includes('«ас»')));
assert.ok(inspect('ии ки.').notes.some(([ru])=>ru.includes('«ии»')));

// Preserve every established spelling and its keyboard equivalent, including
// the six longer pronouns. A single noun may need a question, not a rewrite.
const atlas=context.window.LAIU;
assert.equal(Object.keys(atlas.words).length,2168);
assert.equal(Object.keys(atlas.words).filter(context.window.LiaCoach.restricted).length,25);
assert.equal(context.window.LiaCoach.restricted('тусарун'),true);
for(const w of Object.keys(atlas.words)){
  const r=inspect(w);
  assert.notEqual(r.state,'unknown',w);
  assert.equal(r.text,w);
  assert.equal(r.fixes.length,0,w);
  assert.equal(inspect(context.window.laiuRoman(w)).text,w);
  assert.ok(r.notes.every(([ru,en])=>ru&&en&&!/[а-яё]/i.test(en)),w);
}
const workbook=readFileSync(resolve(root,'Тетрадь.html'),'utf8');
const {scenes}=JSON.parse(workbook.match(/<script type="application\/json" id="data">(.*)<\/script>/)[1]);
assert.equal(scenes.length,117);
let shared=0;
for(const [[a],[b]] of scenes){
  for(const [text,previous] of [[a,''],[b,a]]){
    const row=inspect(text,previous);
    assert.deepEqual(inspect(context.window.laiuRoman(text),context.window.laiuRoman(previous)),row);
    assert.equal(row.fixes.length,0,text);
    if(row.state==='context'){
      assert.ok(row.notes.some(([ru])=>ru.includes('«здесь»')),text);
      ++shared;
    }else assert.equal(row.state,'ok',text);
    if(row.shorter)assert.equal(inspect(row.shorter,previous).expanded,row.expanded||row.text,text);
  }
}
assert.equal(shared,2);
assert.ok(inspect('nepu').notes.some(([ru,en])=>ru.includes('чай')&&en.includes('tea')));
assert.ok(inspect('тумло.','эмлу а роки лу?').notes.some(([ru])=>ru.includes('прошл')));
assert.ok(inspect('и ми тэ').notes.some(([ru])=>ru.includes('тэ')));
assert.equal(inspect('и ми\nнэпу.').text,'и ми нэпу.');
assert.equal(inspect('и ки.','мэли ‹Lia').state,'ok');
console.log('Lia teacher · 2,168 spellings, 234 turns, role, length, repairs and context · OK');
