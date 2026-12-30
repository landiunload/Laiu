// Integrate with the released bilingual keyboard, dictionary and grammar.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import vm from 'node:vm';
import {fileURLToPath} from 'node:url';

const root = resolve(process.argv[2] || 'docs');
const context = vm.createContext({window:{},document:{documentElement:{},readyState:'loading',addEventListener(){}},
  URLSearchParams,location:{search:''}});
function run(path){ vm.runInContext(readFileSync(path,'utf8'),context,{filename:path}); }
for (const name of ['laiu.js','Атлас/data.js']) run(resolve(root,name));
const page = readFileSync(resolve(root,'Письмо/Проверка.html'),'utf8');
for (const [,name] of page.matchAll(/src="((?:short_seams|input_[a-z_]+)\.js)"/g)){
  if(name !== 'input_page.js') run(resolve(root,'Письмо',name));
}
for (const name of ['lia_coach.js','lia_local.js']) run(fileURLToPath(new URL(name,import.meta.url)));
const {LAIU, LiaCoach, LiaLocal} = context.window;
const {inspect} = LiaCoach.prepare();
function chat(history, user){
  const report = inspect(user,history.at(-1)?.text || '');
  const answer = LiaLocal.reply(report.text,history,report);
  return {...answer,user:report.text,expanded:report.expanded,state:report.state};
}

const checked = new Set();
function turn(history, user, expected, kind){
  const row = chat(history,user);
  assert.equal(row.text,expected,user);
  if(kind) assert.equal(row.kind,kind,user);
  assert.ok(row.ru && row.en,user);
  assert.doesNotMatch(row.en,/[а-яё]/iu,user);
  assert.equal(inspect(row.text,row.user).state,'ok',row.text);
  for(const token of row.text.match(/[а-яё]+/giu)) assert.ok(Object.hasOwn(LAIU.words,token),token);
  checked.add(row.text);
  history.push(row);
  return row;
}

for(const question of ['и ми но?', 'и мил а?', 'ла?', 'мали?']){
  assert.equal(chat([{text:'а ми мит лэм то эм?'}],question).kind,'repair',question);
}
turn([], 'эмир мит?', 'и мит.', 'persona');
const conversation=[];
turn(conversation,'мали.','мали. эмас а мил?','hello');
turn(conversation,'nepu.', 'эмри а мил нэпу?', 'follow');
turn(conversation,'эмас и мил?', 'нэпу.', 'memory');
turn(conversation,'малу.', 'и ри мабан.', 'thanks');
turn(conversation,'и ри мэринэ.', 'и ри тоу. а ми мит лэм то эм?', 'support');
turn(conversation,'ла.', 'и бис а. мо мит.', 'support');
turn(conversation,'и ли мил биван.', 'эмас а мил?', 'follow');
turn(conversation,'эмас и ли мил?', 'биван.', 'memory');
turn(conversation,'и ли мил биван эм?', 'ла.', 'memory');
turn(conversation,'и мил биван эм?', 'ли.', 'memory');
turn(conversation,'эмас и мил?', 'нэпу.', 'memory');
turn(conversation,'эмбо и ри?', 'и ли та.', 'unknown');
turn(conversation,'и ри ин тив.', 'и бис а.');
turn(conversation,'эмбо и ри?', 'тив.', 'memory');
turn(conversation,'тумлу и роки лу.', 'и бис а.');
turn(conversation,'эмлу и роки лу?', 'тумлу а роки лу.', 'memory');
turn(conversation,'а мил ну эм?', 'и мил ну.', 'preference');
turn(conversation,'и мил бимосу.', 'эмри а мил бимосу?', 'follow');
turn(conversation,'випику.', 'випику ри вэви.', 'knowledge');
turn(conversation,'мали, эмбо ри?', 'и ри тоу.', 'persona');
turn(conversation,'и ми но.', 'ал мэмиам куа а!', 'night');

const tale=[];
const first = turn(tale,'а мо мит мэра куа и.',
  'ви вумипо пи ну. вумипо ми вэл ну. ну ри бо тив.', 'story');
turn(tale,'малэ, мо ролу мит то.', first.text, 'repeat');
turn(tale,'мо мит мэра куа и.',
  'вумипо му нобипу куа ну. ну но ба нобипу. ариам пунар вумипо.', 'story');

const recall = (question, users) => LiaLocal.reply(question,users.map(user=>({user})),{}).kind;
for(const user of ['и мил ну эм?', 'а мил ну.', 'и мил ло ну.', 'и мил лу ну.', 'ии мил ну.',
                     'и ми тэ и мил ну эт.', '«и мил ну.»', 'и мил ну. и мил тив.', 'ну.', 'и ли мил ну.']){
  assert.equal(recall('эмас и мил?', [user]), 'unknown', user);
}
assert.equal(recall('и мил ну эм?', ['и мил ну.','и ли мил ну.']), 'repair');
assert.equal(recall('эмас и мил?', ['и мил ну.', 'и мил нэпу.']), 'repair');
assert.equal(recall('эмас и мил ло?', ['и мил ло ну.']), 'memory');
assert.equal(recall('эмас и мил?', []), 'unknown');
assert.equal(recall('эмбо и ри?', ['и ки куа тив.']), 'unknown');
assert.equal(recall('эмкуа и ки?', ['и ки куа тив.']), 'memory');
assert.equal(recall('эмас и пи?', ['и пи ли ам ир.']), 'unknown');
assert.equal(LiaLocal.reply('и мил ну эм?', [{user:'и мил ну.',state:'unknown'}],{}).kind,'unknown');
assert.equal(LiaLocal.reply('qwerty',[],{state:'unknown'}).kind,'repair');
run(fileURLToPath(new URL('lia_frames.js',import.meta.url)));
const express=(subject,verb,object,mood='say')=>context.window.LiaFrames.realise({
  frames:[{subject,verb,object,mood}]
},inspect);
for(const [fields,text,ru,en] of [
  [['I','love','music'],'и мил бимосу.','Я люблю музыку.','I love music.'],
  [['I','love','moon','deny'],'и ли мил ну.','Я не люблю луну.','I do not love the moon.'],
  [['you','like','tea','why'],'эмри а мил нэпу?','Почему ты любишь чай?','Why do you love tea?'],
  [['you','see','stars','ask'],'а пи ариам эм?','Ты видишь звёзды?','Do you see stars?'],
  [['kitten','drink','water'],'вумипо нум ил.','Котёнок пьёт воду.','A kitten drinks water.'],
  [['moon','be','beautiful'],'ну ри сим.','Луна красивая.','The moon is beautiful.'],
  [['cat','sleep',''],'вубан но.','Кошка спит.','A cat sleeps.']
]){
  const made=express(...fields);
  assert.deepEqual([made.text,made.ru,made.en],[text,ru,en]);
}
assert.match(express('sea','be','blue').ru,/синее/);
for(const terms of [['you','like','tea'],['I','like','unknownword'],['moon','be','beautiful','wrong'],
  ['moon','be','moon'],['cat','be','dumbass'],['cat','love','<script>'],['I','do not like','music']]){
  assert.throws(()=>express(...terms),/no supported meaning/);
}
const {realise,focusOf}=context.window.LiaFrames;
assert.equal(focusOf('и мил ну.'),'ну');
for(const s of ['«ну»','и мит тэ и мил ну эт.','и ли мил ну.','и мил ну на нувэ.'])assert.equal(focusOf(s),'');
const reason=quality=>realise({reaction:'describe',quality,frames:[{}]},inspect,'эмри ну ри сим?');
assert.throws(()=>reason('beautiful'),/no supported meaning/);
assert.equal(reason('calm').text,'и тэпо тэ ну ри сим эт риа ну ри мэнат.');
assert.equal(reason('calm').partial,true);
assert.match(reason('calm').en,/I think the moon is beautiful because the moon is calm/);
const schema=JSON.parse(readFileSync(new URL('lia_schema.json',import.meta.url)));
for(const quality of schema.properties.quality.enum){
  const thought=realise({reaction:'describe',quality,frames:[{}]},inspect,'мо мит лэм нувэ.');
  assert.match(thought.text,/^нувэ ри /);
  assert.equal(inspect(thought.text).state,'ok');
}
const replyTo=(line,reaction,...frames)=>realise({reaction,quality:'warm',
  frames:frames.map(([subject,verb,object,mood])=>({subject,verb,object,mood}))},inspect,line);
const tea=replyTo('и нум нэпу.','describe',['I','love','tea','say'],['you','drink','tea','ask']);
assert.equal(tea.text,'и мил нэпу.');
assert.ok(!tea.en.includes('drink'));
const askWhy=replyTo('и нум нэпу.','other',['you','drink','tea','why']);
assert.equal(askWhy.text,'эмри а нум нэпу?');
const garden=replyTo('и ки лу куа тив.','describe',['you','walk to','garden','ask'],['I','hear','rain','say']);
assert.doesNotMatch(garden.text,/а ки куа тив эм|и би нупан/);
assert.throws(()=>replyTo('эмас а пи?','other',['I','see','stars','say']),/no supported meaning/);
assert.equal(replyTo('а мил бимосу эм?','describe',['I','love','music','say']).text,'и мил бимосу.');
const direct=LiaLocal.reply('а мил нусат эм?',[],inspect('а мил нусат эм?'));
const winter=realise({reaction:'describe',quality:'cold',frames:[
  {subject:'you',verb:'love',object:'winter',mood:'ask'}
]},inspect,'а мил нусат эм?',direct);
assert.equal(winter.text,'и мил нусат. нусат ри нар.');
assert.equal(winter.en,'I love winter. Winter is cold.');
assert.throws(()=>realise({reaction:'other',frames:[
  {subject:'I',verb:'love',object:'winter',mood:'deny'}
]},inspect,'а мил нусат эм?',direct),/no supported meaning/);
assert.match(replyTo('а мо мит лэм купива.','describe',['I','love','machine','say']).text,/^купива ри /);
assert.equal(express('you','imagine','a poem','ask').en,'Do you imagine a poem?');
console.log('Lia offline ·',checked.size,'distinct replies with the course parser · polarity, place, time, ambiguity and reset');
