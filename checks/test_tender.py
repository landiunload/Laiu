"""Independent word formation, phrase boundaries and expressive acts."""
import json
import subprocess
import unittest

import endearments
import standard
from test_core_standard import heard
from test_input_talk import ROOT, SCRIPT, sources
from test_together import inventory


def javascript(cases, body):
    source = SCRIPT.split('const talk =')[0] + body
    data = json.dumps(dict(sources=sources(), cases=cases), ensure_ascii=False)
    return json.loads(subprocess.check_output(['node', '-e', source], cwd=ROOT, timeout=70,
                                               encoding='utf-8', input=data))


class Tender(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = inventory()['words']
        # The three original coarse nouns keep their dictionary readings
        # but are not suggestions in the personal name exercise.
        cls.forms = {name: info[0] for name, info in endearments.names().items()}
        cls.picker = set(cls.forms)
        cls.forms.update({k: v['base'] for k, v in cls.words.items() if v.get('op') == '-ун'})

    def test_exact_address(self):
        forms = self.forms
        self.assertEqual(len(self.picker), 1062)
        self.assertEqual(forms.keys()-self.picker, {'тусарун', 'савакун', 'пэкатун'})
        self.assertEqual((len(forms),len(set(forms.values()))), (1065,1065))
        self.assertEqual(sum(name == root+'лун' for name,root in forms.items()), 466)
        self.assertEqual(len(forms.keys() & self.words.keys()), 33)
        bad = ['мэлун', 'пуваун', 'милун', 'мэлиун', 'вимлун', 'пувалунун', 'мэмиамун', 'вумакуамун']
        js = javascript([*forms,*bad], """
const result=cases.map(name=>{
  const term=check(name)[0];
  return [window.inputCheck.nickname(stock,name)||null, term.source||null,
          complete.recognise(check(name+'!'))?.kind||null];
});
process.stdout.write(JSON.stringify(result));
""")
        expected = [[root,'Атлас' if name in self.words else 'Грамматика','greeting']
                    for name,root in forms.items()]
        self.assertEqual(js, expected+[[None,None,None]]*len(bad))
        rows = subprocess.check_output(['lake','env','lean','-DwarningAsError=true','--run',
                                        '../checks/tender.lean'], cwd=ROOT/'Lean', timeout=90,
                                       input='\n'.join(forms.values()), encoding='utf-8')
        self.assertEqual(rows.splitlines(), ['\t'.join([s,w,s]) for w,s in forms.items()])

    def test_pause_and_length(self):
        self.assertFalse(any(heard(k) == heard(w) for k in self.forms
                             for w in self.words.keys()-self.forms.keys()))
        signatures = sorted(map(heard, self.forms))
        self.assertFalse(any(b.startswith(a) for a,b in zip(signatures,signatures[1:])))
        for transform, count in [(str, 68), (heard, 82)]:
            pool = set(map(transform,self.forms.keys() | self.words.keys()))
            new = set(map(transform,self.forms.keys() - self.words.keys()))
            def cuts(s):
                s = transform(s)
                return {(s[:i],s[i:]) for i in range(1,len(s)) if s[:i] in pool and s[i:] in pool}
            self.assertEqual(sum(bool(cuts(s)) for s in self.forms), count)
            self.assertFalse(any(set(pair) & new for w in self.words for pair in cuts(w)))
            self.assertIn(('ар','илун'), cuts('арилун'))

    def test_punctuation_keeps_the_reaction_separate(self):
        forms = ['виспу?!', 'паксэ!!!', 'виспу?', 'мупси…', 'бэрпо!!']
        js = javascript(forms, r"""
const ctx=window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact});
process.stdout.write(JSON.stringify(cases.map(form=>{
  const single=complete.recognise(check(form));
  const two=ctx.read('а мил и эм?\n'+form+' и мил а.',true,true).turns[1];
  return [single?.kind,two.rows.map(r=>[r.text,r.kind,!!r.question,r.expanded||null])];
})));
""")
        for form, item in zip(forms, js, strict=True):
            self.assertEqual(item, ['interjection', [[form,'interjection',False,None],
                                                      ['и мил а.','statement',False,None]]])

    def test_reaction_does_not_confirm_a_feeling(self):
        forms = ['виспу?! ла.', 'туско! ла.', 'ла. паксэ!', 'вимун! ла.']
        js = javascript(forms, r"""
const ctx=window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact});
process.stdout.write(JSON.stringify(cases.map(form=>{
  const reply=ctx.read('а мил и эм?\n'+form,true,true).turns[1].rows.find(r=>r.text==='ла.');
  return [reply.reading,reply.expanded||null];
})));
""")
        self.assertEqual(js, [['context',None]]*2 + [['ok','и мил а.']]*2)

    def test_exclamations_keep_their_force(self):
        forms = {word:(level,act) for word,(_,_,level,act) in standard.expletives().items()}
        forms.update({'кэс':('taboo','startle'),'вэкта':('taboo','disaster')})
        got = javascript(list(forms), """
const ctx=window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact});
const result=cases.map(word=>{
  const [one,two]=ctx.read('а мил и эм?\\n'+word+'!',true,true).turns;
  const row=two.rows[0];
  const invalid=['и пи '+word+'.',word+'ун!',word+'ам.',word+' мил а.'];
  return [row.kind,row.register,row.act,row.expanded||null,row.short||null,
          invalid.map(t=>ctx.read(t,true,true).turns[0].rows[0].reading)];
});
process.stdout.write(JSON.stringify(result));
""")
        for (word,(level,act)), reading in zip(forms.items(),got,strict=True):
            self.assertEqual(reading,['interjection',level,act,None,None,['outside']*4],word)


if __name__ == '__main__':
    unittest.main()
