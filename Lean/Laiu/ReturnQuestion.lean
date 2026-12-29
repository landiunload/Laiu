import Laiu.AndYou

/-! «Мил нувэ эм? / Ли. На эм? / Ла.»
    Оба вопроса положительны. Каждый участник отвечает только за себя. -/
namespace Laiu.ReturnQuestion

open WarmTurns (History Words)
open EmotionalReplies (Turn reversed_roles)
open Particles (Answer)
open MeToo (Call)

structure Exchange where
  turn : Turn
  opening : Call
  response : Call
  follow : Call
  polarity : Answer
  content : Words
  deriving DecidableEq, Repr

def prompt (p : Words) : Words := AndYou.body false p

/-- Для одного адресата «а» в обычном вопросе можно не произносить. -/
def direct (words p : Words) : Bool :=
  words == prompt p || words == p ++ ["эм"]

def ask (call : Call) (words : Words) : Words :=
  (call.say words).dropLast ++ ["?"]

def Exchange.say (m : Exchange) (brief : Bool) : Words :=
  m.response.say [m.polarity.word] ++
    ask m.follow (if brief then WarmTurns.prompt else prompt m.content)

def statement (call : Call) (polarity : Answer) (p : Words) : Words :=
  call.say ((if polarity == .confirm then ["и"] else ["и","ли"]) ++ p)

/-- Получаем содержание из первого вопроса, до разбора «ла» или «ли».
    Между ответом и встречным вопросом обязательна граница. -/
def read (past : History) (now : Turn) (line : Words) : Option Exchange := do
  let ws ← WarmTurns.single past now
  let (opening,q) ← AndYou.question ws
  let p := (if q.head? == some "а" then q.drop 1 else q).dropLast
  guard (MeToo.licensed p && direct q p)
  let n := (line.takeWhile (· != ".")).length + 1
  let (response,a) ← MeToo.unpack (line.take n)
  let polarity ← PolarityAnswers.readAnswer a
  let (follow,next) ← AndYou.question (line.drop n)
  guard (next == WarmTurns.prompt || direct next p)
  return ⟨now,opening,response,follow,polarity,p⟩

theorem faithful {past now line m} (h : read past now line = some m) :
    ∃ earlier ws q, past = [(earlier,ws)] ∧ m.turn = now ∧
      earlier.speaker ≠ earlier.listener ∧ now.speaker = earlier.listener ∧
      now.listener = earlier.speaker ∧ now.referenceTime = earlier.referenceTime ∧
      AndYou.question ws = some (m.opening,q) ∧ direct q m.content = true ∧
      MeToo.licensed m.content = true ∧
      ∃ s t a next, line = s ++ t ∧ MeToo.unpack s = some (m.response,a) ∧
        PolarityAnswers.readAnswer a = some m.polarity ∧
        AndYou.question t = some (m.follow,next) ∧
        (next = WarmTurns.prompt ∨ direct next m.content = true) := by
  simp [read,Option.bind_eq_some_iff,guard] at h
  obtain ⟨ws,one,_,_,opening,⟨ok,q⟩,_,_,said,_,answer,_,_,asked,kind,rfl⟩ := h
  obtain ⟨earlier,hist,distinct,hs,hl,hr⟩ := WarmTurns.single_roles one
  exact ⟨earlier,ws,_,hist,rfl,distinct,hs,hl,hr,opening,q,ok,_,_,_,_,
    (List.take_append_drop _ _).symm,said,answer,asked,(Decidable.em _).imp_right kind⟩

def exchange (past : History) (now : Turn) (brief : Bool) (line : Words) : Option Words := do
  let m ← read past now line
  guard (m.say brief == line && read past now (m.say (!brief)) == some m)
  return m.say (!brief)

theorem reversible {past now brief line other} (h : exchange past now brief line = some other) :
    exchange past now (!brief) other = some line ∧
    ∃ m, read past now line = some m ∧ read past now other = some m := by
  simp [exchange,guard,Option.bind_eq_some_iff] at h
  obtain ⟨m,parsed,⟨own,back⟩,rfl⟩ := h
  exact ⟨by simp [exchange,guard,back,own,parsed],m,parsed,back⟩

theorem saved (m : Exchange) : WarmTurns.beats (m.say false) =
    WarmTurns.beats (m.say true) + WarmTurns.beats m.content := by
  have cost : Phonology.vowelBeats "на" = Phonology.vowelBeats "а" := by decide
  cases h : m.follow <;>
    simp only [Exchange.say,ask,MeToo.Call.say,h,List.dropLast_append_cons] <;>
    simp [prompt,AndYou.body,WarmTurns.prompt,WarmTurns.beats] <;> omega

def answer (m : Exchange) (last : Turn) (line : Words) : Option (Call × Answer) := do
  guard (last.reverses m.turn)
  let (call,spoken) ← MeToo.unpack line
  return (call,← PolarityAnswers.readAnswer spoken)

theorem same_answer {past now brief line other} (h : exchange past now brief line = some other)
    (last : Turn) (response : Words) :
    (read past now line).bind (answer · last response) =
    (read past now other).bind (answer · last response) := by
  obtain ⟨_,_,left,right⟩ := reversible h
  rw [left,right]

/-- Истинность двух ответов при заданной интерпретации общего сказуемого. -/
def correct (m : Exchange) (last : Turn) (reply : Answer) (p : Nat → Nat → Words → Bool) : Bool :=
  m.polarity.correct (p m.turn.speaker m.turn.referenceTime m.content) &&
    reply.correct (p last.speaker last.referenceTime m.content)

private theorem polarity (a : Answer) (b : Bool) :
    a.correct b = true ↔ b = (a == .confirm) := by
  cases a <;> cases b <;> decide

theorem independent {earlier ws now line m last endLine own reply}
    (h : read [(earlier,ws)] now line = some m)
    (k : answer m last endLine = some (own,reply)) (p : Nat → Nat → Words → Bool) :
    last = earlier ∧
    (∃ spoken, MeToo.unpack endLine = some (own,spoken) ∧
      PolarityAnswers.readAnswer spoken = some reply) ∧
    (correct m last reply p = true ↔
      p earlier.listener earlier.referenceTime m.content = (m.polarity == .confirm) ∧
      p earlier.speaker earlier.referenceTime m.content = (reply == .confirm)) := by
  obtain ⟨_,_,_,hist,ht,_,hs,hl,hr,_⟩ := faithful h
  cases hist
  simp [answer,guard,Option.bind_eq_some_iff] at k
  obtain ⟨rev,_,spoken,unpacked,_,_,rfl,rfl⟩ := k
  rw [ht] at rev
  obtain ⟨_,s,l,t⟩ := reversed_roles rev
  have roles : last = earlier := by
    cases last
    cases earlier
    simp_all only
  exact ⟨roles,⟨spoken,unpacked,by assumption⟩,by simp [correct,ht,hs,hr,roles,polarity]⟩

private def guest : Turn := ⟨1,0,4⟩
private def host : Turn := ⟨0,1,4⟩
private def past : History := [(host,["мил","ви","вумипо","эм","?"])]
private def short := ["ли",",","арун",".","вимун",",","на","эм","?"]
#guard exchange past guest true short ==
  some ["ли",",","арун",".","вимун",",","а","мил","ви","вумипо","эм","?"]
#guard (read past guest short).map (fun m => statement m.response m.polarity m.content) ==
  some ["и","ли","мил","ви","вумипо",",","арун","."]
#guard ((read past guest short).bind (answer · host ["ла","."])) == some (.plain,.confirm)
#guard ((read past guest short).bind (answer · ⟨0,1,5⟩ ["ла","."])).isNone
#guard (read (past ++ past) guest short).isNone
#guard (read past ⟨1,2,4⟩ short).isNone
#guard (read past guest ["ли","на","эм","?"]).isNone
#guard (read past guest ["ли",".","а","мил","вумипо","эм","?"]).isNone
#guard (read past guest ["ли",".","а","ли","мил","ви","вумипо","эм","?"]).isNone

end Laiu.ReturnQuestion
