import Laiu.AndYou

/-! «Эмас а ми? / Пува. А эм?» спрашивает о булочке.
    «Пува. Эмас а?» оставляет предмет для ответа собеседника. -/
namespace Laiu.PassBack

open WarmTurns (History Words)
open EmotionalReplies (Turn reversed_roles)
open MeToo (Call)
open Particles (Answer)

inductive Mode where
  | polar
  | openSlot
  deriving DecidableEq, Repr

structure Pair where
  turn : Turn
  opening : Call
  statement : Call
  question : Call
  verb : String
  item : Words
  mode : Mode
  deriving DecidableEq, Repr

def slot (verb : String) : Words := ["эмас","а",verb]

def Pair.claim (m : Pair) (brief : Bool) : Words :=
  if brief then m.item else ["и",m.verb] ++ m.item

def Pair.ask (m : Pair) (brief : Bool) : Words :=
  match m.mode with
  | .polar => AndYou.body brief (m.verb :: m.item)
  | .openSlot => if brief then ["эмас","а"] else slot m.verb

def Pair.say (m : Pair) (brief : Bool) : Words :=
  m.statement.say (m.claim brief) ++ (m.question.say (m.ask brief)).dropLast ++ ["?"]

/-- Сокращение обеих фраз. В «эмас а?» пропускается лишь глагол,
    в «а эм?» вместе с ним исчезает произнесённая группа предмета. -/
theorem saved (m : Pair) : WarmTurns.beats (m.say false) =
    WarmTurns.beats (m.say true) + WarmTurns.beats ["и",m.verb,m.verb] +
      (if m.mode == .polar then WarmTurns.beats m.item else 0) := by
  cases s : m.statement <;> cases q : m.question <;> cases t : m.mode <;>
    simp only [Pair.say,MeToo.Call.say,s,q,List.dropLast_append_cons] <;>
    simp [Pair.claim,Pair.ask,slot,AndYou.body,t,WarmTurns.beats] <;> omega

/-- Получаем глагол только из единственного соседнего вопроса. В следующем
    ходе независимо читаем ответ и встречный вопрос, в том числе смешанные
    формы «пува. а ми пува эм?» и «и ми пува. а эм?». -/
def read (past : History) (now : Turn) (line : Words) : Option Pair := do
  let ws ← WarmTurns.single past now
  let (opening,["эмас","а",verb]) ← AndYou.question ws | none
  let n := (line.takeWhile (· != ".")).length + 1
  let (statement,said) ← MeToo.unpack (line.take n)
  let (question,asked) ← AndYou.question (line.drop n)
  let item := if said.head? == some "и" then said.drop 2 else said
  let mode := if asked.head? == some "а" then Mode.polar else Mode.openSlot
  let m : Pair := ⟨now,opening,statement,question,verb,item,mode⟩
  guard (MeToo.object item && MeToo.licensed (verb :: item))
  guard (said == m.claim true || said == m.claim false)
  guard (asked == m.ask true || asked == m.ask false)
  return m

theorem faithful {past now line m} (h : read past now line = some m) :
    ∃ earlier ws, past = [(earlier,ws)] ∧ m.turn = now ∧
      earlier.speaker ≠ earlier.listener ∧ now.speaker = earlier.listener ∧
      now.listener = earlier.speaker ∧ now.referenceTime = earlier.referenceTime ∧
      AndYou.question ws = some (m.opening,slot m.verb) ∧
      MeToo.object m.item = true ∧ MeToo.licensed (m.verb :: m.item) = true ∧
      ∃ s q said asked, line = s ++ q ∧ MeToo.unpack s = some (m.statement,said) ∧
        AndYou.question q = some (m.question,asked) ∧
        (said = m.claim true ∨ said = m.claim false) ∧
        (asked = m.ask true ∨ asked = m.ask false) := by
  simp [read,Option.bind_eq_some_iff,guard] at h
  obtain ⟨ws,one,_,_,opening,h⟩ := h
  obtain ⟨earlier,hist,distinct,hs,hl,hr⟩ := WarmTurns.single_roles one
  split at h
  · rename_i eq
    cases eq
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨_,_,u,_,_,v,⟨obj,ok⟩,s,q,rfl⟩ := h
    exact ⟨earlier,ws,hist,rfl,distinct,hs,hl,hr,opening,obj,ok,
      _,_,_,_,(List.take_append_drop _ _).symm,u,v,
      (Decidable.em _).imp_right s,(Decidable.em _).imp_right q⟩
  · contradiction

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

structure Reply where
  turn : Turn
  call : Call
  polarity : Answer
  verb : String
  item : Words
  deriving DecidableEq, Repr

def Reply.say (r : Reply) : Words :=
  let subject := if r.polarity == .confirm then ["и"] else ["и","ли"]
  r.call.say (subject ++ (r.verb :: r.item))

def answer (m : Pair) (last : Turn) (line : Words) : Option Reply := do
  guard (last.reverses m.turn)
  let (call,spoken) ← MeToo.unpack line
  match m.mode with
  | .polar =>
    let polarity ← PolarityAnswers.readAnswer spoken
    return ⟨last,call,polarity,m.verb,m.item⟩
  | .openSlot =>
    guard (MeToo.object spoken)
    return ⟨last,call,.confirm,m.verb,spoken⟩

theorem same_answer {past now brief line other} (h : exchange past now brief line = some other)
    (last : Turn) (response : Words) :
    (read past now line).bind (answer · last response) =
    (read past now other).bind (answer · last response) := by
  obtain ⟨_,_,left,right⟩ := reversible h
  rw [left,right]

/-- Третий ход принадлежит исходному собеседнику. В полярном вопросе
    переносим все признаки предмета и читаем отрицание из «ли».
    В открытом вопросе читаем предмет заново, даже если его повторили. -/
theorem scope {earlier ws now line m last response r}
    (h : read [(earlier,ws)] now line = some m) (k : answer m last response = some r) :
    r.turn = earlier ∧ r.verb = m.verb ∧
    ∃ spoken, MeToo.unpack response = some (r.call,spoken) ∧
      match m.mode with
      | .polar => r.item = m.item ∧ PolarityAnswers.readAnswer spoken = some r.polarity
      | .openSlot => r.item = spoken ∧ MeToo.object spoken = true ∧ r.polarity = .confirm := by
  obtain ⟨_,_,hist,ht,_,hs,hl,hr,_⟩ := faithful h
  cases hist
  simp [answer,guard,Option.bind_eq_some_iff] at k
  obtain ⟨rev,_,spoken,unpacked,k⟩ := k
  rw [ht] at rev
  obtain ⟨_,s,l,t⟩ := reversed_roles rev
  have roles : last = earlier := by
    cases last
    cases earlier
    simp_all only
  cases mode : m.mode <;> simp [mode,Option.bind_eq_some_iff] at k
  · obtain ⟨_,polarity,rfl⟩ := k
    exact ⟨roles,rfl,spoken,unpacked,rfl,polarity⟩
  · obtain ⟨ok,rfl⟩ := k
    exact ⟨roles,rfl,spoken,unpacked,rfl,ok,rfl⟩

/-- Участники могут хотеть разные вещи. Утверждение второго собеседника
    не отрицается ни при каком ответе первого. -/
def claims (m : Pair) (r : Reply) (p : Nat → Nat → String → Words → Prop) : Prop :=
  p m.turn.speaker m.turn.referenceTime m.verb m.item ∧
  (if r.polarity == .confirm then p r.turn.speaker r.turn.referenceTime r.verb r.item
   else ¬p r.turn.speaker r.turn.referenceTime r.verb r.item)

theorem denial {earlier ws now line m last response r}
    (h : read [(earlier,ws)] now line = some m) (k : answer m last response = some r)
    (no : r.polarity = .deny) (p : Nat → Nat → String → Words → Prop) :
    m.mode = .polar ∧ r.item = m.item ∧
    (claims m r p ↔ p earlier.listener earlier.referenceTime m.verb m.item ∧
      ¬p earlier.speaker earlier.referenceTime m.verb m.item) := by
  obtain ⟨eq,verb,_,_,proof⟩ := scope h k
  obtain ⟨_,_,hist,ht,_,hs,_,hr,_⟩ := faithful h
  cases hist
  cases mode : m.mode <;> simp [mode,no] at proof
  exact ⟨rfl,proof.1,by simp [claims,no,proof.1,eq,ht,hs,hr,verb]⟩

private def guest : Turn := ⟨1,0,4⟩
private def host : Turn := ⟨0,1,4⟩
private def initial : History := [(host,["эмас","а","ми","?"])]
private def yesNo := ["ви","пува",".","а","эм","?"]
private def what := ["ви","пува",".","эмас","а","?"]

#guard exchange initial guest true yesNo ==
  some ["и","ми","ви","пува",".","а","ми","ви","пува","эм","?"]
#guard exchange initial guest true what ==
  some ["и","ми","ви","пува",".","эмас","а","ми","?"]
#guard ((read initial guest yesNo).bind (answer · host ["ли","."])).map Reply.say ==
  some ["и","ли","ми","ви","пува","."]
#guard ((read initial guest what).bind (answer · host ["нэпу","."])).map Reply.say ==
  some ["и","ми","нэпу","."]
#guard ((read initial guest what).bind (answer · host ["ви","пува","."])).map Reply.say ==
  some ["и","ми","ви","пува","."]
#guard ((read initial guest what).bind (answer · host ["ла","."])).isNone
#guard ((read initial guest yesNo).bind (answer · host ["нэпу","."])).isNone
#guard ((read initial guest yesNo).bind (answer · ⟨0,1,5⟩ ["ли","."])).isNone
#guard (read initial ⟨1,2,4⟩ what).isNone
#guard (read (initial ++ initial) guest yesNo).isNone
#guard (read initial guest ["ви","пува",".","а","ми","пува","эм","?"]).isNone
#guard (read initial guest ["и","пи","ви","пува",".","эмас","а","?"]).isNone
#guard (read initial guest ["ки",".","а","эм","?"]).isNone

end Laiu.PassBack
