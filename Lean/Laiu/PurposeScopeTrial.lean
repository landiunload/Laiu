import Laiu.Frames
import Laiu.Pronouns
import Laiu.Repetitions

/-! Опыт. Отрицание остановки и отрицание связи действия с целью.
    Внутреннее ли перед фазой оставляем спорным. Проверка не вводит правил
    для произвольных придаточных или для отрицания нескольких целей. -/
namespace Laiu.PurposeScopeTrial
open Syntax
abbrev Words := List String

inductive Target where
  | moon | water | watched
  deriving DecidableEq, Repr

def Target.words : Target → Words
  | .moon => ["пи","ну"]
  | .water => ["нум","ил"]
  | .watched => ["сэ","пэвэ","рэн","кусилурам","си","тэлут"]

structure Goal where
  negative : Bool
  target : Target
  deriving DecidableEq, Repr

def Goal.render (g : Goal) : Words :=
  (if g.negative then ["ли"] else []) ++ g.target.words

/-- Движение одного участника. Удвоение обозначает длительность. -/
structure Event where
  actor : Person
  verb : Travel
  time : Time
  ongoing : Bool
  border : Bool
  deriving DecidableEq, Repr

inductive Scope where
  | direct | asserted | denied | disputed
  deriving DecidableEq, Repr

structure Form where
  event : Event
  goal : Goal
  scope : Scope
  deriving DecidableEq, Repr

def Form.render (f : Form) : Words :=
  let e := f.event
  let head := [e.actor.word] ++ (if f.scope == .disputed then ["ли"] else [])
  let motion := if e.ongoing then [e.verb.word] ++ e.time.words ++ [e.verb.word]
                else ["нэо",e.verb.word] ++ e.time.words
  let place := if e.border then ["ба","тэлут"] else []
  let body := head ++ motion ++ place ++ ["каи"] ++ f.goal.render
  match f.scope with
  | .denied => ["тэ"] ++ body ++ ["эт","ли","ри","тисэк"]
  | .asserted => ["тэ"] ++ body ++ ["эт","ри","тисэк"]
  | _ => body

private def decode (ws : Words) : Option Form := do
  let (outer,body) ← match ← Frames.parse ws with
    | .frame inside rest => do
      let (deny,["ри","тисэк"]) := takeFlag "ли" (Frames.render rest) | none
      pure (if deny then Scope.denied else .asserted, Frames.render inside)
    | _ => some (.direct,ws)
  let [source,purpose] := body.splitOn "каи" | none
  let (neg,tail) := takeFlag "ли" purpose
  let some target := [Target.moon,.water,.watched].find? (·.words == tail) | none
  let who :: head := source | none
  let (inner,head) := takeFlag "ли" head
  let (stop,head) := takeFlag "нэо" head
  let verb :: rest := head | none
  let (time,ongoing,place) := Repetitions.splitContinuation verb rest
  let border := place == ["ба","тэлут"]
  guard (border || place.isEmpty)
  guard (stop != ongoing && !(inner && (outer != .direct || ongoing)))
  let motion ← Syntax.parse [who,verb]
  let scope := if inner then Scope.disputed else outer
  return ⟨⟨motion.person,motion.travel,time,ongoing,border⟩,⟨neg,target⟩,scope⟩

def parse (ws : Words) : Option Form :=
  let normalized := Pronouns.normalize ws
  (decode normalized).filter (fun f => decide (f.render = normalized))

theorem restored {ws : Words} {f : Form} (ok : parse ws = some f) :
    f.render = Pronouns.normalize ws := by
  obtain ⟨_,checked⟩ := Option.filter_eq_some_iff.mp ok
  exact of_decide_eq_true checked

/-- Полярность в aimed отличает цель совершения от цели воздержания.
    Успех цели остаётся отдельным фактом. -/
structure Scene where
  occurred : Event → Bool
  aimed : Event → Bool → Goal → Bool
  achieved : Person → Goal → Bool

def joined (e : Event) (g : Goal) (s : Scene) :=
  s.occurred e && s.aimed e true g

def abstained (e : Event) (g : Goal) (s : Scene) :=
  !(s.occurred e) && s.aimed e false g

/-- Возвращаем обе гипотезы в фиксированном порядке, даже когда
    они случайно дают одинаковую оценку в переданной сцене. -/
def Form.evaluate (f : Form) (s : Scene) : List Bool :=
  let ⟨e,g,scope⟩ := f
  let positive := joined e g s
  match scope with
    | .direct | .asserted => [positive]
    | .denied => [!positive]
    | .disputed => [!positive, abstained e g s]

def readings (ws : Words) (s : Scene) : Option (List Bool) :=
  (parse ws).map (·.evaluate s)

theorem outer {ws : Words} {e : Event} {g : Goal}
    (ok : parse ws = some ⟨e,g,.denied⟩) (s : Scene) :
    readings ws s = some [true] ↔ s.occurred e = false ∨ s.aimed e true g = false := by
  simp [readings,ok,Form.evaluate,joined]

theorem narrow_implies_wide (e : Event) (g : Goal) (s : Scene)
    (ok : abstained e g s = true) : joined e g s = false := by
  simp [abstained] at ok
  simp [joined,ok.1]

theorem aim_is_not_success (ws : Words) (s : Scene) (result : Person → Goal → Bool) :
    readings ws {s with achieved := result} = readings ws s := by
  unfold readings
  cases parse ws <;> rfl

-- Остановились ради другой цели. Отрицание целого истинно,
-- отрицание самой остановки ложно.
private def elsewhere : Scene :=
  ⟨fun e => !e.ongoing, fun _ _ g => g.target == .water, fun _ _ => false⟩

#guard readings ("тэ эмэ нэо ру ло каи сэ пэвэ рэн кусилурам си тэлут эт ли ри тисэк".splitOn " ")
    elsewhere == some [true]
#guard readings ("эмэ ли нэо ру ло ба тэлут каи сэ пэвэ рэн кусилурам си тэлут".splitOn " ")
    elsewhere == some [true,false]
#guard readings ("и ли нэо ки ло каи пи ну".splitOn " ") elsewhere == some [true,false]
#guard readings ("и нэо ки ло каи нум ил".splitOn " ") elsewhere == some [true]
#guard readings ("тэ и нэо ки ло каи нум ил эт ли ри тисэк".splitOn " ") elsewhere == some [false]

-- Цель увидеть луну не равна цели избежать её вида. Само появление луны
-- не требуется для истинности высказывания о намерении.
private def seekingMoon : Scene :=
  ⟨fun _ => true, fun _ act g => act && !g.negative && g.target == .moon, fun _ _ => false⟩

#guard readings ("и нэо ки ло каи пи ну".splitOn " ") seekingMoon == some [true]
#guard readings ("и нэо ки ло каи ли пи ну".splitOn " ") seekingMoon == some [false]
#guard readings ("тэ и нэо ки ло каи ли пи ну эт ли ри тисэк".splitOn " ") seekingMoon == some [true]
#guard readings ("и нэо ки ло каи нум ил".splitOn " ") seekingMoon == some [false]

end Laiu.PurposeScopeTrial
