import Laiu.PastAbilityTrial
import Laiu.NumberWords

/-! PUD n02002007 · эксперимент с лексикой одной позиции.
    Поддержан фрагмент с одним объектом. Степень уверенности источника,
    подразумеваемое действие и его исполнитель не восстанавливаются. -/
namespace Laiu.PudAbilityTrial
open Syntax
open PastAbilityTrial (Words Mode Stage)

structure Event where
  sundayMorning : Bool
  officers : Bool  -- plural, else singular
  years : Nat
  duringAct : Bool
  deriving DecidableEq, Repr

structure Reading where
  event : Event
  mode : Mode
  negative : Bool
  completed : Bool
  deriving DecidableEq, Repr

def Reading.render (r : Reading) : Words :=
  let e := r.event
  let modal := match r.mode with
    | .actual => []
    | .able => ["лип","ло"]
    | .unable => ["ли","лип","ло"]
  (if e.sundayMorning then ["ин","пур","си","туно"] else []) ++
    [if e.officers then "пэкуам" else "пэку"] ++ modal ++
    (if r.negative then ["ли"] else []) ++ ["косу"] ++
    (if r.mode == .actual then ["ло"] else []) ++ (if r.completed then ["ка"] else []) ++
    ["ир","тэ","тэр","вэри","ло"] ++ NumberWords.spell e.years ++
    ["тумо","эт"] ++ (if e.duringAct then ["ин","копу"] else [])

private def decode (ws : Words) : Option Reading := do
  let (morning,tail) := match ws with
    | "ин" :: "пур" :: "си" :: "туно" :: xs => (true,xs)
    | _ => (false,ws)
  let who :: tail := tail | none
  guard (who == "пэку" || who == "пэкуам")
  let (outer,tail) := takeFlag "ли" tail
  let (ability,tail) := takeFlag "лип" tail
  let mode := if ability then (if outer then Mode.unable else .able) else .actual
  let (inner,tail) ← if ability then do
      let (.past,rest) := takeTime tail | none
      pure (takeFlag "ли" rest)
    else pure (outer,tail)
  let "косу" :: tail := tail | none
  let (time,tail) := takeTime tail
  guard (time == (if ability then .implicit else .past))
  let (complete,tail) := takeFlag "ка" tail
  let "ир" :: "тэ" :: "тэр" :: "вэри" :: "ло" :: rest := tail | none
  let number := rest.takeWhile (· != "тумо")
  let years ← NumberWords.parse number
  let "тумо" :: "эт" :: suffix := rest.drop number.length | none
  guard (suffix.isEmpty || suffix == ["ин","копу"])
  return ⟨⟨morning,who == "пэкуам",years,!suffix.isEmpty⟩,mode,inner,complete⟩

def parse (ws : Words) : Option Reading := do
  let r ← decode ws
  if r.render = ws then some r else none

theorem faithful {ws r} (accepted : parse ws = some r) :
    r.render = ws ∧ NumberWords.parse (NumberWords.spell r.event.years) = some r.event.years := by
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · obtain rfl := Option.some.inj accepted
    exact ⟨by assumption, NumberWords.parse_spell _⟩
  · contradiction

/-- Supply the relevant event histories *after* reading the participant,
    age expression and both temporal restrictions from the input. -/
def check (ws : Words) (options : Event → List Stage) (actual : Event → Stage) : Option Bool := do
  let r ← parse ws
  return PastAbilityTrial.evaluate r.mode r.negative r.completed (options r.event) (actual r.event)

private def report (m : Mode) (result : Bool) : Reading :=
  ⟨⟨true,true,53,true⟩,m,false,result⟩

theorem pilot (w : Stage) :
    let possible := fun _ : Event => [.absent,.unfinished,.finished]
    let actual := fun _ : Event => w
    check (report .able false).render possible actual = some true ∧
    check (report .able true).render possible actual = some true ∧
    (check (report .actual true).render possible actual = some true ↔ w = .finished) := by
  cases w <;> decide +kernel

end Laiu.PudAbilityTrial
