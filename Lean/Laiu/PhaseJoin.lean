import Laiu.EmotionalContent
import Laiu.HighDegree

namespace Laiu.PhaseJoin
open Syntax Phonology Modality

abbrev Words := List String
def markers := [("ролу","рун"),("нэо","нон")]

/-- A bound syllable has no independent lexical entry. A verb starting in н
    would remove the audible boundary and is deliberately left free. -/
def proposals (verbs : Words) : List (String × (String × String)) :=
  markers.flatMap fun (op,pre) => verbs.filterMap fun v =>
    let w := pre ++ v
    if !v.startsWith "н" && withoutSoundLength w == w && hasSyllableShape w &&
        (unwantedResemblance [w]).isNone then some (w,op,v)
    else none

abbrev Pool := Std.HashSet String

def eligible (old : Pool) (forms : List (String × (String × String))) :=
  let fresh := forms.filter fun (w,_) =>
    !old.toList.any (·.contains w) && !DialogueTrial.canSplit old w true
  let joint := fresh.foldl (fun (acc : Pool) item => acc.insert item.1) old
  fresh.filter fun (w,_) => !DialogueTrial.canSplit joint w true

def table := eligible ShortJoin.occupied (proposals Morphology.verbs)
def stock := table.foldl (fun (acc : Pool) item => acc.insert item.1) ShortJoin.occupied

def clear (pool : Pool) (a b : String) : Bool :=
  let x := withoutSoundLength a
  let y := withoutSoundLength b
  let hard := fun c => "пткбсв".toList.contains c
  ActionPair.seam pool a b &&
    !(x.toList.getLast?.any hard && y.toList.head?.any hard) &&
    !DialogueTrial.canSplit ((pool.erase x).erase y) (x ++ y) true

structure Reading where
  action : SimpleAction
  question : Bool
  deriving DecidableEq, Repr

def parse (joined : Bool) (xs : Words) : Option Reading := do
  let who :: rest := xs | none
  let p ← readClearPerson who
  let (negative,rest) := takeFlag "ли" rest
  let (op,v,tail) ← if joined then do
    let w :: tail := rest | none
    let some (op,v) := table.lookup w | none
    guard (clear stock (if negative then "ли" else who) w &&
      (tail.head?.all (clear stock w)) && (unwantedResemblance xs).isNone)
    pure (op,v,tail)
  else do
    let op :: v :: tail := rest | none
    guard (markers.lookup op |>.isSome)
    pure (op,v,tail)
  let q := tail.getLast? == some "эм"
  let body := (if negative then ["ли"] else []) ++ [op,v] ++ (if q then tail.dropLast else tail)
  let some (.simple a) := EmotionalContent.parse (who :: body) | none
  guard (a.subject == p && a.verb.word == v && a.render == body && !a.continuing &&
    a.negative == negative && a.again == (op == "ролу") &&
    a.phase == (if op == "нэо" then Phase.stops else Phase.neutral))
  return ⟨a,q⟩

def proposal (xs : Words) : Option Words := do
  let who :: rest := xs | none
  let (negative,body) := takeFlag "ли" rest
  let op :: v :: tail := body | none
  let pre ← markers.lookup op
  return [who] ++ (if negative then ["ли"] else []) ++ [pre ++ v] ++ tail

def compact (closed : Bool) (xs : Words) : Words :=
  match parse false xs, proposal xs with
  | some r, some ys =>
    if closed = true ∧ parse true ys = some r ∧
        Coordination.syllables ys + 1 = Coordination.syllables xs then ys else xs
  | _, _ => xs

/-- The prior episode is background even under negation. The proposition
    uses the existing scope of aspect, phase, time, result and polarity.
    A polar question leaves the proposition open. -/
structure Meaning where
  earlier : Prop
  content : Prop
  question : Bool

def Reading.meaning (m : Interpretation) (prior : Bool → Person → KnownVerb → List Argument → Prop)
    (r : Reading) : Meaning :=
  ⟨prior r.action.again r.action.subject r.action.verb r.action.arguments, r.action.meaning m, r.question⟩

theorem restore {xs : Words} {c : Bool} (cut : compact c xs ≠ xs) :
    ∃ r, parse false xs = some r ∧ parse true (compact c xs) = some r ∧
      c = true ∧ Coordination.syllables (compact c xs) + 1 = Coordination.syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · split
    · exact ⟨_,by assumption,by simp_all⟩
    · simp_all
  · simp_all

theorem preserves (m : Interpretation) (prior : Bool → Person → KnownVerb → List Argument → Prop)
    {xs : Words} {c : Bool} (cut : compact c xs ≠ xs) :
    ∃ y, (parse false xs).map (Reading.meaning m prior) = some y ∧
      (parse true (compact c xs)).map (Reading.meaning m prior) = some y := by
  obtain ⟨r,h,g,_⟩ := restore cut
  exact ⟨r.meaning m prior,by rw [h]; rfl,by rw [g]; rfl⟩

example :
    compact true ["и","ли","ролу","ки","лу","эм"] = ["и","ли","рунки","лу","эм"] ∧
    compact true ["у","нэо","ки","ло"] = ["у","нонки","ло"] ∧
    compact true ["и","ролу","ки"] = ["и","ролу","ки"] ∧
    String.join ["и","рунки"] = String.join ["ирун","ки"] ∧
    parse true ["и","рунки"] = none ∧
    parse true ["у","нонно"] = none ∧
    parse true ["у","нонки","ки"] = none ∧
    parse true ["у","нонки","ли"] = none ∧
    parse true ["у","нон","ки"] = none ∧
    parse true ["и","ли","рунмил","ну"] = none ∧
    compact true ["а","ролу","нэо","ки"] = ["а","ролу","нэо","ки"] ∧
    compact true ["а","ли","тиа","ки"] = ["а","ли","тиа","ки"] := by native_decide

end Laiu.PhaseJoin
