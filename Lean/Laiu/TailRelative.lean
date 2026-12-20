import Laiu.Voice
import Laiu.References

namespace Laiu.TailRelative

/-- Only the head and its relative clause are supplied. The caller establishes
    a final assertion boundary and excludes any enclosing frame. -/
structure Reading where
  head : Morphology.NounForm
  predicate : Voice.Predicate
  patient : String
  deriving DecidableEq, Repr

private def action (h ref : String) (body : List String) : Option Reading := do
  let head ← Morphology.readNounForm h
  guard (References.parse [ref] == some 0)
  let .active _ patient p ← Voice.parse (h :: body) | none
  return ⟨head,p,patient⟩

def parse (terminal : Bool) : List String → Option Reading
  | h :: "тэ" :: ref :: rest => do
    guard (rest.getLast? == some "эт")
    action h ref rest.dropLast
  | h :: ref :: body => if terminal then action h ref body else none
  | _ => none

/-- The head supplies the subject of the relative, never its patient.
    Negation takes scope over the dependent event, not the noun. -/
structure Model (A : Type) where
  describes : Morphology.NounForm → A → Prop
  acts : A → Voice.Verb → String → Option (Syntax.Relation × Syntax.Place) → Prop
  phase : Syntax.Phase → Prop → Prop
  time : Syntax.Time → Prop → Prop
  result : Prop → Prop

def Reading.meaning {A : Type} (r : Reading) (m : Model A) (a : A) : Prop :=
  let p := r.predicate
  let event := m.acts a p.verb r.patient p.spatial
  let dated := m.time p.time (m.phase p.phase event)
  let claim := if p.result then m.result dated else dated
  m.describes r.head a ∧ (if p.negative then ¬claim else claim)

theorem same_reading (h : String) (body : List String) :
    parse true ([h,"тэ","тэр"] ++ body ++ ["эт"]) = parse true ([h,"тэр"] ++ body) := by
  simp [parse, guard]

theorem preserves {h : String} {body : List String} {r : Reading}
    (valid : parse true ([h,"тэ","тэр"] ++ body ++ ["эт"]) = some r)
    {A : Type} (m : Model A) (a : A) :
    ∃ s, parse true ([h,"тэр"] ++ body) = some s ∧
        (s.meaning m a ↔ r.meaning m a) := by
  rw [same_reading] at valid
  exact ⟨r, valid, Iff.rfl⟩

example : (parse true ["ир","тэр","ли","би","ло","мон"]).isSome ∧
    parse true ["ир","тэр","пи","ну","эт"] = none ∧
    parse true ["ир","тэр","сэ","пи","рэн","а"] = none ∧
    parse true ["ир","а","пи","тэр"] = none ∧
    parse true ["ир","тэр","пи","ну","на","ки"] = none ∧
    parse true ["ир","тэр","пи","ну","тэ","тэр","ко","там","эт"] = none ∧
    parse false ["ир","тэр","пи","ну"] = none := by native_decide

end Laiu.TailRelative
