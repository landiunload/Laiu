import Laiu.WhenClause
import Laiu.Attribution
import Laiu.ActionPair

namespace Laiu.IfClause
open EmotionalContent

structure Reading where
  kind : Logic.Conditional
  stance : Attribution.Stance
  clauses : WhenClause.Pair
  deriving DecidableEq, Repr

abbrev Words := List String

/-- After a pause no new junction is created. After эли check the new
    boundary, including alternative word splits after loss of length. -/
def clear (stance : Attribution.Stance) (body : Words) : Bool :=
  match stance.words.getLast?, body.head? with
  | none, some _ => true
  | some last, some next => ActionPair.seam ShortJoin.occupied last next &&
      (Phonology.unwantedResemblance [last,next]).isNone
  | _, _ => false

def parse (words : Words) : Option Reading := do
  let h :: rest := words | none
  let kind ← Logic.readConditional h
  let [left,right] := rest.splitOn "," | none
  let (stance,body) := Attribution.readStance right
  guard (right == stance.words ++ body)
  let first :: _ := body | none
  guard ((Syntax.readPerson (Pronouns.normalizeWord first)).isSome || clear stance body)
  return ⟨kind,stance,← WhenClause.parseParts left body⟩

def render (r : Reading) (share : Bool) : Words :=
  [r.kind.word] ++ r.clauses.anchor.render ++ [","] ++ r.stance.words ++
    r.clauses.consequent share

/-- Equal person features are necessary but do not establish coreference. -/
def compact (sameReferent : Bool) (words : Words) : Words := Id.run do
  if !sameReferent then return words
  let some r := parse words | return words
  let short := render r true
  if render r false == words && short.length < words.length && parse short == some r then
    return short
  return words

structure Model (W : Type) where
  event : EmotionalContent.Model W
  accessible : W → W → Prop
  conditional : Logic.Conditional → (W → Prop) → (W → Prop) → W → Prop

def Reading.meaning {W : Type} (r : Reading) (m : Model W) : W → Prop :=
  let q := r.clauses.main.meaning m.event
  m.conditional r.kind (r.clauses.anchor.meaning m.event) (match r.stance with
    | .plain => q
    | .possible => fun w => ∃ v, m.accessible w v ∧ q v
    | .impossible => fun w => ¬ ∃ v, m.accessible w v ∧ q v)

theorem restore {same : Bool} {ws : Words} (cut : compact same ws ≠ ws) :
    same = true ∧ ∃ r, parse ws = some r ∧ parse (compact same ws) = some r ∧
      render r false = ws ∧ (compact same ws).length < ws.length := by
  cases same <;> simp [compact] at cut ⊢
  split at cut
  · next r ok =>
      simp [ok] at *
      split at cut
      · next h => simp_all
      · contradiction
  · contradiction

theorem preserves {W : Type} (m : Model W) {same : Bool} {ws : Words}
    (cut : compact same ws ≠ ws) :
    ∃ p, (parse ws).map (·.meaning m) = some p ∧
      (parse (compact same ws)).map (·.meaning m) = some p := by
  obtain ⟨_,r,full,short,_⟩ := restore cut
  exact ⟨r.meaning m,by rw [full]; rfl,by rw [short]; rfl⟩

example :
    compact true ["ним","у","ли","ки","ло",",","эли","у","роки","лу"] =
      ["ним","у","ли","ки","ло",",","эли","роки","лу"] ∧
    compact false ["им","у","ки",",","у","ру"] = ["им","у","ки",",","у","ру"] ∧
    compact true ["им","у","ки",",","о","ру"] = ["им","у","ки",",","о","ру"] ∧
    compact true ["им","у","ки",",","эли","у","ки"] = ["им","у","ки",",","эли","у","ки"] ∧
    parse ["ним","ки",",","роки"] = none ∧ parse ["им","о","ки",",","эли"] = none ∧
    parse ["им","у","ки","роки"] = none ∧ parse ["им","у","ки",",","ру",",","ки"] = none := by
  native_decide
end Laiu.IfClause
