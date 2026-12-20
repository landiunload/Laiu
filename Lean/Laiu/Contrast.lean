import Laiu.EmotionalContent
import Laiu.Coordination

namespace Laiu.Contrast
open EmotionalContent Modality

abbrev Words := List String

/-- Two independently resolved targets. A generic ability to see/hear has no target. -/
structure Context where
  left : Option Nat
  right : Option Nat
  deriving Repr

def Context.shared (ctx : Context) := ctx.left.isSome && ctx.left == ctx.right

structure Pair where
  first : SimpleAction
  second : SimpleAction
  deriving DecidableEq, Repr

def Pair.words (p : Pair) (short : Bool) : Words :=
  (Statement.simple p.first).render ++ [",","эна"] ++
    (Statement.simple (if short then { p.second with arguments := [] } else p.second)).render

private def action (xs : Words) : Option SimpleAction := do
  let some (.simple a) := EmotionalContent.parse xs | none
  guard (["пи","би"].contains a.verb.word && !a.again && !a.continuing &&
    !a.result && a.phase == .neutral && (Statement.simple a).render == xs)
  return a

/-- A single closed contrast. Only the object is shared, never time or negation. -/
def parse (ctx : Context) (short : Bool) (xs : Words) : Option Pair := do
  guard ctx.shared
  let [left, "эна" :: right] := xs.splitOn "," | none
  let a ← action left
  let [.object (.nominal np) false] := a.arguments | none
  let b ← action (if short then right ++ np.words else right)
  guard (a.subject != b.subject && a.verb == b.verb && a.negative != b.negative &&
    a.arguments == b.arguments)
  let pair := Pair.mk a b
  guard (pair.words short == xs)
  return pair

def compact (ctx : Context) (xs : Words) : Words :=
  match parse ctx false xs with
  | none => xs
  | some p =>
    let ys := p.words true
    if parse ctx true ys = some p ∧ Coordination.syllables ys < Coordination.syllables xs
    then ys else xs

theorem restore {ctx : Context} {xs : Words} (cut : compact ctx xs ≠ xs) :
    ∃ p, parse ctx false xs = some p ∧ parse ctx true (compact ctx xs) = some p ∧
      Coordination.syllables (compact ctx xs) < Coordination.syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by assumption⟩
    · simp_all

/-- The extra discourse relation can distinguish order, time and the two observers. -/
def Pair.meaning {W : Type} (p : Pair) (m : Model W) (w : W)
    (contrast : W → SimpleAction → SimpleAction → Prop) : Prop :=
  (Statement.simple p.first).meaning m w ∧ (Statement.simple p.second).meaning m w ∧
    contrast w p.first p.second

theorem preserves {W : Type} (m : Model W) (w : W)
    (rel : W → SimpleAction → SimpleAction → Prop) {ctx : Context} {xs : Words}
    (cut : compact ctx xs ≠ xs) :
    ∃ q, (parse ctx false xs).map (·.meaning m w rel) = some q ∧
      (parse ctx true (compact ctx xs)).map (·.meaning m w rel) = some q := by
  obtain ⟨p,h,g,_⟩ := restore cut
  exact ⟨p.meaning m w rel,by rw [h]; rfl,by rw [g]; rfl⟩

private def one : Context := ⟨some 8,some 8⟩

example :
    compact one ["и","ли","пи","ну",",","эна","о","пи","ну"] =
      ["и","ли","пи","ну",",","эна","о","пи"] ∧
    parse one true ["и","ли","пи","ну",",","эна","о","би"] = none ∧
    parse one true ["и","ли","пи","ну",",","на","о","пи"] = none ∧
    parse one true ["и","ли","пи","ну","эна","о","пи"] = none ∧
    parse one true ["и","ли","пи","ну",",","эна","о","лип","пи"] = none ∧
    parse one true ["и","ли","пи","ну",",","эна","о","пи","эм"] = none ∧
    parse one true ["и","ли","пи","ну",",","эна","о","пи","ил"] = none ∧
    parse one false ["и","ли","пи","ну",",","эна","о","пи","ил"] = none ∧
    parse one true ["и","ли","пи","ну",",","эна","о","пи","пи"] = none := by native_decide

end Laiu.Contrast
