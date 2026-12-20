import Laiu.OwnObject
import Laiu.ClauseLink

namespace Laiu.BoundOwner
open OwnedAction OwnObject

abbrev Words := List String

/-- Only the very end of a closed assertion. An adjacent vowel can
    turn the reflexive into a free personal possessive. -/
def read (xs : Words) : Option Clause := do
  let c ← OwnObject.parse none xs
  let "сул" :: item :: before :: _ := xs.reverse | none
  guard (c.question.isNone && c.predicate.spatial.isNone &&
    c.owner == .localSubject && item == c.item.word &&
    PhaseJoin.clear ClauseLink.stock before item &&
    Phonology.withoutSoundLength c.item.word == c.item.word &&
    PhaseJoin.clear ClauseLink.stock c.item.word "сул" &&
    (Phonology.unwantedResemblance xs).isNone)
  return c

def personal : Referent → Bool
  | .pronoun _ => true
  | .noun _ => false

/-- Require both the same overt personal form and the same referent.
    The latter is external evidence, never inferred from spelling. -/
def compact {A : Type} [DecidableEq A] (ctx : Context A) (xs : Words) : Words :=
  match OwnedAction.parse xs with
  | none => xs
  | some r =>
    let c := overt r
    let ys := xs.take (xs.length - r.owner.possessive.length) ++ ["сул"]
    if r.render = xs ∧ r.actor = r.owner ∧ personal r.actor = true ∧
        resolve ctx c.actor c.owner = ctx.agent c.actor ∧
        read ys = some {c with owner := .localSubject} ∧
        Coordination.syllables ys < Coordination.syllables xs then ys else xs

theorem preserves {A O : Type} [DecidableEq A] (ctx : Context A) (m : Model A O)
    {xs : Words} (cut : compact ctx xs ≠ xs) :
    ∃ r, OwnedAction.parse xs = some r ∧
      read (compact ctx xs) = some {overt r with owner := .localSubject} ∧
      Coordination.syllables (compact ctx xs) < Coordination.syllables xs ∧
      (holds m (overt r) ctx ↔ holds m {overt r with owner := .localSubject} ctx) := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · rename_i ok
      exact ⟨_,h,ok.2.2.2.2.1,ok.2.2.2.2.2,same_owner m ctx _ ok.2.2.2.1⟩
    · simp_all

def aligned : Context Referent := ⟨id,id,rfl,rfl⟩
def another : Context Referent :=
  ⟨id,fun r => if r == .pronoun .woman then .pronoun .man else r,rfl,rfl⟩

example : compact aligned ["о","мил","мон","суло"] = ["о","мил","мон","сул"] ∧
    compact another ["о","мил","мон","суло"] = ["о","мил","мон","суло"] ∧
    read ["мон","сул"] = none ∧ read ["о","мил","мон","сул","эм"] = none ∧
    read ["о","мил","мон","сул","ин","там"] = none := by native_decide

end Laiu.BoundOwner
