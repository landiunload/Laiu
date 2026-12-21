import Laiu.ExpressionJoint

/-! EXPR-03 · scope of an expanded local expression.
   Scene and clock identifiers are supplied by the participants. -/
namespace Laiu.ExpressionContext
open Expression (Words)

structure Scene where
  place : Nat
  instant : Nat
  speaker : Nat
  listener : Nat
  deriving DecidableEq, Repr

def Scene.reverse (s : Scene) := {s with speaker := s.listener, listener := s.speaker}

theorem reverse_twice (s : Scene) : s.reverse.reverse = s := rfl

structure Binding (α : Type) where
  scope : Scene
  value : α

variable {α : Type}

def resolve (now : Scene) (b : Binding α) : Option α :=
  if now = b.scope then some b.value else none

theorem resolved {now : Scene} {b : Binding α} {x : α} :
    resolve now b = some x ↔ now = b.scope ∧ b.value = x := by
  simp [resolve]

theorem stale {now : Scene} {b : Binding α}
    (changed : now.place ≠ b.scope.place ∨ now.instant ≠ b.scope.instant ∨
      now.speaker ≠ b.scope.speaker ∨ now.listener ≠ b.scope.listener) :
    resolve now b = none := by
  have wrong : now ≠ b.scope := by
    intro h
    simp [h] at changed
  simp [resolve, wrong]

/-- Simple dyadic read-back. The relation between groups cannot be guessed. -/
def flipWord : String → String
  | "и" => "а"
  | "а" => "и"
  | x => x

def flip (xs : Words) := xs.map flipWord

theorem flip_twice (xs : Words) : flip (flip xs) = xs := by
  have inv (w : String) : flipWord (flipWord w) = w := by
    by_cases h : w = "и"
    · subst w; rfl
    by_cases k : w = "а"
    · subst w; rfl
    simp [flipWord]
  simp [flip, List.map_map, Function.comp_def, inv]

/-- Accept a redefinition only after a fully expanded question and a positive
    reply. Operands are normalized, expanded words, not names or speaker IDs. -/
def renew (now : Scene) (b : Binding Words) (question : Words) (answer : String) :
    Option (Binding Words) :=
  if now = b.scope.reverse ∧ now.speaker ≠ now.listener ∧
      b.value ≠ [] ∧ Pronouns.normalize b.value = b.value ∧
      b.value.all (fun w => !["ии","ила","инэ","аа","ааа","лэмир","лэрин"].contains w) ∧
      question = flip b.value ++ ["эм"] ∧ answer = "ла" then
    some ⟨now, flip b.value⟩
  else none

theorem renewed {now : Scene} {b out : Binding Words} {q : Words} {a : String}
    (ok : renew now b q a = some out) :
    now = b.scope.reverse ∧ out.scope = now ∧ a = "ла" ∧ flip out.value = b.value ∧
    q = out.value ++ ["эм"] := by
  simp [renew] at ok
  obtain ⟨⟨h,_,_,_,_,hq,ha⟩, rfl⟩ := ok
  exact ⟨h,rfl,ha,flip_twice _,hq⟩

private def morning : Scene := ⟨1,2,3,4⟩
private def exampleName : Binding Words :=
  ⟨morning, ["и","лэ","мэу","на","нэм","тэ","а","роки","лу","эт"]⟩

example : (renew morning.reverse exampleName
    ["а","лэ","мэу","на","нэм","тэ","и","роки","лу","эт","эм"] "ла").isSome ∧
    (renew morning.reverse exampleName ["лэмир","эм"] "ла").isNone ∧
    (renew morning.reverse ⟨morning,["лэмир"]⟩ ["лэмир","эм"] "ла").isNone ∧
    (renew morning.reverse ⟨morning,["имэ","но"]⟩ ["имэ","но","эм"] "ла").isNone ∧
    (renew morning.reverse exampleName (flip exampleName.value ++ ["эм"]) "ли").isNone ∧
    (renew {morning.reverse with instant := 5} exampleName
      (flip exampleName.value ++ ["эм"]) "ла").isNone := by native_decide

end Laiu.ExpressionContext
