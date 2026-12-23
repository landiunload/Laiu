import Std

/-! ORIGIN-01 · experimental relational kernel.
No fixed vocabulary, sensory modality, role labels, or transport. -/
namespace Laiu.OriginSemantics

universe u v w

structure Relation (R : Type v) where
  key : R
  arity : Nat

structure Atom (E : Type u) (R : Type v) (F : Type w) where
  relation : Relation R
  arguments : List E
  scope : F
  admissible : arguments.length = relation.arity

structure Claim (E : Type u) (R : Type v) (F : Type w) where
  atom : Atom E R F
  negative : Bool

def Claim.truth {E : Type u} {R : Type v} {F : Type w}
    (claim : Claim E R F) (model : Atom E R F → Option Bool) : Option Bool :=
  (model claim.atom).map (fun known => if claim.negative then !known else known)

theorem unknown_is_preserved {E : Type u} {R : Type v} {F : Type w}
    (claim : Claim E R F) (model : Atom E R F → Option Bool)
    (unknown : model claim.atom = none) : claim.truth model = none := by
  unfold Claim.truth
  rw [unknown]
  rfl

theorem negative_inverts_known_value {E : Type u} {R : Type v} {F : Type w}
    (atom : Atom E R F) (model : Atom E R F → Option Bool) (value : Bool)
    (known : model atom = some value) :
    (Claim.mk atom true).truth model = some (!value) := by
  unfold Claim.truth
  rw [known]
  rfl

end Laiu.OriginSemantics
