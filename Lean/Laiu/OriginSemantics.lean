import Std

/-! ORIGIN-01 · experimental relational kernel.
No fixed vocabulary, sensory modality, role labels, or transport. -/
namespace Laiu.OriginSemantics

universe u v w

structure Relation (R : Type v) where
  key : R
  arity : Nat
  deriving DecidableEq

structure Atom (E : Type u) (R : Type v) (F : Type w) where
  relation : Relation R
  arguments : List E
  scope : F
  admissible : arguments.length = relation.arity
  deriving DecidableEq

structure Claim (E : Type u) (R : Type v) (F : Type w) where
  atom : Atom E R F
  negative : Bool
  deriving DecidableEq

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


/-- A relation to content, not an assertion of that content. Both the outer
    predicate and the enclosed claim retain their own scope and polarity. -/
structure FramedClaim (E : Type u) (R : Type v) (F : Type w) where
  frame : Atom E R F
  content : Claim E R F
  negative : Bool
  deriving DecidableEq

def FramedClaim.truth {E : Type u} {R : Type v} {F : Type w}
    (claim : FramedClaim E R F)
    (model : Atom E R F → Claim E R F → Option Bool) : Option Bool :=
  (model claim.frame claim.content).map (fun known => if claim.negative then !known else known)

theorem unknown_frame_stays_unknown {E : Type u} {R : Type v} {F : Type w}
    (claim : FramedClaim E R F) (model : Atom E R F → Claim E R F → Option Bool)
    (unknown : model claim.frame claim.content = none) : claim.truth model = none := by
  unfold FramedClaim.truth
  rw [unknown]
  rfl

theorem outer_negation_inverts_only_frame_truth {E : Type u} {R : Type v} {F : Type w}
    (claim : FramedClaim E R F) (model : Atom E R F → Claim E R F → Option Bool)
    (value : Bool) (known : model claim.frame claim.content = some value) :
    ({claim with negative := true} : FramedClaim E R F).truth model = some (!value) := by
  change (model claim.frame claim.content).map (fun v => !v) = some (!value)
  rw [known]
  rfl

/-- Two models can agree on the content while assigning opposite truth to the
    frame. No inference from the content's truth to the outer claim is built in. -/
theorem content_does_not_determine_frame {E : Type u} {R : Type v} {F : Type w}
    (claim : FramedClaim E R F) :
    claim.truth (fun _ _ => some true) ≠ claim.truth (fun _ _ => some false) := by
  cases claim with
  | mk frame content negative =>
    cases negative
    · change some true ≠ some false
      decide
    · change some false ≠ some true
      decide

end Laiu.OriginSemantics
