import Std

/-! ORIGIN-01 · experimental relational kernel.
No fixed vocabulary, sensory modality, role labels, or transport. -/
namespace Laiu.OriginSemantics

universe u v w z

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


/-! ORIGIN-03d · partial world-indexed interpretation.
    A known false proposition is not a missing interpretation. The complete
    content (and its intension, not a truth bit at the evaluation world) is
    passed to the frame. Models remain inputs, not lexical definitions. -/

structure WorldModel (E : Type u) (R : Type v) (F : Type w) (W : Type z) where
  atom : Atom E R F → Option (W → Prop)
  frame : Atom E R F → Claim E R F → (W → Prop) → Option (W → Prop)

def Claim.intension {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : Claim E R F) (m : WorldModel E R F W) : Option (W → Prop) :=
  (m.atom c.atom).map (fun p world => if c.negative then ¬ p world else p world)

def FramedClaim.intension {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W) : Option (W → Prop) := do
  let child ← c.content.intension m
  let outer ← m.frame c.frame c.content child
  return fun world => if c.negative then ¬ outer world else outer world

theorem missing_content_intension {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W)
    (missing : m.atom c.content.atom = none) : c.intension m = none := by
  simp [FramedClaim.intension, Claim.intension, missing]

theorem missing_frame_intension {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W) (p : W → Prop)
    (content : c.content.intension m = some p)
    (missing : m.frame c.frame c.content p = none) : c.intension m = none := by
  simp [FramedClaim.intension, content, missing]

theorem resolved_intension_composes {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W) (p q : W → Prop)
    (content : m.atom c.content.atom = some p)
    (outer : m.frame c.frame c.content
      (fun world => if c.content.negative then ¬ p world else p world) = some q) :
    c.intension m = some (fun world => if c.negative then ¬ q world else q world) := by
  simp [FramedClaim.intension, Claim.intension, content, outer]


/-! ORIGIN-03e · explicit independent evidence for a frame when the
    content has no interpretation. The strict evaluator remains unchanged. -/

/-- A model may observe a relation to a known structure even if it cannot
    interpret that structure. The caller must supply independent evidence;
    no truth value for the content is invented. -/
def FramedClaim.observe {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W)
    (missingContent : Atom E R F → Claim E R F → Option (W → Prop)) :
    Option (W → Prop) :=
  let outer := match c.content.intension m with
    | some p => m.frame c.frame c.content p
    | none => missingContent c.frame c.content
  outer.map (fun p world => if c.negative then ¬ p world else p world)

theorem observe_strict {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W) :
    c.observe m (fun _ _ => none) = c.intension m := by
  cases h : c.content.intension m with
  | none => simp [FramedClaim.observe, FramedClaim.intension, h]
  | some p =>
    cases f : m.frame c.frame c.content p <;>
      simp [FramedClaim.observe, FramedClaim.intension, h, f]

theorem observe_known_content {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W) (p : W → Prop)
    (missingContent : Atom E R F → Claim E R F → Option (W → Prop))
    (known : c.content.intension m = some p) :
    c.observe m missingContent = c.intension m := by
  cases f : m.frame c.frame c.content p <;>
    simp [FramedClaim.observe, FramedClaim.intension, known, f]

theorem observe_missing_content {E : Type u} {R : Type v} {F : Type w} {W : Type z}
    (c : FramedClaim E R F) (m : WorldModel E R F W)
    (missingContent : Atom E R F → Claim E R F → Option (W → Prop))
    (missing : c.content.intension m = none) :
    c.observe m missingContent =
      (missingContent c.frame c.content).map
        (fun p world => if c.negative then ¬ p world else p world) := by
  simp [FramedClaim.observe, missing]

end Laiu.OriginSemantics
