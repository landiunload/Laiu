import Laiu.OriginSemantics

/-! ORIGIN-01 · conditional bridge for a resolved action fragment.
The human-facing model is separate from the relational kernel. It is not
a proof of the complete Laiu parser. -/
namespace Laiu.OriginBridge

open Laiu.OriginSemantics

universe u v w x y z k

/- Human-facing labels occur only below this boundary. Relations and scopes
   are supplied, not inferred from relative wording. -/
inductive Role where
  | speaker | listener

def Role.flip : Role → Role
  | .speaker => .listener
  | .listener => .speaker

structure SurfaceAction (V : Type x) (T : Type y) where
  role : Role
  verb : V
  clock : T
  negative : Bool

def SurfaceAction.flip {V : Type x} {T : Type y} (action : SurfaceAction V T) :=
  {action with role := action.role.flip}

structure SurfaceMap (E : Type u) (R : Type v) (F : Type w) (V : Type x) (T : Type y) where
  speaker : E
  listener : E
  relation : V → Option (Relation R)
  scope : T → Option F

def SurfaceMap.resolve {E : Type u} {R : Type v} {F : Type w} {V : Type x} {T : Type y}
    (m : SurfaceMap E R F V T) : Role → E
  | .speaker => m.speaker
  | .listener => m.listener

def SurfaceMap.reverse {E : Type u} {R : Type v} {F : Type w} {V : Type x} {T : Type y}
    (m : SurfaceMap E R F V T) := {m with speaker := m.listener, listener := m.speaker}

def lower {E : Type u} {R : Type v} {F : Type w} {V : Type x} {T : Type y}
    (m : SurfaceMap E R F V T) (action : SurfaceAction V T) : Option (Claim E R F) :=
  match m.relation action.verb, m.scope action.clock with
  | some rel, some scope =>
    if h : rel.arity = 1 then
      some ⟨⟨rel, [m.resolve action.role], scope, h.symm⟩, action.negative⟩
    else none
  | _, _ => none

theorem perspective_preserves_claim {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (m : SurfaceMap E R F V T) (a : SurfaceAction V T) :
    lower m.reverse a.flip = lower m a := by
  cases a with
  | mk role verb clock negative => cases role <;> rfl

theorem perspective_preserves_truth {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (m : SurfaceMap E R F V T) (a : SurfaceAction V T)
    (model : Atom E R F → Option Bool) :
    (lower m.reverse a.flip).bind (fun c => c.truth model) =
      (lower m a).bind (fun c => c.truth model) := by
  rw [perspective_preserves_claim]

theorem missing_relation_rejected {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (m : SurfaceMap E R F V T) (a : SurfaceAction V T)
    (h : m.relation a.verb = none) : lower m a = none := by
  simp [lower, h]

theorem missing_scope_rejected {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (m : SurfaceMap E R F V T) (a : SurfaceAction V T)
    (h : m.scope a.clock = none) : lower m a = none := by
  cases r : m.relation a.verb <;> simp [lower, r, h]

theorem wrong_arity_rejected {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (m : SurfaceMap E R F V T) (a : SurfaceAction V T)
    (rel : Relation R) (readRel : m.relation a.verb = some rel)
    (wrong : rel.arity ≠ 1) : lower m a = none := by
  cases scope : m.scope a.clock <;> simp [lower, readRel, scope, wrong]

/-- The same relative label refers to a different entity after a role swap. -/
theorem unchanged_surface_changes_referent {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (m : SurfaceMap E R F V T) (a : SurfaceAction V T)
    (rel : Relation R) (scope : F) (readRel : m.relation a.verb = some rel)
    (readScope : m.scope a.clock = some scope) (arity : rel.arity = 1)
    (distinct : m.speaker ≠ m.listener) : lower m.reverse a ≠ lower m a := by
  cases a with
  | mk role verb clock negative =>
    cases role <;> simp [lower, readRel, readScope, arity, SurfaceMap.reverse,
      SurfaceMap.resolve, distinct, Ne.symm distinct]

structure RenderMap (E : Type u) (R : Type v) (F : Type w) (V : Type x) (T : Type y) where
  role : E → Option Role
  verb : Relation R → Option V
  clock : F → Option T

def lift {E : Type u} {R : Type v} {F : Type w} {V : Type x} {T : Type y}
    (m : RenderMap E R F V T) (c : Claim E R F) : Option (SurfaceAction V T) :=
  match c.atom.arguments with
  | [entity] =>
    match m.role entity, m.verb c.atom.relation, m.clock c.atom.scope with
    | some role, some verb, some clock => some ⟨role, verb, clock, c.negative⟩
    | _, _, _ => none
  | _ => none

/-- The round trip is conditional on actual inverse correspondences. No
    non-injective or missing correspondence is repaired by a guess. -/
theorem lift_lower {E : Type u} {R : Type v} {F : Type w} {V : Type x} {T : Type y}
    (m : SurfaceMap E R F V T) (render : RenderMap E R F V T) (a : SurfaceAction V T)
    (rel : Relation R) (scope : F) (readRel : m.relation a.verb = some rel)
    (readScope : m.scope a.clock = some scope) (arity : rel.arity = 1)
    (roleBack : render.role (m.resolve a.role) = some a.role)
    (verbBack : render.verb rel = some a.verb) (clockBack : render.clock scope = some a.clock) :
    (lower m a).bind (lift render) = some a := by
  cases a
  simp [lower, lift, readRel, readScope, arity, roleBack, verbBack, clockBack]

/-- Conversely, a unary claim is recoverable if all its surface and forward
    correspondences exist and agree. Other core claims need not be expressible. -/
theorem lower_lift {E : Type u} {R : Type v} {F : Type w} {V : Type x} {T : Type y}
    (m : SurfaceMap E R F V T) (render : RenderMap E R F V T) (c : Claim E R F)
    (entity : E) (one : c.atom.arguments = [entity])
    (role : Role) (verb : V) (clock : T)
    (roleRead : render.role entity = some role)
    (verbRead : render.verb c.atom.relation = some verb)
    (clockRead : render.clock c.atom.scope = some clock)
    (entityBack : m.resolve role = entity)
    (relBack : m.relation verb = some c.atom.relation)
    (scopeBack : m.scope clock = some c.atom.scope) :
    (lift render c).bind (lower m) = some c := by
  cases c with
  | mk atom negative =>
    cases atom with
    | mk rel args scope admissible =>
      change args = [entity] at one
      subst args
      have arity : rel.arity = 1 := admissible.symm
      simp [lift, lower, roleRead, verbRead, clockRead, entityBack, relBack, scopeBack, arity]

/-! A cached correspondence belongs to an explicitly resolved anchor. The
    relation between distinct reference systems is not inferred here. -/

def lowerAt {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (resolved actual : A) (m : SurfaceMap E R F V T)
    (a : SurfaceAction V T) : Option (Claim E R F) :=
  if resolved = actual then lower m a else none

def liftAt {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    {V : Type x} {T : Type y} (resolved actual : A) (m : RenderMap E R F V T)
    (c : Claim E R F) : Option (SurfaceAction V T) :=
  if resolved = actual then lift m c else none

theorem stale_lower_rejected {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} {V : Type x} {T : Type y} (resolved actual : A)
    (m : SurfaceMap E R F V T) (a : SurfaceAction V T) (stale : resolved ≠ actual) :
    lowerAt resolved actual m a = none := by
  simp [lowerAt, stale]

theorem stale_lift_rejected {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} {V : Type x} {T : Type y} (resolved actual : A)
    (m : RenderMap E R F V T) (c : Claim E R F) (stale : resolved ≠ actual) :
    liftAt resolved actual m c = none := by
  simp [liftAt, stale]

theorem matching_lower_preserved {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} {V : Type x} {T : Type y} (anchor : A)
    (m : SurfaceMap E R F V T) (a : SurfaceAction V T) :
    lowerAt anchor anchor m a = lower m a := by
  simp [lowerAt]

theorem matching_lift_preserved {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} {V : Type x} {T : Type y} (anchor : A)
    (m : RenderMap E R F V T) (c : Claim E R F) :
    liftAt anchor anchor m c = lift m c := by
  simp [liftAt]

/-- Independent namespaced scope keys cannot coincide merely because their
    local interval IDs coincide. Actual cross-reference alignment is external. -/
theorem independent_reference_distinct {Reference : Type z} {Interval : Type k}
    (left right : Reference) (first second : Interval) (different : left ≠ right) :
    (left, first) ≠ (right, second) := by
  intro equal
  exact different (congrArg Prod.fst equal)

end Laiu.OriginBridge
