import Laiu.OriginSemantics

/-! ORIGIN-04 · open relational claims, independent variable identity.
An assignment is supplied by the caller. A variable key may include a binder
identity; the semantic scope of an atom does not implicitly bind variables.
No quantifier, human syntax, default entity or identity inference is assumed. -/
namespace Laiu.OriginBinding

open OriginSemantics
universe u v w z k

inductive Argument (E : Type u) (V : Type v) where
  | entity (value : E)
  | variable (key : V)
  deriving DecidableEq

def Argument.resolve {E : Type u} {V : Type v}
    (assignment : V → Option E) : Argument E V → Option E
  | .entity e => some e
  | .variable v => assignment v

/-- Substitution changes variable positions only. It may rename a variable
    or replace it by an entity; it cannot change an explicit entity. -/
def Argument.substitute {E : Type u} {V : Type v} {U : Type k}
    (replacement : V → Argument E U) : Argument E V → Argument E U
  | .entity e => .entity e
  | .variable v => replacement v

abbrev OpenClaim (E : Type u) (V : Type v) (R : Type w) (F : Type z) :=
  Claim (Argument E V) R F

def resolveArgs {E : Type u} {V : Type v} (assignment : V → Option E) :
    List (Argument E V) → Option (List E)
  | [] => some []
  | a :: rest => do
    let value ← a.resolve assignment
    let values ← resolveArgs assignment rest
    return value :: values

theorem resolveArgs_length {E : Type u} {V : Type v} (assignment : V → Option E)
    (args : List (Argument E V)) (values : List E)
    (known : resolveArgs assignment args = some values) :
    values.length = args.length := by
  induction args generalizing values with
  | nil => simpa [resolveArgs] using congrArg (Option.map List.length) known.symm
  | cons a rest ih =>
    cases ha : a.resolve assignment with
    | none => simp [resolveArgs, ha] at known
    | some e =>
      cases hr : resolveArgs assignment rest with
      | none => simp [resolveArgs, ha, hr] at known
      | some es =>
        simp [resolveArgs, ha, hr] at known
        subst values
        simp [ih es hr]

theorem unresolved_argument {E : Type u} {V : Type v}
    (assignment : V → Option E) (args : List (Argument E V)) :
    resolveArgs assignment args = none ↔
      ∃ a ∈ args, a.resolve assignment = none := by
  induction args with
  | nil => simp [resolveArgs]
  | cons a rest ih =>
    cases h : a.resolve assignment with
    | none => simp [resolveArgs, h]
    | some e =>
      cases hr : resolveArgs assignment rest <;>
        simp [resolveArgs, h, hr] at ih ⊢
      all_goals exact ih

/-- Unmentioned variables cannot change the interpretation of a list. -/
theorem resolveArgs_agreement {E : Type u} {V : Type v}
    (args : List (Argument E V)) (first second : V → Option E)
    (agree : ∀ v, Argument.variable v ∈ args → first v = second v) :
    resolveArgs first args = resolveArgs second args := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    have tail : ∀ v, Argument.variable v ∈ rest → first v = second v :=
      fun v hv => agree v (List.mem_cons_of_mem _ hv)
    have head : a.resolve first = a.resolve second := by
      cases a with
      | entity _ => rfl
      | «variable» v => exact agree v (List.mem_cons_self ..)
    simp [resolveArgs, head, ih tail]

def OpenClaim.ground {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    (c : OpenClaim E V R F) (assignment : V → Option E) : Option (Claim E R F) :=
  match h : resolveArgs assignment c.atom.arguments with
  | none => none
  | some values => some ⟨⟨c.atom.relation, values, c.atom.scope,
      (resolveArgs_length assignment c.atom.arguments values h).trans c.atom.admissible⟩,
      c.negative⟩

theorem ground_missing_variable {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    (c : OpenClaim E V R F) (assignment : V → Option E) :
    c.ground assignment = none ↔
      ∃ v, Argument.variable v ∈ c.atom.arguments ∧ assignment v = none := by
  have h : c.ground assignment = none ↔ resolveArgs assignment c.atom.arguments = none := by
    unfold OpenClaim.ground
    split <;> simp_all
  rw [h, unresolved_argument]
  constructor
  · rintro ⟨a, ha, hv⟩
    cases a with
    | entity _ => simp [Argument.resolve] at hv
    | «variable» v => exact ⟨v, ha, hv⟩
  · rintro ⟨v, hv, missing⟩
    exact ⟨.variable v, hv, missing⟩

theorem ground_preserves_signature {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    (c : OpenClaim E V R F) (assignment : V → Option E) (g : Claim E R F)
    (known : c.ground assignment = some g) :
    g.atom.relation = c.atom.relation ∧ g.atom.scope = c.atom.scope ∧
      g.negative = c.negative ∧ g.atom.arguments.length = c.atom.arguments.length := by
  unfold OpenClaim.ground at known
  split at known
  · contradiction
  · cases known
    exact ⟨rfl, rfl, rfl, resolveArgs_length _ _ _ ‹_›⟩

theorem ground_assignment_agreement {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} (c : OpenClaim E V R F) (first second : V → Option E)
    (agree : ∀ v, Argument.variable v ∈ c.atom.arguments → first v = second v) :
    c.ground first = c.ground second := by
  have same := resolveArgs_agreement c.atom.arguments first second agree
  unfold OpenClaim.ground
  split
  next h =>
    have h' := same.symm.trans h
    split
    · rfl
    next values h₂ =>
      rw [h'] at h₂
      contradiction
  next values h =>
    have h' := same.symm.trans h
    split
    next h₂ =>
      rw [h'] at h₂
      contradiction
    next other h₂ =>
      rw [h'] at h₂
      cases h₂
      rfl

def OpenClaim.substitute {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} (c : OpenClaim E V R F)
    (replacement : V → Argument E U) : OpenClaim E U R F :=
  ⟨⟨c.atom.relation, c.atom.arguments.map (Argument.substitute replacement),
      c.atom.scope, by simpa using c.atom.admissible⟩, c.negative⟩

theorem resolve_substitution {E : Type u} {V : Type v} {U : Type k}
    (args : List (Argument E V)) (replacement : V → Argument E U)
    (assignment : U → Option E) :
    resolveArgs assignment (args.map (Argument.substitute replacement)) =
      resolveArgs (fun v => (replacement v).resolve assignment) args := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp [resolveArgs, Argument.substitute, Argument.resolve, ih]

/-- Grounding after any explicitly specified substitution agrees with
    grounding directly under the induced assignment. Arbitrary collapsing
    maps are not claimed to preserve all assignments or quantifier meaning. -/
theorem ground_substitution {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} (c : OpenClaim E V R F)
    (replacement : V → Argument E U) (assignment : U → Option E) :
    (c.substitute replacement).ground assignment =
      c.ground (fun v => (replacement v).resolve assignment) := by
  unfold OpenClaim.ground OpenClaim.substitute
  split
  next h =>
    have h' := (resolve_substitution c.atom.arguments replacement assignment).symm.trans h
    split
    · rfl
    next values h₂ =>
      rw [h'] at h₂
      contradiction
  next values h =>
    have h' := (resolve_substitution c.atom.arguments replacement assignment).symm.trans h
    split
    next h₂ =>
      rw [h'] at h₂
      contradiction
    next other h₂ =>
      rw [h'] at h₂
      cases h₂
      rfl

theorem ground_truth_substitution {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} (c : OpenClaim E V R F)
    (replacement : V → Argument E U) (assignment : U → Option E)
    (model : Atom E R F → Option Bool) :
    ((c.substitute replacement).ground assignment).bind (fun g => g.truth model) =
      (c.ground (fun v => (replacement v).resolve assignment)).bind
        (fun g => g.truth model) := by
  rw [ground_substitution]

/-- Different binders can reuse a local key without sharing a participant. -/
private abbrev Key := Bool × Nat
private def first : Key := (false, 0)
private def second : Key := (true, 0)

private def pair (relation : Nat) (a b : Argument Bool Key) (scope : Nat)
    (negative : Bool := false) : OpenClaim Bool Key Nat Nat :=
  ⟨⟨⟨relation, 2⟩, [a, b], scope, rfl⟩, negative⟩

private def assigned : Key → Option Bool
  | (binder, 0) => some binder
  | _ => none

private def relationModel (a : Atom Bool Nat Nat) : Option Bool :=
  if a.scope != 7 then none
  else match a.relation.key, a.arguments with
  | 0, [x, y] => some (!x && y)
  | 1, [x, y] => some (x && y)
  | _, _ => none

private def firstClaim (v : Key) := pair 0 (.variable v) (.entity true) 7
private def secondClaim (v : Key) := pair 1 (.variable v) (.entity true) 7
private def evaluate (c : OpenClaim Bool Key Nat Nat) (env : Key → Option Bool) :=
  (c.ground env).bind (fun g => g.truth relationModel)

/-- A concrete relation-model counterexample: independent witnesses satisfy
    both claims; fusing the two identically spelled local keys cannot. -/
theorem independent_bindings_not_shared :
    (evaluate (firstClaim first) assigned = some true ∧
     evaluate (secondClaim second) assigned = some true) ∧
    ¬ ∃ value : Bool, evaluate (firstClaim first) (fun _ => some value) = some true ∧
       evaluate (secondClaim first) (fun _ => some value) = some true := by
  constructor
  · exact ⟨rfl, rfl⟩
  · rintro ⟨value, h₁, h₂⟩
    cases value <;> contradiction

example : (pair 0 (.variable first) (.variable first) 7).ground assigned =
    some ⟨⟨⟨0, 2⟩, [false, false], 7, rfl⟩, false⟩ := by decide
example : (pair 0 (.variable first) (.variable second) 7 true).ground assigned =
    some ⟨⟨⟨0, 2⟩, [false, true], 7, rfl⟩, true⟩ := by decide
example : evaluate (pair 0 (.variable (false, 1)) (.entity true) 7 true) assigned = none := by decide
example : evaluate (pair 0 (.variable first) (.entity true) 8 true) assigned = none := by decide
example : evaluate (pair 0 (.variable first) (.entity true) 7 true) assigned = some false := by decide
example : (pair 0 (.variable first) (.variable second) 7).ground (fun _ => none) = none := by decide
example : (pair 0 (.entity false) (.entity true) 7).ground (fun _ => none) =
    some ⟨⟨⟨0, 2⟩, [false, true], 7, rfl⟩, false⟩ := by decide

-- Explicit correspondences; the same local ID in two binders is not
-- implicitly identified, and replacing a variable never rewrites an entity.
example : ((pair 0 (.variable first) (.variable second) 7).substitute
    (fun key => Argument.variable (key.1, key.2 + 1))).ground
      (fun key => if key.2 == 1 then some key.1 else none) =
    (pair 0 (.variable first) (.variable second) 7).ground assigned := by decide
example : ((pair 0 (.variable first) (.entity false) 7).substitute
    (fun _ => Argument.entity true : Key → Argument Bool Key)).ground (fun _ => none) =
    some ⟨⟨⟨0, 2⟩, [true, false], 7, rfl⟩, false⟩ := by decide

private def options : List (Option Bool) := [none, some false, some true]
private def keys : List (Argument Bool Key) :=
  [.entity false, .entity true, .variable first, .variable second]

private def shapes : Nat → List (List (Argument Bool Key))
  | 0 => [[]]
  | n + 1 => keys.flatMap (fun a => (shapes n).map (a :: ·))

private def casesToThree := (List.range 4).flatMap shapes

private def finiteAssignment (a b : Option Bool) : Key → Option Bool
  | (false, 0) => a
  | (true, 0) => b
  | _ => none

/-- Independent standard-library traversal as reference, not the tested
    resolveArgs implementation. Every field of the resulting claim is checked. -/
private def agrees (args : List (Argument Bool Key)) (env : Key → Option Bool)
    (rel scope : Nat) (negative : Bool) : Bool :=
  let c : OpenClaim Bool Key Nat Nat := ⟨⟨⟨rel, args.length⟩, args, scope, rfl⟩, negative⟩
  let expected : Option (Nat × Nat × List Bool × Nat × Bool) :=
    (args.mapM (fun (arg : Argument Bool Key) => match arg with
      | .entity e => some e
      | .variable v => env v)).map (fun es => (rel, args.length, es, scope, negative))
  (c.ground env).map (fun g => (g.atom.relation.key, g.atom.relation.arity,
    g.atom.arguments, g.atom.scope, g.negative)) == expected

private def groundMatrix : Bool :=
  casesToThree.all (fun args =>
    options.all (fun a => options.all (fun b =>
      [0, 1].all (fun rel => [7, 8].all (fun scope => [false, true].all (fun negative =>
        agrees args (finiteAssignment a b) rel scope negative))))))

private def substitutionsAgree (args : List (Argument Bool Key))
    (env : Key → Option Bool) (a b : Argument Bool Key) : Bool :=
  let c : OpenClaim Bool Key Nat Nat := ⟨⟨⟨2, args.length⟩, args, 7, rfl⟩, true⟩
  let replacement : Key → Argument Bool Key := fun key => if key.1 then b else a
  let expected := c.ground (fun v => match replacement v with
    | .entity e => some e
    | .variable key => env key)
  ((c.substitute replacement).ground env) == expected

private def substituteMatrix : Bool :=
  casesToThree.all (fun args =>
    options.all (fun a => options.all (fun b =>
      keys.all (fun x => keys.all (fun y =>
        substitutionsAgree args (finiteAssignment a b) x y)))))

-- 85 argument lists, 9 partial assignments, 2 relations, 2 scopes and 2
-- polarities; 16 explicit substitution maps per argument list/assignment.
example : casesToThree.length = 85 := by decide
example : groundMatrix = true := by native_decide
example : substituteMatrix = true := by native_decide

end Laiu.OriginBinding
