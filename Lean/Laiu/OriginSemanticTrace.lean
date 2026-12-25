import Laiu.OriginKnowledgeJoin

/-! ORIGIN-42: ordered semantic dependency reads of the existing eager,
pure evaluator, including attempted free reads, resolved domain requests,
and grounded full atoms. Missing responses are genuine dependencies.
No change to the evaluator or assumption of global refinement. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment someTruth allTruth)
universe u v w z d

inductive SemanticRead (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  | free (key : V)
  | domain (key : D) (args : List E)
  | atom (key : Atom E R F)
  deriving DecidableEq

def SemanticRead.agrees {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (token : SemanticRead E V R F D) (old new : KnowledgeState E V R F D) : Prop :=
  match token with
  | .free key => old.free key = new.free key
  | .domain key args => old.domains key args = new.domains key args
  | .atom key => old.model key = new.model key

def SemanticAgreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (trace : List (SemanticRead E V R F D)) (old new : KnowledgeState E V R F D) : Prop :=
  ∀ token ∈ trace, token.agrees old new

private theorem agrees_left {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {xs ys : List (SemanticRead E V R F D)} {old new : KnowledgeState E V R F D}
    (h : SemanticAgreement (xs ++ ys) old new) : SemanticAgreement xs old new :=
  fun token mem => h token (List.mem_append.mpr (Or.inl mem))
private theorem agrees_right {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {xs ys : List (SemanticRead E V R F D)} {old new : KnowledgeState E V R F D}
    (h : SemanticAgreement (xs ++ ys) old new) : SemanticAgreement ys old new :=
  fun token mem => h token (List.mem_append.mpr (Or.inr mem))

private theorem agrees_flatten_member {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (members : List E) (f : E → List (SemanticRead E V R F D))
    (old new : KnowledgeState E V R F D) (h : SemanticAgreement (members.map f).flatten old new)
    (x : E) (mem : x ∈ members) : SemanticAgreement (f x) old new :=
  fun token occurs => h token (List.mem_flatten.mpr ⟨f x,List.mem_map.mpr ⟨x,mem,rfl⟩,occurs⟩)

private def argumentReads {E : Type u} {V : Type v} {n : Nat}
    (a : Argument E (Sum (Fin n) V)) : List V :=
  match a with
  | .variable (.inr key) => [key]
  | _ => []

/-- Actual argument resolution stops at the first missing value. The
failed free lookup itself appears; later unvisited arguments do not. -/
def argumentFreeTrace {E : Type u} {V : Type v} {n : Nat}
    (bound : Fin n → E) (free : V → Option E) :
    List (Argument E (Sum (Fin n) V)) → List V
  | [] => []
  | a::rest => argumentReads a ++
    match a.resolve (environment bound free) with
    | none => []
    | some _ => argumentFreeTrace bound free rest

private theorem argument_agreement {E : Type u} {V : Type v} {n : Nat}
    (a : Argument E (Sum (Fin n) V)) (bound : Fin n → E) (old new : V → Option E)
    (agree : ∀ key ∈ argumentReads a, old key = new key) :
    a.resolve (environment bound old) = a.resolve (environment bound new) := by
  cases a with
  | entity e => rfl
  | «variable» key =>
    cases key with
    | inl i => rfl
    | inr v => exact agree v (by simp [argumentReads])

theorem argument_free_agreement {E : Type u} {V : Type v} {n : Nat}
    (args : List (Argument E (Sum (Fin n) V))) (bound : Fin n → E)
    (old new : V → Option E) (agree : ∀ key ∈ argumentFreeTrace bound old args, old key = new key) :
    argumentFreeTrace bound old args = argumentFreeTrace bound new args ∧
      resolveArgs (environment bound old) args = resolveArgs (environment bound new) args := by
  induction args with
  | nil => exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    have head := argument_agreement a bound old new (fun key mem =>
      agree key (by simp only [argumentFreeTrace]; exact List.mem_append.mpr (Or.inl mem)))
    simp only [argumentFreeTrace,resolveArgs]
    rw [← head]
    cases h : a.resolve (environment bound old) with
    | none => exact ⟨rfl,rfl⟩
    | some value =>
      have tail : ∀ key ∈ argumentFreeTrace bound old rest, old key = new key := by
        intro key mem
        apply agree key
        simp only [argumentFreeTrace,h]
        exact List.mem_append.mpr (Or.inr mem)
      have same := ih tail
      simp only [same.1,same.2, and_self]

private theorem agrees_free_args {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (args : List (Argument E (Sum (Fin n) V))) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D)
    (agree : SemanticAgreement ((argumentFreeTrace bound old.free args).map SemanticRead.free) old new) :
    argumentFreeTrace bound old.free args = argumentFreeTrace bound new.free args ∧
      resolveArgs (environment bound old.free) args = resolveArgs (environment bound new.free) args :=
  argument_free_agreement args bound old.free new.free (fun key mem =>
    agree (.free key) (List.mem_map.mpr ⟨key,mem,rfl⟩))

private theorem ground_resolved_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    (claim : OpenClaim E V R F) (old new : V → Option E)
    (same : resolveArgs old claim.atom.arguments = resolveArgs new claim.atom.arguments) :
    claim.ground old = claim.ground new := by
  unfold OpenClaim.ground
  split <;> split <;> simp_all

def domainSemanticTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (domain : Domain E (Sum (Fin n) V) D) (bound : Fin n → E) (free : V → Option E) :
    List (SemanticRead E V R F D) :=
  match domain with
  | .fixed _ => []
  | .request key args => (argumentFreeTrace bound free args).map SemanticRead.free ++
    match resolveArgs (environment bound free) args with
    | none => []
    | some values => [.domain key values]

theorem domain_semantic_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D)
    (agree : SemanticAgreement (domainSemanticTrace domain bound old.free) old new) :
    domainSemanticTrace domain bound old.free = (@domainSemanticTrace E V R F D n domain bound new.free) ∧
      domain.resolve (environment bound old.free) old.domains =
        domain.resolve (environment bound new.free) new.domains := by
  cases domain with
  | fixed members => exact ⟨rfl,rfl⟩
  | request key args =>
    simp only [domainSemanticTrace] at agree ⊢
    have same := agrees_free_args args bound old new (agrees_left agree)
    simp only [same.1,Domain.resolve,← same.2]
    cases resolved : resolveArgs (environment bound old.free) args with
    | none => exact ⟨trivial,rfl⟩
    | some values =>
      have answer : old.domains key values = new.domains key values :=
        agree (.domain key values) (by simp [resolved])
      simp [answer]

/-- An explicit trace of semantic dependencies, not a CPU call trace.
Both connective children and all finite quantifier members are traversed,
as in the pure eager evaluator. Bound reads are fixed by the environment. -/
def Formula.semanticTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (state : KnowledgeState E V R F D) : List (SemanticRead E V R F D) :=
  match formula with
  | .claim c => (argumentFreeTrace bound state.free c.atom.arguments).map SemanticRead.free ++
    match c.ground (environment bound state.free) with
    | none => []
    | some g => [.atom g.atom]
  | .negated body => body.semanticTrace bound state
  | .andAlso left right | .orElse left right => left.semanticTrace bound state ++ right.semanticTrace bound state
  | .any domain body | .every domain body => domainSemanticTrace domain bound state.free ++
    match domain.resolve (environment bound state.free) state.domains with
    | none => []
    | some members => (members.map fun e => body.semanticTrace (Fin.cases e bound) state).flatten

theorem semantic_trace_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D) (agree : SemanticAgreement (formula.semanticTrace bound old) old new) :
    formula.semanticTrace bound old = formula.semanticTrace bound new ∧
      formula.eval bound old.free old.domains old.model = formula.eval bound new.free new.domains new.model := by
  induction formula with
  | claim c =>
    simp only [Formula.semanticTrace] at agree ⊢
    have args := agrees_free_args c.atom.arguments bound old new (agrees_left agree)
    have ground := ground_resolved_agreement c (environment bound old.free) (environment bound new.free) args.2
    simp only [args.1,Formula.eval,← ground]
    cases g : c.ground (environment bound old.free) with
    | none => exact ⟨trivial,rfl⟩
    | some claim =>
      have answer : old.model claim.atom = new.model claim.atom :=
        agree (.atom claim.atom) (by simp [g])
      simp [Claim.truth,answer]
  | negated body ih =>
    have same := ih bound agree
    exact ⟨same.1,congrArg negTruth same.2⟩
  | andAlso left right ihl ihr =>
    have hl := ihl bound (agrees_left agree)
    have hr := ihr bound (agrees_right agree)
    simp only [Formula.semanticTrace,Formula.eval,hl.1,hr.1,hl.2,hr.2,and_self]
  | orElse left right ihl ihr =>
    have hl := ihl bound (agrees_left agree)
    have hr := ihr bound (agrees_right agree)
    simp only [Formula.semanticTrace,Formula.eval,hl.1,hr.1,hl.2,hr.2,and_self]
  | any domain body ih | every domain body ih =>
    simp only [Formula.semanticTrace] at agree
    simp only [Formula.semanticTrace,Formula.eval]
    have same := domain_semantic_agreement domain bound old new (agrees_left agree)
    rw [← same.1,← same.2]
    cases resolved : domain.resolve (environment bound old.free) old.domains with
    | none => exact ⟨rfl,rfl⟩
    | some members =>
      rw [resolved] at agree
      have child (e : E) (mem : e ∈ members) :=
        ih (Fin.cases e bound) (agrees_flatten_member members _ old new (agrees_right agree) e mem)
      constructor
      · congr 1
        apply congrArg List.flatten
        apply List.map_congr_left
        intro e mem
        exact (child e mem).1
      · simp only [Option.bind_some]
        congr 1
        apply List.map_congr_left
        intro e mem
        exact (child e mem).2

def SemanticRead.check {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (token : SemanticRead E V R F D)
    (old new : KnowledgeState E V R F D) : Bool :=
  match token with
  | .free key => decide (old.free key = new.free key)
  | .domain key args => decide (old.domains key args = new.domains key args)
  | .atom key => decide (old.model key = new.model key)

theorem semantic_read_check_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (token : SemanticRead E V R F D)
    (old new : KnowledgeState E V R F D) :
    token.check old new = true ↔ token.agrees old new := by
  cases token <;> simp [SemanticRead.check,SemanticRead.agrees]

def checkSemanticTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (trace : List (SemanticRead E V R F D)) (old new : KnowledgeState E V R F D) : Bool :=
  trace.all (fun token => token.check old new)

theorem check_semantic_trace_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (trace : List (SemanticRead E V R F D)) (old new : KnowledgeState E V R F D) :
    checkSemanticTrace trace old new = true ↔ SemanticAgreement trace old new := by
  simp [checkSemanticTrace,SemanticAgreement,List.all_eq_true,semantic_read_check_iff]

/-- Optional reuse of a previously checked trace and result, including an
unknown result. The old formula/binding and original trace/result are
proven inputs. If any visited response changed, evaluate anew. -/
def Formula.evalAfterTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D) (trace : List (SemanticRead E V R F D))
    (previous : Option Bool)
    (_traceChecked : trace = formula.semanticTrace bound old)
    (_resultChecked : previous = formula.eval bound old.free old.domains old.model) : Option Bool :=
  if checkSemanticTrace trace old new then previous
  else formula.eval bound new.free new.domains new.model

theorem eval_after_trace_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D) (trace : List (SemanticRead E V R F D))
    (previous : Option Bool)
    (traceChecked : trace = formula.semanticTrace bound old)
    (resultChecked : previous = formula.eval bound old.free old.domains old.model) :
    formula.evalAfterTrace bound old new trace previous traceChecked resultChecked =
      formula.eval bound new.free new.domains new.model := by
  unfold Formula.evalAfterTrace
  split
  · rename_i h
    have agree := (check_semantic_trace_iff trace old new).1 h
    rw [traceChecked] at agree
    exact resultChecked.trans (semantic_trace_agreement formula bound old new agree).2
  · rfl

end Laiu.OriginQuantification.Dependent
