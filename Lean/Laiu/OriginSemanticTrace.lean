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

/-- For a partial quantifier, a single decisive witness (existential true,
universal false) suffices. Otherwise retain all members, including unknowns.
This is a sufficient certificate, not a minimum-cardinality dependency set. -/
def decisionMembers {A : Type u} (decisive : Bool)
    (members : List A) (answer : A → Option Bool) : List A :=
  match members.find? (fun e => answer e == some decisive) with
  | some e => [e]
  | none => members

theorem decision_member_subset {A : Type u} (decisive : Bool)
    (members : List A) (answer : A → Option Bool) (x : A)
    (mem : x ∈ decisionMembers decisive members answer) : x ∈ members := by
  unfold decisionMembers at mem
  split at mem
  · rename_i e found
    have same : x = e := by simpa using mem
    subst x
    exact List.mem_of_find?_eq_some found
  · exact mem

private def decisionTruth (decisive : Bool) (values : List (Option Bool)) : Option Bool :=
  if decisive then someTruth values else allTruth values

private theorem decision_truth_witness (decisive : Bool) (values : List (Option Bool))
    (h : some decisive ∈ values) : decisionTruth decisive values = some decisive := by
  cases decisive with
  | false => exact (OriginQuantification.all_false_iff values).2 h
  | true => exact (OriginQuantification.some_true_iff values).2 h

private theorem decision_members_agreement {A : Type u} (decisive : Bool)
    (members : List A) (old new : A → Option Bool)
    (agree : ∀ e ∈ decisionMembers decisive members old, old e = new e) :
    decisionTruth decisive (members.map old) = decisionTruth decisive (members.map new) := by
  unfold decisionMembers at agree
  split at agree
  · rename_i e found
    have mem := List.mem_of_find?_eq_some found
    have witness : old e = some decisive := by
      simpa using List.find?_some found
    have current : new e = some decisive := (agree e (by simp)).symm.trans witness
    rw [decision_truth_witness decisive _ (List.mem_map.mpr ⟨e,mem,witness⟩),
      decision_truth_witness decisive _ (List.mem_map.mpr ⟨e,mem,current⟩)]
  · exact congrArg (decisionTruth decisive) (List.map_congr_left agree)

/-- Unlike the eager semantic trace, this certificate may omit branches
whose truth cannot affect an already decisive result. Domain responses
remain dependencies, even when only one member is retained. The trace is
constructed under the old state and is not claimed to be the new trace. -/
def Formula.decisionTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (state : KnowledgeState E V R F D) : List (SemanticRead E V R F D) :=
  match formula with
  | .claim c => (Formula.claim c).semanticTrace bound state
  | .negated body => body.decisionTrace bound state
  | .andAlso left right =>
    if left.eval bound state.free state.domains state.model = some false then
      left.decisionTrace bound state
    else if right.eval bound state.free state.domains state.model = some false then
      right.decisionTrace bound state
    else left.decisionTrace bound state ++ right.decisionTrace bound state
  | .orElse left right =>
    if left.eval bound state.free state.domains state.model = some true then
      left.decisionTrace bound state
    else if right.eval bound state.free state.domains state.model = some true then
      right.decisionTrace bound state
    else left.decisionTrace bound state ++ right.decisionTrace bound state
  | .any domain body => domainSemanticTrace domain bound state.free ++
    match domain.resolve (environment bound state.free) state.domains with
    | none => []
    | some members =>
      ((decisionMembers true members (fun e => body.eval (Fin.cases e bound)
        state.free state.domains state.model)).map fun e => body.decisionTrace (Fin.cases e bound) state).flatten
  | .every domain body => domainSemanticTrace domain bound state.free ++
    match domain.resolve (environment bound state.free) state.domains with
    | none => []
    | some members =>
      ((decisionMembers false members (fun e => body.eval (Fin.cases e bound)
        state.free state.domains state.model)).map fun e => body.decisionTrace (Fin.cases e bound) state).flatten

private theorem conj_false_left (x : Option Bool) : conjTruth (some false) x = some false := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl
private theorem disj_true_left (x : Option Bool) : disjTruth (some true) x = some true := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

private theorem conj_false_right (x : Option Bool) : conjTruth x (some false) = some false := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl
private theorem disj_true_right (x : Option Bool) : disjTruth x (some true) = some true := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

theorem decision_trace_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D)
    (agree : SemanticAgreement (formula.decisionTrace bound old) old new) :
    formula.eval bound old.free old.domains old.model = formula.eval bound new.free new.domains new.model := by
  induction formula with
  | claim c => exact (semantic_trace_agreement (.claim c) bound old new agree).2
  | negated body ih => exact congrArg negTruth (ih bound agree)
  | andAlso left right ihl ihr =>
    simp only [Formula.decisionTrace] at agree
    simp only [Formula.eval]
    split at agree
    · rename_i h
      rw [h,← ihl bound agree,h,conj_false_left,conj_false_left]
    · split at agree
      · rename_i h
        rw [h,← ihr bound agree,h,conj_false_right,conj_false_right]
      · rw [ihl bound (agrees_left agree),ihr bound (agrees_right agree)]
  | orElse left right ihl ihr =>
    simp only [Formula.decisionTrace] at agree
    simp only [Formula.eval]
    split at agree
    · rename_i h
      rw [h,← ihl bound agree,h,disj_true_left,disj_true_left]
    · split at agree
      · rename_i h
        rw [h,← ihr bound agree,h,disj_true_right,disj_true_right]
      · rw [ihl bound (agrees_left agree),ihr bound (agrees_right agree)]
  | any domain body ih =>
    simp only [Formula.decisionTrace] at agree
    simp only [Formula.eval]
    have same := domain_semantic_agreement domain bound old new (agrees_left agree)
    rw [← same.2]
    cases resolved : domain.resolve (environment bound old.free) old.domains with
    | none => rfl
    | some members =>
      rw [resolved] at agree
      simp only [Option.bind_some]
      apply decision_members_agreement true members
      intro e mem
      exact ih (Fin.cases e bound) (agrees_flatten_member _ _ old new (agrees_right agree) e mem)
  | every domain body ih =>
    simp only [Formula.decisionTrace] at agree
    simp only [Formula.eval]
    have same := domain_semantic_agreement domain bound old new (agrees_left agree)
    rw [← same.2]
    cases resolved : domain.resolve (environment bound old.free) old.domains with
    | none => rfl
    | some members =>
      rw [resolved] at agree
      simp only [Option.bind_some]
      apply decision_members_agreement false members
      intro e mem
      exact ih (Fin.cases e bound) (agrees_flatten_member _ _ old new (agrees_right agree) e mem)

/-- A certified decision footprint permits reuse after arbitrary revision
when the selected reads agree. It may preserve a truth whose eager trace
changed. No assumption of refinement, stable witness identity or minimum
footprint is needed. -/
def Formula.evalAfterDecisionTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D) (trace : List (SemanticRead E V R F D))
    (previous : Option Bool)
    (_traceChecked : trace = formula.decisionTrace bound old)
    (_resultChecked : previous = formula.eval bound old.free old.domains old.model) : Option Bool :=
  if checkSemanticTrace trace old new then previous
  else formula.eval bound new.free new.domains new.model

theorem eval_after_decision_trace_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old new : KnowledgeState E V R F D) (trace : List (SemanticRead E V R F D))
    (previous : Option Bool) (traceChecked : trace = formula.decisionTrace bound old)
    (resultChecked : previous = formula.eval bound old.free old.domains old.model) :
    formula.evalAfterDecisionTrace bound old new trace previous traceChecked resultChecked =
      formula.eval bound new.free new.domains new.model := by
  unfold Formula.evalAfterDecisionTrace
  split
  · rename_i h
    have agree := (check_semantic_trace_iff trace old new).1 h
    rw [traceChecked] at agree
    exact resultChecked.trans (decision_trace_agreement formula bound old new agree)
  · rfl

/-- Each retained dependency was visited by the eager interpretation of the
same old state; pruning cannot create a new read. No order equality is
claimed for the two traces. -/
theorem decision_trace_subset {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old : KnowledgeState E V R F D) (token : SemanticRead E V R F D)
    (mem : token ∈ formula.decisionTrace bound old) :
    token ∈ formula.semanticTrace bound old := by
  induction formula with
  | claim c => exact mem
  | negated body ih => exact ih bound mem
  | andAlso left right ihl ihr | orElse left right ihl ihr =>
    simp only [Formula.decisionTrace] at mem
    simp only [Formula.semanticTrace,List.mem_append]
    split at mem
    · exact Or.inl (ihl bound mem)
    · split at mem
      · exact Or.inr (ihr bound mem)
      · rcases List.mem_append.mp mem with l | r
        · exact Or.inl (ihl bound l)
        · exact Or.inr (ihr bound r)
  | any domain body ih | every domain body ih =>
    simp only [Formula.decisionTrace] at mem
    simp only [Formula.semanticTrace,List.mem_append]
    rcases List.mem_append.mp mem with h | h
    · exact Or.inl h
    · right
      cases eq : domain.resolve (environment bound old.free) old.domains with
      | none => simp [eq] at h
      | some members =>
        rw [eq] at h
        obtain ⟨child,inside,used⟩ := List.mem_flatten.mp h
        obtain ⟨e,chosen,rfl⟩ := List.mem_map.mp inside
        exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr
          ⟨e,decision_member_subset _ _ _ e chosen,rfl⟩,ih (Fin.cases e bound) used⟩

private abbrev DecisionFm := Formula Bool Nat Nat Nat Nat
private abbrev DecisionState := KnowledgeState Bool Nat Nat Nat Nat
private def decisionAtom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : DecisionFm n :=
  .claim ⟨⟨⟨0,1⟩,[arg],0,rfl⟩,false⟩
private def decisionState (free : Option Bool) (domain : Option (List Bool))
    (no yes : Option Bool) : DecisionState :=
  ⟨fun _ => free,fun _ _ => domain,
    fun atom => if atom.arguments.head? = some false then no else yes⟩
private def decisionOpts : List (Option Bool) := [none,some false,some true]
private def decisionStates : List DecisionState :=
  decisionOpts.flatMap fun free =>
  ([none,some [],some [false],some [true,false,true]] : List (Option (List Bool))).flatMap fun domain =>
  decisionOpts.flatMap fun f => decisionOpts.map fun t => decisionState free domain f t

private def decisionFormulas : List (DecisionFm 0) :=
  let no : DecisionFm 0 := decisionAtom (.entity false)
  let yes : DecisionFm 0 := decisionAtom (.entity true)
  let body : DecisionFm 1 := decisionAtom (.variable (.inl 0))
  let requested := Domain.request 0 [.variable (.inr 0)]
  [no,.andAlso no yes,.orElse no yes,.negated (.andAlso no yes),
   .any (.fixed [false,true]) body,.every (.fixed [false,true]) body,
   .any requested body,.every requested body,
   .every (.fixed [false,true]) (.orElse body (decisionAtom (.entity true)))]

private def decisionCase (formula : DecisionFm 0) (old new : DecisionState) : Bool :=
  let trace := formula.decisionTrace Fin.elim0 old
  let full := formula.semanticTrace Fin.elim0 old
  let previous := formula.eval Fin.elim0 old.free old.domains old.model
  trace.all (fun token => decide (token ∈ full)) &&
    (formula.evalAfterDecisionTrace Fin.elim0 old new trace previous rfl rfl ==
      formula.eval Fin.elim0 new.free new.domains new.model)
#guard decisionStates.length == 108
#guard decisionFormulas.length == 9
#guard decisionFormulas.all (fun f => decisionStates.all (fun old =>
  decisionStates.all (decisionCase f old)))

private def decisionAny : DecisionFm 0 :=
  .any (.fixed [false,true]) (decisionAtom (.variable (.inl 0)))
private def decisionBefore := decisionState none none none (some true)
private def decisionAfter := decisionState none none (some true) (some true)
-- The selected witness stays true, but an earlier unknown becomes true.
-- The old certificate still suffices even though the newly chosen witness differs.
#guard checkSemanticTrace (decisionAny.decisionTrace Fin.elim0 decisionBefore) decisionBefore decisionAfter
#guard !(checkSemanticTrace (decisionAny.semanticTrace Fin.elim0 decisionBefore) decisionBefore decisionAfter)
#guard decide (decisionAny.decisionTrace Fin.elim0 decisionBefore ≠
  decisionAny.decisionTrace Fin.elim0 decisionAfter)
-- Without a decisive witness, unknown and false are both dependencies.
private def decisionUnknown := decisionState none none none (some false)
#guard (decisionAny.decisionTrace Fin.elim0 decisionUnknown).length == 2

end Laiu.OriginQuantification.Dependent
