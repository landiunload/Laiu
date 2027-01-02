import Laiu.OriginPairedContexts

/-! Explicit higher-arity joint observations. A tuple belongs to the
relation only when the entire tuple was observed together. Even all
pair projections cannot reconstruct the missing higher-order relation.
A sparse trie stores only supplied prefixes, not a Cartesian product
of possible truth values. This is support, not counts or probability. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
universe u v w z d k

inductive JointTruthTuple : Nat → Type where
  | nil : JointTruthTuple 0
  | cons {n : Nat} (value : Option Bool) (rest : JointTruthTuple n) : JointTruthTuple (n+1)
  deriving DecidableEq, Repr

def JointTruthTuple.get : {n : Nat} → JointTruthTuple n → Fin n → Option Bool
  | _, .nil, i => Fin.elim0 i
  | _, .cons head tail, i => Fin.cases head tail.get i

def JointTruthTuple.ofFn : (n : Nat) → (Fin n → Option Bool) → JointTruthTuple n
  | 0, _ => .nil
  | n+1, values => .cons (values 0) (ofFn n (fun i => values i.succ))

theorem joint_truth_get_of_fn (n : Nat) (values : Fin n → Option Bool) (i : Fin n) :
    (JointTruthTuple.ofFn n values).get i = values i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun q => values q.succ) j

/-- Empty is a sparse absent subtree at any arity. Present is the
one actual zero-length tuple, distinct from an absent zero-arity row. -/
inductive JointTruthRelation : Nat → Type where
  | empty {n : Nat} : JointTruthRelation n
  | present : JointTruthRelation 0
  | branch {n : Nat} (unknown knownFalse knownTrue : JointTruthRelation n) :
      JointTruthRelation (n+1)
  deriving Repr

def JointTruthRelation.contains : {n : Nat} → JointTruthRelation n → JointTruthTuple n → Bool
  | _, .empty, _ => false
  | _, .present, .nil => true
  | _, .branch u f t, .cons v rest =>
    match v with
    | none => u.contains rest
    | some false => f.contains rest
    | some true => t.contains rest

def JointTruthRelation.singleton : {n : Nat} → JointTruthTuple n → JointTruthRelation n
  | _, .nil => .present
  | _, .cons v rest =>
    match v with
    | none => .branch (.singleton rest) .empty .empty
    | some false => .branch .empty (.singleton rest) .empty
    | some true => .branch .empty .empty (.singleton rest)

def JointTruthRelation.insert : {n : Nat} → JointTruthRelation n → JointTruthTuple n → JointTruthRelation n
  | _, .empty, row => .singleton row
  | _, .present, .nil => .present
  | _, .branch u f t, .cons v rest =>
    match v with
    | none => .branch (u.insert rest) f t
    | some false => .branch u (f.insert rest) t
    | some true => .branch u f (t.insert rest)

theorem joint_truth_singleton_contains {n : Nat} (row key : JointTruthTuple n) :
    (JointTruthRelation.singleton row).contains key = decide (row = key) := by
  induction row with
  | nil => cases key; rfl
  | cons v rest ih =>
    cases key with
    | cons x tail =>
      rcases v with _ | v
      all_goals rcases x with _ | x
      all_goals try cases v
      all_goals try cases x
      all_goals simp [JointTruthRelation.singleton,JointTruthRelation.contains,ih]

theorem joint_truth_insert_contains {n : Nat}
    (relation : JointTruthRelation n) (row key : JointTruthTuple n) :
    (relation.insert row).contains key = (relation.contains key || decide (row = key)) := by
  induction relation with
  | empty => simp [JointTruthRelation.insert,JointTruthRelation.contains,joint_truth_singleton_contains]
  | present => cases row; cases key; rfl
  | branch u f t ihu ihf iht =>
    cases row with
    | cons v rest =>
      cases key with
      | cons x tail =>
        rcases v with _ | v
        all_goals rcases x with _ | x
        all_goals try cases v
        all_goals try cases x
        all_goals simp [JointTruthRelation.insert,JointTruthRelation.contains,ihu,ihf,iht]

/-- Cached joint support; repeated tuples do not add weight or votes.
No artificial branches are introduced by combining separate rows. -/
def JointTruthRelation.collectFrom {C : Type k} {n : Nat} (observe : C → JointTruthTuple n)
    (prior : JointTruthRelation n) : List C → JointTruthRelation n
  | [] => prior
  | row::rest => collectFrom observe (prior.insert (observe row)) rest

def JointTruthRelation.collectBy {C : Type k} {n : Nat} (observe : C → JointTruthTuple n)
    (rows : List C) : JointTruthRelation n :=
  collectFrom observe .empty rows

theorem joint_truth_collect_from_contains {C : Type k} {n : Nat}
    (observe : C → JointTruthTuple n) (prior : JointTruthRelation n)
    (rows : List C) (key : JointTruthTuple n) :
    (JointTruthRelation.collectFrom observe prior rows).contains key =
      (prior.contains key || rows.any (fun c => decide (observe c = key))) := by
  induction rows generalizing prior with
  | nil => simp [JointTruthRelation.collectFrom]
  | cons row rest ih =>
    simp only [JointTruthRelation.collectFrom,ih,joint_truth_insert_contains,List.any_cons,
      Bool.or_assoc]

theorem joint_truth_collect_contains {C : Type k} {n : Nat} (observe : C → JointTruthTuple n)
    (rows : List C) (key : JointTruthTuple n) :
    (JointTruthRelation.collectBy observe rows).contains key =
      rows.any (fun c => decide (observe c = key)) := by
  simp [JointTruthRelation.collectBy,joint_truth_collect_from_contains,JointTruthRelation.contains]

theorem joint_truth_collect_witness {C : Type k} {n : Nat} (observe : C → JointTruthTuple n)
    (rows : List C) (key : JointTruthTuple n) :
    (JointTruthRelation.collectBy observe rows).contains key = true ↔
      ∃ c ∈ rows, observe c = key := by
  rw [joint_truth_collect_contains,List.any_eq_true]
  simp

/-- Test full co-occurring tuples. A predicate can treat unknown in an
explicit way; the trie does not supply unseen completions. -/
def JointTruthRelation.existsMatching : {n : Nat} → JointTruthRelation n →
    (JointTruthTuple n → Bool) → Bool
  | _, .empty, _ => false
  | _, .present, test => test .nil
  | _, .branch u f t, test =>
    u.existsMatching (fun rest => test (.cons none rest)) ||
    f.existsMatching (fun rest => test (.cons (some false) rest)) ||
    t.existsMatching (fun rest => test (.cons (some true) rest))

theorem joint_truth_exists_witness {n : Nat} (relation : JointTruthRelation n)
    (test : JointTruthTuple n → Bool) :
    relation.existsMatching test = true ↔
      ∃ key, relation.contains key = true ∧ test key = true := by
  induction relation with
  | empty => simp [JointTruthRelation.existsMatching,JointTruthRelation.contains]
  | present =>
    simp only [JointTruthRelation.existsMatching]
    constructor
    · intro h
      exact ⟨.nil,rfl,h⟩
    · rintro ⟨key,_,h⟩
      cases key
      exact h
  | branch u f t ihu ihf iht =>
    simp only [JointTruthRelation.existsMatching,Bool.or_eq_true,ihu,ihf,iht]
    constructor
    · rintro ((⟨row,mem,ok⟩ | ⟨row,mem,ok⟩) | ⟨row,mem,ok⟩)
      · exact ⟨.cons none row,mem,ok⟩
      · exact ⟨.cons (some false) row,mem,ok⟩
      · exact ⟨.cons (some true) row,mem,ok⟩
    · rintro ⟨key,mem,ok⟩
      cases key with
      | cons v rest =>
        rcases v with _ | b
        · exact Or.inl (Or.inl ⟨rest,mem,ok⟩)
        · cases b
          · exact Or.inl (Or.inr ⟨rest,mem,ok⟩)
          · exact Or.inr ⟨rest,mem,ok⟩

theorem joint_truth_exists_exact {C : Type k} {n : Nat}
    (observe : C → JointTruthTuple n) (rows : List C) (test : JointTruthTuple n → Bool) :
    (JointTruthRelation.collectBy observe rows).existsMatching test =
      rows.any (fun c => test (observe c)) := by
  apply Bool.eq_iff_iff.mpr
  rw [joint_truth_exists_witness,List.any_eq_true]
  constructor
  · rintro ⟨key,mem,ok⟩
    obtain ⟨c,mc,hc⟩ := (joint_truth_collect_witness observe rows key).mp mem
    exact ⟨c,mc,by simpa only [hc] using ok⟩
  · rintro ⟨c,mc,ok⟩
    exact ⟨observe c,(joint_truth_collect_witness observe rows _).mpr ⟨c,mc,rfl⟩,ok⟩

/-- Pair projection is computed from the actual full joint relation.
It is intentionally not an inverse: no combination is inferred from
two separate projections. Repeated indices are allowed. -/
def JointTruthRelation.projectPair {n : Nat} (relation : JointTruthRelation n)
    (i j : Fin n) : PairedTruthRelation :=
  let hasPair := fun x y => relation.existsMatching (fun row => row.get i == x && row.get j == y)
  let support := fun x => (⟨hasPair x none,hasPair x (some false),hasPair x (some true)⟩ :
    PartialTruthSupport)
  ⟨support none,support (some false),support (some true)⟩

private theorem joint_truth_project_pair_contains {n : Nat}
    (relation : JointTruthRelation n) (i j : Fin n) (x y : Option Bool) :
    (relation.projectPair i j).contains x y =
      relation.existsMatching (fun row => row.get i == x && row.get j == y) := by
  rcases x with _ | x
  all_goals rcases y with _ | y
  all_goals try cases x
  all_goals try cases y
  all_goals rfl

theorem joint_truth_project_pair_exact {C : Type k} {n : Nat}
    (observe : C → JointTruthTuple n) (rows : List C) (i j : Fin n) :
    (JointTruthRelation.collectBy observe rows).projectPair i j =
      PairedTruthRelation.collectBy (fun c => (observe c).get i)
        (fun c => (observe c).get j) rows := by
  apply paired_truth_relation_ext
  intro x y
  rw [joint_truth_project_pair_contains,joint_truth_exists_exact,paired_truth_collect_contains]

/-- A supplied aligned observation has one local context per formula
slot, with independently typed binding depth. No cross-slot context
or Cartesian combination is manufactured. -/
def evalJointContexts {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (depth : Fin n → Nat) (formulas : (i : Fin n) → Formula E V R F D (depth i))
    (rows : Option (List ((i : Fin n) → (Fin (depth i) → E) × KnowledgeState E V R F D))) :
    Option (JointTruthRelation n) :=
  rows.map (JointTruthRelation.collectBy (fun row => JointTruthTuple.ofFn n (fun i =>
    (formulas i).eval (row i).1 (row i).2.free (row i).2.domains (row i).2.model)))

theorem eval_joint_contexts_pair_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (depth : Fin n → Nat) (formulas : (i : Fin n) → Formula E V R F D (depth i))
    (rows : List ((i : Fin n) → (Fin (depth i) → E) × KnowledgeState E V R F D))
    (i j : Fin n) :
    (evalJointContexts depth formulas (some rows)).map (fun r => r.projectPair i j) =
      some (PairedTruthRelation.collectBy
        (fun row => (formulas i).eval (row i).1 (row i).2.free (row i).2.domains (row i).2.model)
        (fun row => (formulas j).eval (row j).1 (row j).2.free (row j).2.domains (row j).2.model) rows) := by
  simp only [evalJointContexts,Option.map_some,joint_truth_project_pair_exact,joint_truth_get_of_fn]

theorem eval_joint_contexts_contains {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (depth : Fin n → Nat) (formulas : (i : Fin n) → Formula E V R F D (depth i))
    (rows : List ((i : Fin n) → (Fin (depth i) → E) × KnowledgeState E V R F D))
    (key : JointTruthTuple n) :
    (evalJointContexts depth formulas (some rows)).map (fun r => r.contains key) =
      some (rows.any (fun row => decide (JointTruthTuple.ofFn n (fun i =>
        (formulas i).eval (row i).1 (row i).2.free (row i).2.domains (row i).2.model) = key))) := by
  simp [evalJointContexts,joint_truth_collect_contains]

private def values : List (Option Bool) := [none,some false,some true]
private def allTuples : (n : Nat) → List (JointTruthTuple n)
  | 0 => [.nil]
  | n+1 => values.flatMap fun v => (allTuples n).map (.cons v)

private def tuple3 (a b c : Option Bool) : JointTruthTuple 3 :=
  .cons a (.cons b (.cons c .nil))

-- Even/odd parity have exactly the same pair projections but disjoint
-- full Boolean triples. No unknown or independence assumption needed.
private def even : List (JointTruthTuple 3) :=
  [tuple3 (some false) (some false) (some false),
   tuple3 (some false) (some true) (some true),
   tuple3 (some true) (some false) (some true),
   tuple3 (some true) (some true) (some false)]
private def odd : List (JointTruthTuple 3) :=
  [tuple3 (some true) (some true) (some true),
   tuple3 (some true) (some false) (some false),
   tuple3 (some false) (some true) (some false),
   tuple3 (some false) (some false) (some true)]
private def evenRel := JointTruthRelation.collectBy id even
private def oddRel := JointTruthRelation.collectBy id odd
#guard (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
  decide (evenRel.projectPair i j = oddRel.projectPair i j)
#guard evenRel.contains (tuple3 (some false) (some false) (some false)) &&
  !(oddRel.contains (tuple3 (some false) (some false) (some false)))
#guard !(JointTruthRelation.empty : JointTruthRelation 0).contains .nil
#guard (JointTruthRelation.collectBy id ([.nil] : List (JointTruthTuple 0))).contains .nil

private def rowLists {n : Nat} (pool : List (JointTruthTuple n)) : Nat → List (List (JointTruthTuple n))
  | 0 => [[]]
  | k+1 => pool.flatMap fun v => (rowLists pool k).map (v::·)

private def check3 (rows : List (JointTruthTuple 3)) : Bool :=
  let rel := JointTruthRelation.collectBy id rows
  (allTuples 3).all (fun key => rel.contains key == rows.any (fun r => decide (r=key))) &&
  (List.finRange 3).all (fun i => (List.finRange 3).all (fun j =>
    decide (rel.projectPair i j =
      PairedTruthRelation.collectBy (fun r => r.get i) (fun r => r.get j) rows))) &&
  rel.existsMatching (fun r => r.get 0 == none && r.get 1 == some true && r.get 2 == some false) ==
    rows.any (fun r => r.get 0 == none && r.get 1 == some true && r.get 2 == some false)

#guard (List.range 3).all fun n => (rowLists (allTuples 3) n).all check3

private abbrev JState := KnowledgeState Bool Nat Nat Nat Nat
private def sampleDepth : Fin 3 → Nat := Fin.cases 1 (fun _ => 0)
private def sampleFormulas (i : Fin 3) : Formula Bool Nat Nat Nat Nat (sampleDepth i) :=
  Fin.cases (motive := fun i => Formula Bool Nat Nat Nat Nat (sampleDepth i))
    (.claim ⟨⟨⟨0,1⟩,[.variable (.inl ⟨0,by decide⟩)],7,rfl⟩,false⟩)
    (fun _ => .claim ⟨⟨⟨0,1⟩,[.entity true],7,rfl⟩,false⟩) i
private def sampleState (expected : Bool) (value : Option Bool) : JState :=
  ⟨fun _ => none,fun _ _ => none,fun a =>
    if a.scope == 7 && a.relation.key == 0 && a.arguments == [expected] then value else none⟩
private def sampleRow (a b c : Option Bool) (i : Fin 3) :
    (Fin (sampleDepth i) → Bool) × JState :=
  Fin.cases (motive := fun i => (Fin (sampleDepth i) → Bool) × JState)
    (fun _ => false,sampleState false a)
    (fun j => (fun k => Fin.elim0 k,sampleState true (if j.val == 0 then b else c))) i

#guard (evalJointContexts sampleDepth sampleFormulas
    (some [sampleRow (some true) none (some false),sampleRow (some false) (some true) none]))
  |>.any (fun rel => rel.contains (tuple3 (some true) none (some false)) &&
    rel.contains (tuple3 (some false) (some true) none) &&
    !(rel.contains (tuple3 (some true) (some true) none)))
#guard (evalJointContexts sampleDepth sampleFormulas none).isNone
#guard (evalJointContexts sampleDepth sampleFormulas (some [])).any
    (fun rel => !(rel.existsMatching (fun _ => true)))
#guard (evalJointContexts sampleDepth sampleFormulas (some [sampleRow none none none])).any
    (fun rel => rel.contains (tuple3 none none none))

/-- Wildcard means any recorded partial value, including unknown.
Exact none selects only a recorded unknown, never an omitted slot. -/
inductive JointTruthSelector where
  | any
  | exact (value : Option Bool)
  deriving DecidableEq, Repr

def JointTruthSelector.accepts : JointTruthSelector → Option Bool → Bool
  | .any, _ => true
  | .exact expected, value => expected == value

inductive JointTruthPattern : Nat → Type where
  | nil : JointTruthPattern 0
  | cons {n : Nat} (head : JointTruthSelector) (rest : JointTruthPattern n) :
      JointTruthPattern (n+1)
  deriving DecidableEq, Repr

def JointTruthPattern.matches : {n : Nat} → JointTruthPattern n → JointTruthTuple n → Bool
  | _, .nil, .nil => true
  | _, .cons selector rest, .cons value tail => selector.accepts value && rest.matches tail

/-- Prune every incompatible subtree before inspecting its descendants.
Wildcard explores only actually present branches. -/
def JointTruthRelation.existsPattern : {n : Nat} → JointTruthRelation n →
    JointTruthPattern n → Bool
  | _, .empty, _ => false
  | _, .present, .nil => true
  | _, .branch u f t, .cons selector rest =>
    match selector with
    | .any => u.existsPattern rest || f.existsPattern rest || t.existsPattern rest
    | .exact none => u.existsPattern rest
    | .exact (some false) => f.existsPattern rest
    | .exact (some true) => t.existsPattern rest

private theorem joint_truth_exists_false {n : Nat} (relation : JointTruthRelation n) :
    relation.existsMatching (fun _ => false) = false := by
  induction relation with
  | empty => rfl
  | present => rfl
  | branch u f t ihu ihf iht =>
    simp [JointTruthRelation.existsMatching,ihu,ihf,iht]

theorem joint_truth_pattern_exact {n : Nat} (relation : JointTruthRelation n)
    (pattern : JointTruthPattern n) :
    relation.existsPattern pattern = relation.existsMatching pattern.matches := by
  induction relation with
  | empty => rfl
  | present => cases pattern; rfl
  | branch u f t ihu ihf iht =>
    cases pattern with
    | cons selector rest =>
      cases selector with
      | any =>
        simp [JointTruthRelation.existsPattern,JointTruthRelation.existsMatching,
          JointTruthPattern.matches,JointTruthSelector.accepts,ihu,ihf,iht]
      | exact v =>
        rcases v with _ | b
        · simp [JointTruthRelation.existsPattern,JointTruthRelation.existsMatching,
            JointTruthPattern.matches,JointTruthSelector.accepts,ihu,joint_truth_exists_false]
        · cases b
          all_goals simp [JointTruthRelation.existsPattern,JointTruthRelation.existsMatching,
            JointTruthPattern.matches,JointTruthSelector.accepts,ihf,iht,joint_truth_exists_false]

theorem joint_truth_pattern_witness {n : Nat} (relation : JointTruthRelation n)
    (pattern : JointTruthPattern n) :
    relation.existsPattern pattern = true ↔
      ∃ row, relation.contains row = true ∧ pattern.matches row = true := by
  rw [joint_truth_pattern_exact,joint_truth_exists_witness]

theorem joint_truth_pattern_collect_exact {C : Type k} {n : Nat}
    (observe : C → JointTruthTuple n) (rows : List C) (pattern : JointTruthPattern n) :
    (JointTruthRelation.collectBy observe rows).existsPattern pattern =
      rows.any (fun c => pattern.matches (observe c)) := by
  rw [joint_truth_pattern_exact,joint_truth_exists_exact]

theorem eval_joint_contexts_pattern_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (depth : Fin n → Nat) (formulas : (i : Fin n) → Formula E V R F D (depth i))
    (rows : List ((i : Fin n) → (Fin (depth i) → E) × KnowledgeState E V R F D))
    (pattern : JointTruthPattern n) :
    (evalJointContexts depth formulas (some rows)).map (fun r => r.existsPattern pattern) =
      some (rows.any (fun row => pattern.matches (JointTruthTuple.ofFn n (fun i =>
        (formulas i).eval (row i).1 (row i).2.free (row i).2.domains (row i).2.model)))) := by
  simp only [evalJointContexts,Option.map_some,joint_truth_pattern_collect_exact]

private def selectors : List JointTruthSelector := [.any,.exact none,.exact (some false),.exact (some true)]
private def allPatterns : (n : Nat) → List (JointTruthPattern n)
  | 0 => [.nil]
  | n+1 => selectors.flatMap fun s => (allPatterns n).map (.cons s)
private def checkPatterns (rows : List (JointTruthTuple 3)) : Bool :=
  let relation := JointTruthRelation.collectBy id rows
  (allPatterns 3).all fun p => relation.existsPattern p == relation.existsMatching p.matches &&
    relation.existsPattern p == rows.any p.matches

#guard (List.range 3).all fun n => (rowLists (allTuples 3) n).all checkPatterns
#guard !(JointTruthRelation.empty : JointTruthRelation 0).existsPattern .nil
#guard JointTruthRelation.present.existsPattern .nil
#guard (JointTruthRelation.singleton (.cons (some true) .nil)).existsPattern (.cons .any .nil)
#guard !(JointTruthRelation.singleton (.cons (some true) .nil)).existsPattern (.cons (.exact none) .nil)
#guard (JointTruthRelation.singleton (.cons none .nil)).existsPattern (.cons (.exact none) .nil)
#guard !(JointTruthRelation.collectBy id
  [tuple3 (some true) (some false) none,tuple3 (some false) (some true) none]).existsPattern
    (.cons (.exact (some true)) (.cons (.exact (some true)) (.cons .any .nil)))
#guard (evalJointContexts sampleDepth sampleFormulas
    (some [sampleRow (some true) none (some false),sampleRow (some false) (some true) none]))
  |>.any (fun rel => rel.existsPattern (.cons .any (.cons (.exact none) (.cons .any .nil))) &&
    !(rel.existsPattern (.cons (.exact (some false)) (.cons (.exact none) (.cons .any .nil)))))

end Laiu.OriginQuantification.Dependent
