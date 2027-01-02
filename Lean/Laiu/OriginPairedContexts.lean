import Laiu.OriginKnowledgeJoin

/-! Explicitly aligned observations. Individual truth ranges do not
preserve which left result occurred alongside which right result.
This finite relation records all nine *observed partial* truth pairs,
not counts, hidden completions, causality or statistical independence.
The caller supplies the alignment (including each local binding). -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
universe u v w z d k

/-- All partial truth responses are possible row keys. -/
structure PartialTruthSupport where
  unknown : Bool
  knownFalse : Bool
  knownTrue : Bool
  deriving DecidableEq, Repr

def PartialTruthSupport.empty : PartialTruthSupport := ⟨false,false,false⟩

def PartialTruthSupport.contains (s : PartialTruthSupport) : Option Bool → Bool
  | none => s.unknown
  | some false => s.knownFalse
  | some true => s.knownTrue

def PartialTruthSupport.insert (s : PartialTruthSupport) : Option Bool → PartialTruthSupport
  | none => {s with unknown := true}
  | some false => {s with knownFalse := true}
  | some true => {s with knownTrue := true}

def PartialTruthSupport.union (a b : PartialTruthSupport) : PartialTruthSupport :=
  ⟨a.unknown || b.unknown,a.knownFalse || b.knownFalse,a.knownTrue || b.knownTrue⟩

private theorem support_insert (s : PartialTruthSupport) (value key : Option Bool) :
    (s.insert value).contains key = (s.contains key || value == key) := by
  rcases value with _ | v
  all_goals rcases key with _ | x
  all_goals try cases v
  all_goals try cases x
  all_goals simp [PartialTruthSupport.insert,PartialTruthSupport.contains]

private theorem support_union (a b : PartialTruthSupport) (key : Option Bool) :
    (a.union b).contains key = (a.contains key || b.contains key) := by
  rcases key with _ | b
  · rfl
  · cases b <;> rfl

/-- The first coordinate indexes the row. None is an actual unknown
response; a false bit means absence of that pair, not known false. -/
structure PairedTruthRelation where
  unknownLeft : PartialTruthSupport
  falseLeft : PartialTruthSupport
  trueLeft : PartialTruthSupport
  deriving DecidableEq, Repr

def PairedTruthRelation.empty : PairedTruthRelation :=
  ⟨.empty,.empty,.empty⟩

def PairedTruthRelation.contains (s : PairedTruthRelation) (left right : Option Bool) : Bool :=
  match left with
  | none => s.unknownLeft.contains right
  | some false => s.falseLeft.contains right
  | some true => s.trueLeft.contains right

def PairedTruthRelation.insert (s : PairedTruthRelation) (left right : Option Bool) :
    PairedTruthRelation :=
  match left with
  | none => {s with unknownLeft := s.unknownLeft.insert right}
  | some false => {s with falseLeft := s.falseLeft.insert right}
  | some true => {s with trueLeft := s.trueLeft.insert right}

def PairedTruthRelation.union (a b : PairedTruthRelation) : PairedTruthRelation :=
  ⟨a.unknownLeft.union b.unknownLeft,a.falseLeft.union b.falseLeft,a.trueLeft.union b.trueLeft⟩

theorem paired_truth_relation_ext (a b : PairedTruthRelation)
    (same : ∀ x y, a.contains x y = b.contains x y) : a = b := by
  rcases a with ⟨⟨au,af,aT⟩,⟨bu,bf,bt⟩,⟨cu,cf,ct⟩⟩
  rcases b with ⟨⟨du,df,dT⟩,⟨eu,ef,et⟩,⟨fu,ff,ft⟩⟩
  have h1 := same none none
  have h2 := same none (some false)
  have h3 := same none (some true)
  have h4 := same (some false) none
  have h5 := same (some false) (some false)
  have h6 := same (some false) (some true)
  have h7 := same (some true) none
  have h8 := same (some true) (some false)
  have h9 := same (some true) (some true)
  simp only [PairedTruthRelation.contains,PartialTruthSupport.contains] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst du df dT eu ef et fu ff ft
  rfl

theorem paired_truth_contains_union (a b : PairedTruthRelation) (x y : Option Bool) :
    (a.union b).contains x y = (a.contains x y || b.contains x y) := by
  rcases x with _ | x
  · exact support_union _ _ _
  · cases x <;> exact support_union _ _ _

theorem paired_truth_contains_insert (s : PairedTruthRelation) (a b x y : Option Bool) :
    (s.insert a b).contains x y = (s.contains x y || (a == x && b == y)) := by
  rcases a with _ | a
  all_goals rcases x with _ | x
  all_goals try cases a
  all_goals try cases x
  all_goals simp [PairedTruthRelation.insert,PairedTruthRelation.contains,support_insert]

private theorem paired_truth_empty_contains (x y : Option Bool) :
    PairedTruthRelation.empty.contains x y = false := by
  rcases x with _ | x
  all_goals rcases y with _ | y
  all_goals try cases x
  all_goals try cases y
  all_goals rfl

/-- Evaluate each aligned pair of responses exactly once and keep only
its support. Repeated occurrences do not add weight or votes. -/
def PairedTruthRelation.collectFrom {C : Type k} (left right : C → Option Bool)
    (prior : PairedTruthRelation) : List C → PairedTruthRelation
  | [] => prior
  | item::rest => collectFrom left right (prior.insert (left item) (right item)) rest

def PairedTruthRelation.collectBy {C : Type k} (left right : C → Option Bool)
    (items : List C) : PairedTruthRelation :=
  collectFrom left right .empty items

theorem paired_truth_collect_from_contains {C : Type k} (left right : C → Option Bool)
    (prior : PairedTruthRelation) (items : List C) (x y : Option Bool) :
    (PairedTruthRelation.collectFrom left right prior items).contains x y =
      (prior.contains x y || items.any (fun c => left c == x && right c == y)) := by
  induction items generalizing prior with
  | nil => simp [PairedTruthRelation.collectFrom]
  | cons c rest ih =>
    simp only [PairedTruthRelation.collectFrom,ih,paired_truth_contains_insert,List.any_cons,
      Bool.or_assoc]

theorem paired_truth_collect_contains {C : Type k} (left right : C → Option Bool)
    (items : List C) (x y : Option Bool) :
    (PairedTruthRelation.collectBy left right items).contains x y =
      items.any (fun c => left c == x && right c == y) := by
  simp [PairedTruthRelation.collectBy,paired_truth_collect_from_contains,paired_truth_empty_contains]

theorem paired_truth_collect_witness {C : Type k} (left right : C → Option Bool)
    (items : List C) (x y : Option Bool) :
    (PairedTruthRelation.collectBy left right items).contains x y = true ↔
      ∃ c ∈ items, left c = x ∧ right c = y := by
  rw [paired_truth_collect_contains,List.any_eq_true]
  simp [Bool.and_eq_true,beq_iff_eq]

theorem paired_truth_collect_append {C : Type k} (left right : C → Option Bool)
    (before after : List C) :
    PairedTruthRelation.collectBy left right (before ++ after) =
      (PairedTruthRelation.collectBy left right before).union
        (PairedTruthRelation.collectBy left right after) := by
  apply paired_truth_relation_ext
  intro x y
  simp [paired_truth_collect_contains,paired_truth_contains_union,List.any_append]

private def partialTruthValues : List (Option Bool) := [none,some false,some true]

private theorem partial_truth_values_complete (x : Option Bool) : x ∈ partialTruthValues := by
  rcases x with _ | x
  · simp [partialTruthValues]
  · cases x <;> simp [partialTruthValues]

/-- Does any supplied aligned pair satisfy a chosen test? The test
must explicitly decide its treatment of unknown responses. This is
not existential inference over unobserved completions. -/
def PairedTruthRelation.existsMatching (relation : PairedTruthRelation)
    (test : Option Bool → Option Bool → Bool) : Bool :=
  partialTruthValues.any fun x =>
    partialTruthValues.any fun y => relation.contains x y && test x y

theorem paired_truth_exists_exact {C : Type k} (left right : C → Option Bool)
    (items : List C) (test : Option Bool → Option Bool → Bool) :
    (PairedTruthRelation.collectBy left right items).existsMatching test =
      items.any (fun c => test (left c) (right c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [PairedTruthRelation.existsMatching,List.any_eq_true,Bool.and_eq_true,
    paired_truth_collect_witness]
  constructor
  · rintro ⟨x,_,y,_,⟨c,mem,hx,hy⟩,ht⟩
    exact ⟨c,mem,by simpa only [hx,hy] using ht⟩
  · rintro ⟨c,mem,ht⟩
    exact ⟨left c,partial_truth_values_complete _,right c,partial_truth_values_complete _,
      ⟨c,mem,rfl,rfl⟩,ht⟩

/-- Each paired context carries its own local binding and knowledge.
The formula depths may differ. No pair is manufactured by taking a
Cartesian product of the supplied list. Missing alignment, empty
alignment, and an observed unknown pair are distinct. -/
def Formula.evalPairedContexts {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat}
    (left : Formula E V R F D n) (right : Formula E V R F D m)
    (items : Option (List (((Fin n → E) × KnowledgeState E V R F D) ×
      ((Fin m → E) × KnowledgeState E V R F D)))) : Option PairedTruthRelation :=
  items.map (PairedTruthRelation.collectBy
    (fun c => left.eval c.1.1 c.1.2.free c.1.2.domains c.1.2.model)
    (fun c => right.eval c.2.1 c.2.2.free c.2.2.domains c.2.2.model))

theorem eval_paired_contexts_contains {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat}
    (left : Formula E V R F D n) (right : Formula E V R F D m)
    (items : List (((Fin n → E) × KnowledgeState E V R F D) ×
      ((Fin m → E) × KnowledgeState E V R F D))) (x y : Option Bool) :
    (left.evalPairedContexts right (some items)).map (fun r => r.contains x y) =
      some (items.any fun c => left.eval c.1.1 c.1.2.free c.1.2.domains c.1.2.model == x &&
        right.eval c.2.1 c.2.2.free c.2.2.domains c.2.2.model == y) := by
  simp [Formula.evalPairedContexts,paired_truth_collect_contains]

private def knownSame (a b : Option Bool) : Bool := a.isSome && a == b
private def knownDifferent (a b : Option Bool) : Bool := a.isSome && b.isSome && a != b
private def oneUnknown (a b : Option Bool) : Bool := a.isNone || b.isNone

private def pairs : List (Option Bool × Option Bool) :=
  partialTruthValues.flatMap fun x => partialTruthValues.map fun y => (x,y)

private def pairLists : Nat → List (List (Option Bool × Option Bool))
  | 0 => [[]]
  | n+1 => pairs.flatMap fun p => (pairLists n).map (p::·)

private def reference (values : List (Option Bool × Option Bool)) : PairedTruthRelation :=
  let row := fun x => (⟨values.contains (x,none),values.contains (x,some false),
    values.contains (x,some true)⟩ : PartialTruthSupport)
  ⟨row none,row (some false),row (some true)⟩

private def check (values : List (Option Bool × Option Bool)) : Bool :=
  let rel := PairedTruthRelation.collectBy Prod.fst Prod.snd values
  decide (rel = reference values) &&
  rel.existsMatching knownSame == values.any (fun p => knownSame p.1 p.2) &&
  rel.existsMatching knownDifferent == values.any (fun p => knownDifferent p.1 p.2) &&
  rel.existsMatching oneUnknown == values.any (fun p => oneUnknown p.1 p.2) &&
  pairs.all (fun p => rel.contains p.1 p.2 == values.contains p)

#guard (List.range 5).all fun n => (pairLists n).all check

-- Same left/right marginal values, opposite aligned relations.
private def diag := PairedTruthRelation.collectBy Prod.fst Prod.snd
  [(some false,some false),(some true,some true)]
private def anti := PairedTruthRelation.collectBy Prod.fst Prod.snd
  [(some false,some true),(some true,some false)]
#guard diag.existsMatching knownSame && !(diag.existsMatching knownDifferent)
#guard !(anti.existsMatching knownSame) && anti.existsMatching knownDifferent
#guard !(PairedTruthRelation.collectBy Prod.fst Prod.snd [(none,none)]).existsMatching knownSame
#guard (PairedTruthRelation.collectBy Prod.fst Prod.snd [(none,none)]).contains none none
#guard !(PairedTruthRelation.empty.contains none none)

private abbrev KState := KnowledgeState Bool Nat Nat Nat Nat
private def leftAtom : Formula Bool Nat Nat Nat Nat 1 :=
  .claim ⟨⟨⟨0,1⟩,[.variable (.inl 0)],7,rfl⟩,false⟩
private def rightAtom : Formula Bool Nat Nat Nat Nat 0 :=
  .claim ⟨⟨⟨0,1⟩,[.entity true],7,rfl⟩,false⟩
private def localState (expected : Bool) (value : Option Bool) : KState :=
  ⟨fun _ => none,fun _ _ => none,fun a =>
    if a.scope == 7 && a.relation.key == 0 && a.arguments == [expected] then value else none⟩
private def leftContext (bound : Bool) (value : Option Bool) : (Fin 1 → Bool) × KState :=
  (fun _ => bound,localState bound value)
private def rightContext (value : Option Bool) : (Fin 0 → Bool) × KState :=
  (fun i => Fin.elim0 i,localState true value)

#guard decide (leftAtom.evalPairedContexts rightAtom
  (some [(leftContext false (some false),rightContext (some true)),
    (leftContext true (some true),rightContext (some false))]) = some anti)
#guard decide (leftAtom.evalPairedContexts rightAtom none = none)
#guard decide (leftAtom.evalPairedContexts rightAtom (some []) = some .empty)
#guard (leftAtom.evalPairedContexts rightAtom (some [(leftContext false none,rightContext none)]))
  |>.any (fun rel => rel.contains none none)


/-! Composition through an *explicit intermediate identity*. A truth
response is not an identity: two distinct intermediates may have the
same known or unknown response. Left and right observations share a
caller-supplied identity space. All combinations within a matched
identity are admitted; this is existential relational composition,
not an inferred one-to-one pairing or evidence of causality. -/

structure IdentityTruthObservation (K : Type k) where
  identity : K
  value : Option Bool
  deriving DecidableEq, Repr

private abbrev IdentitySupportRows (K : Type k) := List (K × PartialTruthSupport)

private def identitySupport {K : Type k} [BEq K] (key : K) :
    IdentitySupportRows K → PartialTruthSupport
  | [] => .empty
  | (id,support)::rest => if id == key then support else identitySupport key rest

private def insertIdentitySupport {K : Type k} [BEq K] (key : K) (value : Option Bool) :
    IdentitySupportRows K → IdentitySupportRows K
  | [] => [(key,PartialTruthSupport.empty.insert value)]
  | (id,support)::rest =>
    if id == key then (id,support.insert value)::rest
    else (id,support)::insertIdentitySupport key value rest

private theorem empty_support_contains (value : Option Bool) :
    PartialTruthSupport.empty.contains value = false := by
  rcases value with _ | b
  · rfl
  · cases b <;> rfl

private theorem identity_support_insert_exact {K : Type k} [BEq K] [LawfulBEq K]
    (key query : K) (value x : Option Bool) (rows : IdentitySupportRows K) :
    (identitySupport query (insertIdentitySupport key value rows)).contains x =
      ((identitySupport query rows).contains x || (key == query && value == x)) := by
  induction rows with
  | nil =>
    by_cases h : key = query
    · simp [insertIdentitySupport,identitySupport,h,support_insert]
    · simp [insertIdentitySupport,identitySupport,h]
  | cons row rest ih =>
    rcases row with ⟨id,support⟩
    by_cases hk : id = key
    · subst id
      by_cases hq : key = query
      · simp [insertIdentitySupport,identitySupport,hq,support_insert]
      · simp [insertIdentitySupport,identitySupport,hq]
    · by_cases hq : id = query
      · subst query
        have hne : key ≠ id := Ne.symm hk
        simp [insertIdentitySupport,identitySupport,hk,hne]
      · simp [insertIdentitySupport,identitySupport,hk,hq,ih]

private def buildIdentitySupportFrom {K : Type k} [BEq K]
    (prior : IdentitySupportRows K) : List (IdentityTruthObservation K) → IdentitySupportRows K
  | [] => prior
  | row::rest => buildIdentitySupportFrom (insertIdentitySupport row.identity row.value prior) rest

private theorem build_identity_support_exact {K : Type k} [BEq K] [LawfulBEq K]
    (prior : IdentitySupportRows K) (rows : List (IdentityTruthObservation K))
    (key : K) (value : Option Bool) :
    (identitySupport key (buildIdentitySupportFrom prior rows)).contains value =
      ((identitySupport key prior).contains value ||
        rows.any (fun o => o.identity == key && o.value == value)) := by
  induction rows generalizing prior with
  | nil => simp [buildIdentitySupportFrom]
  | cons row rest ih =>
    simp only [buildIdentitySupportFrom,ih,identity_support_insert_exact,List.any_cons,Bool.or_assoc]

/-- Cached right observations, indexed by the exact source list. The
certificate constrains each key/value query, not source authenticity.
Distinct identities never share a support row. -/
structure PreparedIdentityTruthRight {K : Type k} [BEq K]
    (source : List (IdentityTruthObservation K)) where
  table : IdentitySupportRows K
  exactRead : ∀ key value, (identitySupport key table).contains value =
    source.any (fun o => o.identity == key && o.value == value)

def prepareIdentityTruthRight {K : Type k} [BEq K] [LawfulBEq K]
    (source : List (IdentityTruthObservation K)) : PreparedIdentityTruthRight source :=
  ⟨buildIdentitySupportFrom [] source,by
    intro key value
    simp [build_identity_support_exact,identitySupport,empty_support_contains]⟩

/-- Attach the right support for this identity to an observed left
value, without materializing the individual matching pairs. -/
private def addIdentitySupport (prior : PairedTruthRelation) (value : Option Bool)
    (support : PartialTruthSupport) : PairedTruthRelation :=
  match value with
  | none => {prior with unknownLeft := prior.unknownLeft.union support}
  | some false => {prior with falseLeft := prior.falseLeft.union support}
  | some true => {prior with trueLeft := prior.trueLeft.union support}

private theorem added_identity_support_contains (prior : PairedTruthRelation)
    (value x y : Option Bool) (support : PartialTruthSupport) :
    (addIdentitySupport prior value support).contains x y =
      (prior.contains x y || (value == x && support.contains y)) := by
  rcases value with _ | v
  all_goals rcases x with _ | x
  all_goals try cases v
  all_goals try cases x
  all_goals simp [addIdentitySupport,PairedTruthRelation.contains,support_union]

private def composeIdentityRowsFrom {K : Type k} [BEq K]
    (table : IdentitySupportRows K) (prior : PairedTruthRelation) :
    List (IdentityTruthObservation K) → PairedTruthRelation
  | [] => prior
  | row::rest => composeIdentityRowsFrom table
      (addIdentitySupport prior row.value (identitySupport row.identity table)) rest

private theorem compose_identity_rows_exact {K : Type k} [BEq K]
    (table : IdentitySupportRows K) (prior : PairedTruthRelation)
    (rows : List (IdentityTruthObservation K)) (x y : Option Bool) :
    (composeIdentityRowsFrom table prior rows).contains x y =
      (prior.contains x y || rows.any (fun row =>
        row.value == x && (identitySupport row.identity table).contains y)) := by
  induction rows generalizing prior with
  | nil => simp [composeIdentityRowsFrom]
  | cons row rest ih =>
    simp only [composeIdentityRowsFrom,ih,added_identity_support_contains,List.any_cons,Bool.or_assoc]

/-- Query the same certified right observations for a newly supplied
left relation. The right preparation is not repeated. The finite
support deliberately forgets multiplicity and order at the endpoint. -/
def composePreparedIdentityTruth {K : Type k} [BEq K]
    {right : List (IdentityTruthObservation K)}
    (prepared : PreparedIdentityTruthRight right) (left : List (IdentityTruthObservation K)) :
    PairedTruthRelation :=
  composeIdentityRowsFrom prepared.table .empty left

theorem compose_prepared_identity_truth_contains {K : Type k} [BEq K]
    {right : List (IdentityTruthObservation K)} (prepared : PreparedIdentityTruthRight right)
    (left : List (IdentityTruthObservation K)) (x y : Option Bool) :
    (composePreparedIdentityTruth prepared left).contains x y =
      left.any (fun a => a.value == x && right.any (fun b =>
        b.identity == a.identity && b.value == y)) := by
  simp [composePreparedIdentityTruth,compose_identity_rows_exact,paired_truth_empty_contains,
    prepared.exactRead]

/-- One-shot exact composition, with an explicit finite key table.
This is not a join on the previous nine-cell marginal summaries. -/
def composeIdentityTruth {K : Type k} [BEq K] [LawfulBEq K]
    (left right : List (IdentityTruthObservation K)) : PairedTruthRelation :=
  composePreparedIdentityTruth (prepareIdentityTruthRight right) left

theorem compose_identity_truth_contains {K : Type k} [BEq K] [LawfulBEq K]
    (left right : List (IdentityTruthObservation K)) (x y : Option Bool) :
    (composeIdentityTruth left right).contains x y =
      left.any (fun a => a.value == x && right.any (fun b =>
        b.identity == a.identity && b.value == y)) :=
  compose_prepared_identity_truth_contains _ _ _ _

theorem compose_identity_truth_witness {K : Type k} [BEq K] [LawfulBEq K]
    (left right : List (IdentityTruthObservation K)) (x y : Option Bool) :
    (composeIdentityTruth left right).contains x y = true ↔
      ∃ a ∈ left, ∃ b ∈ right, b.identity = a.identity ∧ a.value = x ∧ b.value = y := by
  rw [compose_identity_truth_contains,List.any_eq_true]
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true]
  constructor
  · rintro ⟨a,ma,ax,b,mb,key,byy⟩
    exact ⟨a,ma,b,mb,key,ax,byy⟩
  · rintro ⟨a,ma,b,mb,key,ax,byy⟩
    exact ⟨a,ma,ax,b,mb,key,byy⟩

/-- Independent direct reference: for each cell test whether a witness
exists in both supplied relations. No preparation or pair list needed. -/
def composeIdentityTruthReference {K : Type k} [BEq K]
    (left right : List (IdentityTruthObservation K)) : PairedTruthRelation :=
  let hasPair := fun x y => left.any (fun a => a.value == x && right.any (fun b =>
    b.identity == a.identity && b.value == y))
  let row := fun x => (⟨hasPair x none,hasPair x (some false),hasPair x (some true)⟩ :
    PartialTruthSupport)
  ⟨row none,row (some false),row (some true)⟩

private theorem compose_reference_contains {K : Type k} [BEq K]
    (left right : List (IdentityTruthObservation K)) (x y : Option Bool) :
    (composeIdentityTruthReference left right).contains x y =
      left.any (fun a => a.value == x && right.any (fun b =>
        b.identity == a.identity && b.value == y)) := by
  rcases x with _ | x
  all_goals rcases y with _ | y
  all_goals try cases x
  all_goals try cases y
  all_goals rfl

theorem compose_identity_truth_exact {K : Type k} [BEq K] [LawfulBEq K]
    (left right : List (IdentityTruthObservation K)) :
    composeIdentityTruth left right = composeIdentityTruthReference left right := by
  apply paired_truth_relation_ext
  intro x y
  rw [compose_identity_truth_contains,compose_reference_contains]

theorem compose_identity_truth_left_append {K : Type k} [BEq K] [LawfulBEq K]
    (before after right : List (IdentityTruthObservation K)) :
    composeIdentityTruth (before ++ after) right =
      (composeIdentityTruth before right).union (composeIdentityTruth after right) := by
  apply paired_truth_relation_ext
  intro x y
  simp [compose_identity_truth_contains,paired_truth_contains_union,List.any_append]

-- Independent materialized equijoin, then the original nine-cell
-- reference of the aligned *endpoint* pairs (not the keyed algorithm).
private def joinedPairs (left right : List (IdentityTruthObservation Nat)) :
    List (Option Bool × Option Bool) :=
  left.flatMap fun a => (right.filter (fun b => a.identity == b.identity)).map
    (fun b => (a.value,b.value))

private def observations : List (IdentityTruthObservation Nat) :=
  [0,1].flatMap fun key => partialTruthValues.map (fun v => ⟨key,v⟩)

private def observationLists : Nat → List (List (IdentityTruthObservation Nat))
  | 0 => [[]]
  | n+1 => observations.flatMap fun o => (observationLists n).map (o::·)

private def compositionCheck (left right : List (IdentityTruthObservation Nat)) : Bool :=
  let expected := reference (joinedPairs left right)
  let result := composeIdentityTruth left right
  decide (result = expected) &&
  decide (composeIdentityTruthReference left right = expected) &&
  decide (composePreparedIdentityTruth (prepareIdentityTruthRight right) left = expected) &&
  pairs.all (fun p => result.contains p.1 p.2 == (joinedPairs left right).contains p)

#guard (List.range 3).all fun n => (observationLists n).all fun left =>
  (List.range 4).all fun m => (observationLists m).all (compositionCheck left)

-- False join: the two intermediate identities differ, even if a
-- hypothetical intermediate answer would have been identical.
#guard decide (composeIdentityTruth ([⟨0,some true⟩] : List (IdentityTruthObservation Nat))
  [⟨1,some false⟩] = .empty)
#guard (composeIdentityTruth ([⟨0,some true⟩] : List (IdentityTruthObservation Nat))
  [⟨0,some false⟩]).contains (some true) (some false)
-- Duplicate identity, intentionally many-to-many; unknown remains an
-- observed endpoint response, not an absence or an inferred equality.
#guard decide (composeIdentityTruth ([⟨0,some true⟩,⟨0,none⟩] :
    List (IdentityTruthObservation Nat)) [⟨0,some false⟩,⟨0,none⟩,⟨1,some true⟩] =
  reference [(some true,some false),(some true,none),(none,some false),(none,none)])
#guard decide (composeIdentityTruth ([⟨0,some true⟩,⟨0,some true⟩] :
    List (IdentityTruthObservation Nat)) [⟨0,some false⟩] =
  reference [(some true,some false)])
#guard decide (composeIdentityTruth ([⟨0,none⟩] : List (IdentityTruthObservation Nat)) [] = .empty)
#guard decide (composeIdentityTruth ([] : List (IdentityTruthObservation Nat)) [⟨0,none⟩] = .empty)

end Laiu.OriginQuantification.Dependent
