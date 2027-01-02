import Laiu.OriginOuterContext

/-! Explicitly admitted temporal perspectives. A tree shares observed
prefixes without identifying separate branch contexts or guessing a
total order from a partial order. Every leaf supplies its own terminal
answer, and every tree represents at least one path. No inference about
unlisted histories or actual infinite time is intended. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (allTruth someTruth)
universe u v w z d

inductive TemporalPerspective (C : Type u) : Type u where
  | finish (terminal : Option Bool)
  | step (context : C) (rest : TemporalPerspective C)
  | choice (first second : TemporalPerspective C)

/-- Explicit reference enumeration. Repeated paths are preserved, and
different leaves may have different terminal answers. -/
def TemporalPerspective.paths {C : Type u} :
    TemporalPerspective C → List (List C × Option Bool)
  | .finish terminal => [([],terminal)]
  | .step context rest => rest.paths.map (fun p => (context::p.1,p.2))
  | .choice first second => first.paths ++ second.paths

theorem temporal_perspective_paths_nonempty {C : Type u} (tree : TemporalPerspective C) :
    tree.paths ≠ [] := by
  induction tree with
  | finish _ => simp [TemporalPerspective.paths]
  | step c rest ih => simpa [TemporalPerspective.paths] using ih
  | choice first second ih1 ih2 => simp [TemporalPerspective.paths,ih1]

/-- Min/max of *partial truth values* in the chain false < unknown < true,
not posterior probability, possible-world feasibility, or counts.
If both extremes are known and equal, all listed paths have that
known answer. Mixed false/true extremes do not reveal whether there
is also an unknown path. -/
structure TemporalTruthRange where
  allPaths : Option Bool
  somePath : Option Bool
  deriving DecidableEq, Repr

def TemporalTruthRange.single (value : Option Bool) : TemporalTruthRange := ⟨value,value⟩

def TemporalTruthRange.combine (a b : TemporalTruthRange) : TemporalTruthRange :=
  ⟨conjTruth a.allPaths b.allPaths,disjTruth a.somePath b.somePath⟩

def TemporalTruthRange.prepend (bounds : TemporalTruthRange)
    (left right : Option Bool) : TemporalTruthRange :=
  ⟨disjTruth right (conjTruth left bounds.allPaths),
    disjTruth right (conjTruth left bounds.somePath)⟩

def TemporalTruthRange.agreement (bounds : TemporalTruthRange) : Option Bool :=
  if bounds.allPaths == bounds.somePath then bounds.allPaths else none

private def rangeUnit : TemporalTruthRange := ⟨some true,some false⟩

private def rangeValues : List (Option Bool) → TemporalTruthRange
  | [] => rangeUnit
  | value::rest => (TemporalTruthRange.single value).combine (rangeValues rest)

private theorem range_combine_assoc (a b c : TemporalTruthRange) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  rcases a with ⟨al,au⟩
  rcases b with ⟨bl,bu⟩
  rcases c with ⟨cl,cu⟩
  simp only [TemporalTruthRange.combine]
  congr 1
  · rcases al with _ | al
    all_goals rcases bl with _ | bl
    all_goals rcases cl with _ | cl
    all_goals try cases al
    all_goals try cases bl
    all_goals try cases cl
    all_goals rfl
  · rcases au with _ | au
    all_goals rcases bu with _ | bu
    all_goals rcases cu with _ | cu
    all_goals try cases au
    all_goals try cases bu
    all_goals try cases cu
    all_goals rfl

private theorem range_unit_left (a : TemporalTruthRange) : rangeUnit.combine a = a := by
  rcases a with ⟨l,r⟩
  rcases l with _ | l
  all_goals rcases r with _ | r
  all_goals try cases l
  all_goals try cases r
  all_goals rfl

private theorem range_single_value (x : Option Bool) :
    rangeValues [x] = TemporalTruthRange.single x := by
  rcases x with _ | x <;> (try cases x) <;> rfl

private theorem range_values_append (a b : List (Option Bool)) :
    rangeValues (a ++ b) = (rangeValues a).combine (rangeValues b) := by
  induction a with
  | nil => exact (range_unit_left _).symm
  | cons x rest ih =>
    simp only [List.cons_append,rangeValues,ih,range_combine_assoc]

private theorem perspective_all_cons (v : Option Bool) (rest : List (Option Bool)) :
    allTruth (v::rest) = conjTruth v (allTruth rest) := by
  rcases v with _ | v
  · by_cases h : some false ∈ rest <;>
      by_cases u : none ∈ rest <;> simp [allTruth,conjTruth,h,u]
  · cases v <;> by_cases h : some false ∈ rest <;>
      by_cases u : none ∈ rest <;> simp [allTruth,conjTruth,h,u]

private theorem perspective_some_cons (v : Option Bool) (rest : List (Option Bool)) :
    someTruth (v::rest) = disjTruth v (someTruth rest) := by
  rcases v with _ | v
  · by_cases h : some true ∈ rest <;>
      by_cases u : none ∈ rest <;> simp [someTruth,disjTruth,h,u]
  · cases v <;> by_cases h : some true ∈ rest <;>
      by_cases u : none ∈ rest <;> simp [someTruth,disjTruth,h,u]

private theorem range_values_quantifiers (values : List (Option Bool)) :
    rangeValues values = ⟨allTruth values,someTruth values⟩ := by
  induction values with
  | nil => rfl
  | cons v rest ih =>
    simp [rangeValues,ih,perspective_all_cons,perspective_some_cons,
      TemporalTruthRange.single,TemporalTruthRange.combine]

private theorem range_prepend_conj (left right a b : Option Bool) :
    disjTruth right (conjTruth left (conjTruth a b)) =
      conjTruth (disjTruth right (conjTruth left a)) (disjTruth right (conjTruth left b)) := by
  rcases left with _ | l
  all_goals rcases right with _ | r
  all_goals rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals try cases l
  all_goals try cases r
  all_goals try cases a
  all_goals try cases b
  all_goals rfl

private theorem range_prepend_disj (left right a b : Option Bool) :
    disjTruth right (conjTruth left (disjTruth a b)) =
      disjTruth (disjTruth right (conjTruth left a)) (disjTruth right (conjTruth left b)) := by
  rcases left with _ | l
  all_goals rcases right with _ | r
  all_goals rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals try cases l
  all_goals try cases r
  all_goals try cases a
  all_goals try cases b
  all_goals rfl

theorem temporal_range_prepend_combine (a b : TemporalTruthRange) (left right : Option Bool) :
    (a.combine b).prepend left right =
      (a.prepend left right).combine (b.prepend left right) := by
  cases a; cases b
  simp only [TemporalTruthRange.prepend,TemporalTruthRange.combine]
  congr 1
  · exact range_prepend_conj _ _ _ _
  · exact range_prepend_disj _ _ _ _

private theorem range_values_prepend (values : List (Option Bool))
    (nonempty : values ≠ []) (left right : Option Bool) :
    rangeValues (values.map fun x => disjTruth right (conjTruth left x)) =
      (rangeValues values).prepend left right := by
  induction values with
  | nil => exact False.elim (nonempty rfl)
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons,List.map_nil,range_single_value]
      rfl
    | cons y ys =>
      have h := ih (by simp)
      rw [List.map_cons]
      change (TemporalTruthRange.single (disjTruth right (conjTruth left x))).combine
          (rangeValues ((y::ys).map fun x => disjTruth right (conjTruth left x))) =
        ((TemporalTruthRange.single x).combine (rangeValues (y::ys))).prepend left right
      rw [h,temporal_range_prepend_combine]
      rfl

private theorem range_prepend_true (a : TemporalTruthRange) (left : Option Bool) :
    a.prepend left (some true) = TemporalTruthRange.single (some true) := by
  rcases a with ⟨al,au⟩
  rcases left with _ | l
  all_goals rcases al with _ | al
  all_goals rcases au with _ | au
  all_goals try cases l
  all_goals try cases al
  all_goals try cases au
  all_goals rfl

private theorem range_prepend_false (a : TemporalTruthRange) (right : Option Bool) :
    a.prepend (some false) right = TemporalTruthRange.single right := by
  rcases a with ⟨al,au⟩
  rcases right with _ | r
  all_goals rcases al with _ | al
  all_goals rcases au with _ | au
  all_goals try cases r
  all_goals try cases al
  all_goals try cases au
  all_goals rfl

private theorem range_extremes_absorb (a : TemporalTruthRange) :
    (⟨some false,some true⟩ : TemporalTruthRange).combine a = ⟨some false,some true⟩ := by
  rcases a with ⟨al,au⟩
  rcases al with _ | al
  all_goals rcases au with _ | au
  all_goals try cases al
  all_goals try cases au
  all_goals rfl

/-- Evaluate admitted paths without flattening their shared prefixes.
Each visited step evaluates the two predicates at its own context.
Known local true/failed-left makes descendants irrelevant to the bounds;
extreme false/true from the first branch makes a second branch irrelevant.
No claim of an optimal tree or of other admissible paths. -/
def TemporalPerspective.evalRange {C : Type u}
    (left right : C → Option Bool) : TemporalPerspective C → TemporalTruthRange
  | .finish terminal => TemporalTruthRange.single terminal
  | .step context rest =>
    let r := right context
    if r == some true then TemporalTruthRange.single (some true) else
      let l := left context
      if l == some false then TemporalTruthRange.single r
      else (rest.evalRange left right).prepend l r
  | .choice first second =>
    let a := first.evalRange left right
    if a.allPaths == some false && a.somePath == some true then a
    else a.combine (second.evalRange left right)

def TemporalPerspective.pathAnswers {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) : List (Option Bool) :=
  tree.paths.map fun p =>
    orderedUntilBoundaryReference p.2 (p.1.map fun c => (left c,right c))

def TemporalPerspective.evalRangeReference {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) : TemporalTruthRange :=
  rangeValues (tree.pathAnswers left right)

private theorem perspective_answers_step {C : Type u} (left right : C → Option Bool)
    (context : C) (rest : TemporalPerspective C) :
    (TemporalPerspective.step context rest).pathAnswers left right =
      (rest.pathAnswers left right).map
        (fun answer => disjTruth (right context) (conjTruth (left context) answer)) := by
  simp [TemporalPerspective.pathAnswers,TemporalPerspective.paths,List.map_map,
    Function.comp_def,orderedUntilBoundaryReference]

theorem temporal_perspective_range_exact {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) :
    tree.evalRange left right = tree.evalRangeReference left right := by
  induction tree with
  | finish terminal =>
    simp [TemporalPerspective.evalRange,TemporalPerspective.evalRangeReference,
      TemporalPerspective.pathAnswers,TemporalPerspective.paths,orderedUntilBoundaryReference,
      range_single_value]
  | step context rest ih =>
    have nonempty : rest.pathAnswers left right ≠ [] := by
      simpa [TemporalPerspective.pathAnswers] using temporal_perspective_paths_nonempty rest
    simp only [TemporalPerspective.evalRange,TemporalPerspective.evalRangeReference,
      perspective_answers_step,range_values_prepend _ nonempty]
    by_cases hr : right context = some true
    · simp [hr,range_prepend_true]
    · simp only [beq_iff_eq,hr,ite_false]
      by_cases hl : left context = some false
      · simp [hl,range_prepend_false]
      · simp [hl,ih,TemporalPerspective.evalRangeReference]
  | choice first second ih1 ih2 =>
    simp only [TemporalPerspective.evalRange,TemporalPerspective.evalRangeReference,
      TemporalPerspective.pathAnswers,TemporalPerspective.paths,List.map_append,range_values_append]
    change (if (first.evalRange left right).allPaths == some false &&
        (first.evalRange left right).somePath == some true
      then first.evalRange left right else (first.evalRange left right).combine
        (second.evalRange left right)) =
      (first.evalRangeReference left right).combine (second.evalRangeReference left right)
    rw [← ih1,← ih2]
    generalize first.evalRange left right = a
    generalize second.evalRange left right = b
    rcases a with ⟨al,au⟩
    simp only
    by_cases hl : al = some false
    · subst al
      by_cases hu : au = some true
      · subst au
        simp [range_extremes_absorb]
      · simp [hu]
    · simp [hl]

/-- Both components are exact existing quantifiers over the *listed*
path answers. They are not a claim about a hidden joint world. -/
theorem temporal_perspective_range_quantifiers {C : Type u} (left right : C → Option Bool)
    (tree : TemporalPerspective C) :
    tree.evalRange left right =
      ⟨allTruth (tree.pathAnswers left right),someTruth (tree.pathAnswers left right)⟩ := by
  rw [temporal_perspective_range_exact,TemporalPerspective.evalRangeReference,
    range_values_quantifiers]

theorem temporal_perspective_some_true_iff {C : Type u} (left right : C → Option Bool)
    (tree : TemporalPerspective C) :
    (tree.evalRange left right).somePath = some true ↔ some true ∈ tree.pathAnswers left right := by
  rw [temporal_perspective_range_quantifiers]
  exact OriginQuantification.some_true_iff _

theorem temporal_perspective_all_false_iff {C : Type u} (left right : C → Option Bool)
    (tree : TemporalPerspective C) :
    (tree.evalRange left right).allPaths = some false ↔ some false ∈ tree.pathAnswers left right := by
  rw [temporal_perspective_range_quantifiers]
  exact OriginQuantification.all_false_iff _

private theorem perspective_all_true_iff (values : List (Option Bool)) :
    allTruth values = some true ↔ ∀ v ∈ values, v = some true := by
  constructor
  · intro h v hv
    rcases v with _ | v
    · by_cases hf : some false ∈ values <;> simp [allTruth,hf,hv] at h
    · cases v
      · simp [allTruth,hv] at h
      · rfl
  · intro h
    have hf : some false ∉ values := by
      intro hm; have bad := h _ hm; contradiction
    have hu : none ∉ values := by
      intro hm; have bad := h _ hm; contradiction
    simp [allTruth,hf,hu]

private theorem perspective_some_false_iff (values : List (Option Bool)) :
    someTruth values = some false ↔ ∀ v ∈ values, v = some false := by
  constructor
  · intro h v hv
    rcases v with _ | v
    · by_cases ht : some true ∈ values <;> simp [someTruth,ht,hv] at h
    · cases v
      · rfl
      · simp [someTruth,hv] at h
  · intro h
    have ht : some true ∉ values := by
      intro hm; have bad := h _ hm; contradiction
    have hu : none ∉ values := by
      intro hm; have bad := h _ hm; contradiction
    simp [someTruth,ht,hu]

theorem temporal_perspective_known_agreement_iff {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) (value : Bool) :
    (tree.evalRange left right).agreement = some value ↔
      ∀ v ∈ tree.pathAnswers left right, v = some value := by
  rw [temporal_perspective_range_quantifiers]
  generalize he : tree.pathAnswers left right = answers
  have ne : answers ≠ [] := by
    rw [← he]
    simpa [TemporalPerspective.pathAnswers] using temporal_perspective_paths_nonempty tree
  constructor
  · intro h
    simp only [TemporalTruthRange.agreement,beq_iff_eq] at h
    split at h
    · rename_i same
      cases value
      · exact (perspective_some_false_iff answers).mp (same.symm.trans h)
      · exact (perspective_all_true_iff answers).mp h
    · contradiction
  · intro all
    have existsValue : some value ∈ answers := by
      cases answers with
      | nil => exact False.elim (ne rfl)
      | cons x rest =>
        have hx := all x (by simp)
        simp [← hx]
    cases value
    · have lo := (OriginQuantification.all_false_iff answers).mpr existsValue
      have hi := (perspective_some_false_iff answers).mpr all
      simp [TemporalTruthRange.agreement,lo,hi]
    · have lo := (perspective_all_true_iff answers).mpr all
      have hi := (OriginQuantification.some_true_iff answers).mpr existsValue
      simp [TemporalTruthRange.agreement,lo,hi]

/-- No perspective family supplied is different from one known empty
path with a supplied terminal answer. The formula adapter keeps each
path's local binding and knowledge state. -/
def Formula.evalTemporalPerspectives {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (tree : Option (TemporalPerspective ((Fin n → E) × KnowledgeState E V R F D))) :
    Option TemporalTruthRange :=
  tree.map (TemporalPerspective.evalRange
    (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
    (fun c => right.eval c.1 c.2.free c.2.domains c.2.model))

theorem eval_temporal_perspectives_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (tree : TemporalPerspective ((Fin n → E) × KnowledgeState E V R F D)) :
    left.evalTemporalPerspectives right (some tree) = some
      (tree.evalRangeReference
        (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
        (fun c => right.eval c.1 c.2.free c.2.domains c.2.model)) :=
  congrArg some (temporal_perspective_range_exact _ _ _)

theorem eval_temporal_perspectives_missing {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n) (terminal : Option Bool) :
    left.evalTemporalPerspectives right none = none ∧
      left.evalTemporalPerspectives right (some (.finish terminal)) =
        some (TemporalTruthRange.single terminal) := ⟨rfl,rfl⟩

private abbrev TP := Option Bool × Option Bool
private def tv : List (Option Bool) := [none,some false,some true]
private def tpairs : List TP := tv.flatMap fun l => tv.map fun r => (l,r)

private def perspectiveTrees : Nat → List (TemporalPerspective TP)
  | 0 => tv.map TemporalPerspective.finish
  | n+1 =>
    let small := perspectiveTrees n
    tv.map TemporalPerspective.finish ++
    tpairs.flatMap (fun p => small.map (TemporalPerspective.step p)) ++
    small.flatMap (fun a => small.map (TemporalPerspective.choice a))

-- Independent indexed witness oracle per enumerated path, with terminal
-- as its extra candidate. The existing all/some quantifiers aggregate
-- those answers; no use of the new evaluator or range reference.
private def perspectiveIndexed (p : List TP × Option Bool) : Option Bool :=
  someTruth (((List.range p.1.length).map fun i =>
    conjTruth (allTruth ((p.1.take i).map Prod.fst)) ((p.1[i]?.map Prod.snd).getD none)) ++
      [conjTruth (allTruth (p.1.map Prod.fst)) p.2])

private def perspectiveCheck (tree : TemporalPerspective TP) : Bool :=
  let answers := tree.paths.map perspectiveIndexed
  let expected : TemporalTruthRange := ⟨allTruth answers,someTruth answers⟩
  decide (tree.evalRange Prod.fst Prod.snd = expected) &&
  decide (tree.evalRangeReference Prod.fst Prod.snd = expected) &&
  tree.pathAnswers Prod.fst Prod.snd == answers

#guard (List.range 3).all fun n => (perspectiveTrees n).all perspectiveCheck

-- Same observed step, different admitted terminal perspectives.
#guard decide ((TemporalPerspective.step (some true,some false)
    (.choice (.finish (some false)) (.finish (some true)))).evalRange Prod.fst Prod.snd =
      ⟨some false,some true⟩)
-- Unknown is not witness existence or consensus. Both extremes may be
-- known while an extra unknown path changes neither.
#guard decide (((TemporalPerspective.choice (.finish (some false)) (.finish (some true))) :
    TemporalPerspective TP).evalRange Prod.fst Prod.snd = ⟨some false,some true⟩)
#guard decide (((TemporalPerspective.choice (.finish (some false))
    (.choice (.finish none) (.finish (some true)))) :
    TemporalPerspective TP).evalRange Prod.fst Prod.snd = ⟨some false,some true⟩)
#guard decide ((TemporalPerspective.step (some false,none)
    (.choice (.finish (some true)) (.finish (some false)))).evalRange Prod.fst Prod.snd = ⟨none,none⟩)
#guard decide ((TemporalPerspective.step (none,some true)
    (.choice (.finish (some true)) (.finish (some false)))).evalRange Prod.fst Prod.snd =
      ⟨some true,some true⟩)

private abbrev PF := Formula Bool Nat Nat Nat Nat 1
private abbrev PC := (Fin 1 → Bool) × KnowledgeState Bool Nat Nat Nat Nat
private def patom (key : Nat) : PF :=
  .claim ⟨⟨⟨key,1⟩,[.variable (.inl 0)],7,rfl⟩,false⟩
private def pcontext (value : Bool) (l r : Option Bool) : PC :=
  (fun _ => value,⟨fun _ => none,fun _ _ => none,fun atom =>
    if atom.scope == 7 && atom.arguments == [value] then
      if atom.relation.key == 0 then l else if atom.relation.key == 1 then r else none
    else none⟩)

#guard decide ((patom 0).evalTemporalPerspectives (patom 1)
  (some (.step (pcontext false (some true) (some false))
    (.choice (.step (pcontext true none (some true)) (.finish none))
      (.step (pcontext true (some false) (some false)) (.finish (some true)))))) =
        some ⟨some false,some true⟩)
#guard decide ((patom 0).evalTemporalPerspectives (patom 1) none = none)
#guard decide ((patom 0).evalTemporalPerspectives (patom 1) (some (.finish none)) =
  some ⟨none,none⟩)


/-! Forward accumulation across shared observed steps. The semantic
accumulator is the same ordered summary (P,W) as in single horizons.
It is copied at branches; no old context is reinterpreted. A long
linear prefix need not leave one pending return frame per context.
Branch recursion is still present. -/

/-- Some result (including some none) precisely when applying this
summary to either Boolean terminal gives the same answer. -/
def OrderedUntilSummary.settledBoundary (prior : OrderedUntilSummary) :
    Option (Option Bool) :=
  if prior.witnessTruth == some true || prior.prefixTruth == some false ||
      (prior.prefixTruth.isNone && prior.witnessTruth.isNone)
    then some prior.witnessTruth else none

theorem ordered_until_settled_boundary_exact (prior : OrderedUntilSummary) :
    prior.settledBoundary.isSome =
      (prior.atBoundary (some true) == prior.atBoundary (some false)) := by
  rcases prior with ⟨p,w⟩
  rcases p with _ | p
  all_goals rcases w with _ | w
  all_goals try cases p
  all_goals try cases w
  all_goals rfl

theorem ordered_until_settled_boundary_sound (prior : OrderedUntilSummary)
    (value boundary : Option Bool) (settled : prior.settledBoundary = some value) :
    prior.atBoundary boundary = value := by
  rcases prior with ⟨p,w⟩
  rcases p with _ | p
  all_goals rcases w with _ | w
  all_goals rcases boundary with _ | b
  all_goals try cases p
  all_goals try cases w
  all_goals try cases b
  all_goals simp [OrderedUntilSummary.settledBoundary,OrderedUntilSummary.atBoundary,
    disjTruth,conjTruth] at settled ⊢
  all_goals exact settled

def TemporalTruthRange.afterSummary (bounds : TemporalTruthRange)
    (prior : OrderedUntilSummary) : TemporalTruthRange :=
  bounds.prepend prior.prefixTruth prior.witnessTruth

private theorem range_after_summary_settled (a : TemporalTruthRange)
    (prior : OrderedUntilSummary) (value : Option Bool)
    (settled : prior.settledBoundary = some value) :
    a.afterSummary prior = TemporalTruthRange.single value := by
  cases a
  change ⟨prior.atBoundary _,prior.atBoundary _⟩ = TemporalTruthRange.single value
  rw [ordered_until_settled_boundary_sound prior value _ settled,
    ordered_until_settled_boundary_sound prior value _ settled]
  rfl

private theorem range_after_summary_append (a : TemporalTruthRange)
    (prior : OrderedUntilSummary) (left right : Option Bool) :
    (a.prepend left right).afterSummary prior =
      a.afterSummary (prior.append ⟨left,right⟩) := by
  cases a with
  | mk lo hi =>
    change (⟨prior.atBoundary ((⟨left,right⟩ : OrderedUntilSummary).atBoundary lo),
        prior.atBoundary ((⟨left,right⟩ : OrderedUntilSummary).atBoundary hi)⟩ : TemporalTruthRange) =
      ⟨(prior.append ⟨left,right⟩).atBoundary lo,(prior.append ⟨left,right⟩).atBoundary hi⟩
    rw [ordered_until_summary_boundary_append,ordered_until_summary_boundary_append]

private theorem perspective_step_full {C : Type u} (left right : C → Option Bool)
    (context : C) (rest : TemporalPerspective C) :
    (TemporalPerspective.step context rest).evalRange left right =
      (rest.evalRange left right).prepend (left context) (right context) := by
  by_cases hr : right context = some true
  · simp [TemporalPerspective.evalRange,hr,range_prepend_true]
  · by_cases hl : left context = some false
    · simp [TemporalPerspective.evalRange,hr,hl,range_prepend_false]
    · simp [TemporalPerspective.evalRange,hr,hl]

private theorem perspective_choice_full {C : Type u} (left right : C → Option Bool)
    (first second : TemporalPerspective C) :
    (TemporalPerspective.choice first second).evalRange left right =
      (first.evalRange left right).combine (second.evalRange left right) := by
  simp only [TemporalPerspective.evalRange]
  generalize first.evalRange left right = a
  generalize second.evalRange left right = b
  rcases a with ⟨al,au⟩
  simp only
  by_cases hl : al = some false
  · subst al
    by_cases hu : au = some true
    · subst au
      simp [range_extremes_absorb]
    · simp [hu]
  · simp [hl]

/-- At each step carry the actual prior summary, rather than computing a
suffix range and then unwinding the whole linear prefix. At each choice
the same accumulator is supplied to both admitted branches. Extrema in
the first processed branch can still skip the second. A settled unknown
is a valid early result, not a missing value. -/
def TemporalPerspective.evalRangeForwardFrom {C : Type u}
    (prior : OrderedUntilSummary) (left right : C → Option Bool) :
    TemporalPerspective C → TemporalTruthRange
  | .finish terminal => TemporalTruthRange.single (prior.atBoundary terminal)
  | .step context rest =>
    match prior.settledBoundary with
    | some value => TemporalTruthRange.single value
    | none =>
      let found := prior.atBoundary (right context)
      if found == some true then TemporalTruthRange.single (some true)
      else evalRangeForwardFrom
        ⟨conjTruth prior.prefixTruth (left context),found⟩ left right rest
  | .choice first second =>
    match prior.settledBoundary with
    | some value => TemporalTruthRange.single value
    | none =>
      let a := evalRangeForwardFrom prior left right first
      if a.allPaths == some false && a.somePath == some true then a
      else a.combine (evalRangeForwardFrom prior left right second)

theorem temporal_perspective_forward_from_exact {C : Type u}
    (prior : OrderedUntilSummary) (left right : C → Option Bool) (tree : TemporalPerspective C) :
    tree.evalRangeForwardFrom prior left right =
      (tree.evalRange left right).afterSummary prior := by
  induction tree generalizing prior with
  | finish terminal => rfl
  | step context rest ih =>
    rw [perspective_step_full]
    cases h : prior.settledBoundary with
    | some value =>
      simp only [TemporalPerspective.evalRangeForwardFrom,h]
      exact (range_after_summary_settled _ prior value h).symm
    | none =>
      simp only [TemporalPerspective.evalRangeForwardFrom,h]
      rw [range_after_summary_append]
      by_cases found : prior.atBoundary (right context) = some true
      · simp only [beq_iff_eq,found,ite_true]
        have w : (prior.append ⟨left context,right context⟩).witnessTruth = some true := found
        simp [TemporalTruthRange.afterSummary,w,range_prepend_true]
      · simp only [beq_iff_eq,found,ite_false,ih]
        rfl
  | choice first second ih1 ih2 =>
    rw [perspective_choice_full]
    cases h : prior.settledBoundary with
    | some value =>
      simp only [TemporalPerspective.evalRangeForwardFrom,h]
      exact (range_after_summary_settled _ prior value h).symm
    | none =>
      simp only [TemporalPerspective.evalRangeForwardFrom,h,ih1,ih2,
        TemporalTruthRange.afterSummary,temporal_range_prepend_combine]
      generalize (first.evalRange left right).prepend prior.prefixTruth prior.witnessTruth = a
      generalize (second.evalRange left right).prepend prior.prefixTruth prior.witnessTruth = b
      rcases a with ⟨al,au⟩
      simp only
      by_cases hl : al = some false
      · subst al
        by_cases hu : au = some true
        · subst au
          simp [range_extremes_absorb]
        · simp [hu]
      · simp [hl]

/-- Explicit forward alternative; it does not replace the original
structural API. Deep choice recursion remains a separate concern. -/
def TemporalPerspective.evalRangeForward {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) : TemporalTruthRange :=
  tree.evalRangeForwardFrom OrderedUntilSummary.empty left right

theorem temporal_perspective_forward_exact {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) :
    tree.evalRangeForward left right = tree.evalRange left right := by
  rw [TemporalPerspective.evalRangeForward,temporal_perspective_forward_from_exact]
  generalize tree.evalRange left right = bounds
  rcases bounds with ⟨lo,hi⟩
  rcases lo with _ | lo
  all_goals rcases hi with _ | hi
  all_goals try cases lo
  all_goals try cases hi
  all_goals rfl

theorem temporal_perspective_forward_quantifiers {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) :
    tree.evalRangeForward left right =
      ⟨allTruth (tree.pathAnswers left right),someTruth (tree.pathAnswers left right)⟩ := by
  rw [temporal_perspective_forward_exact,temporal_perspective_range_quantifiers]

def Formula.evalTemporalPerspectivesForward {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (tree : Option (TemporalPerspective ((Fin n → E) × KnowledgeState E V R F D))) :
    Option TemporalTruthRange :=
  tree.map (TemporalPerspective.evalRangeForward
    (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
    (fun c => right.eval c.1 c.2.free c.2.domains c.2.model))

theorem eval_temporal_perspectives_forward_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (tree : Option (TemporalPerspective ((Fin n → E) × KnowledgeState E V R F D))) :
    left.evalTemporalPerspectivesForward right tree =
      left.evalTemporalPerspectives right tree := by
  cases tree with
  | none => rfl
  | some snapshots => exact congrArg some (temporal_perspective_forward_exact _ _ _)

-- Independent oracle: each earlier summary transforms each explicit
-- indexed path answer individually, not only its two aggregate extrema.
private def forwardCheck (tree : TemporalPerspective TP) : Bool :=
  let answers := tree.paths.map perspectiveIndexed
  decide (tree.evalRangeForward Prod.fst Prod.snd = ⟨allTruth answers,someTruth answers⟩) &&
  tpairs.all (fun (p,w) =>
    let prior : OrderedUntilSummary := ⟨p,w⟩
    let transformed := answers.map fun v => disjTruth w (conjTruth p v)
    decide (tree.evalRangeForwardFrom prior Prod.fst Prod.snd =
      ⟨allTruth transformed,someTruth transformed⟩))

#guard (List.range 3).all fun n => (perspectiveTrees n).all forwardCheck
#guard tpairs.all (fun (p,w) =>
  let prior : OrderedUntilSummary := ⟨p,w⟩
  prior.settledBoundary.isSome ==
    (tv.all fun b => prior.atBoundary b == prior.atBoundary (some false)))

-- Earlier unknown left plus later nonfalse witness: all future choices
-- yield unknown, so a settled unknown can skip the remaining tree.
#guard (⟨none,none⟩ : OrderedUntilSummary).settledBoundary == some none
#guard (⟨none,some false⟩ : OrderedUntilSummary).settledBoundary == none
#guard decide ((TemporalPerspective.step (none,some false)
    (.step (some true,none)
      (.choice (.finish (some true)) (.finish (some false))))).evalRangeForward Prod.fst Prod.snd =
        ⟨none,none⟩)
#guard decide ((TemporalPerspective.step (none,some false)
    (.choice (.finish (some true)) (.finish (some false)))).evalRangeForward Prod.fst Prod.snd =
      ⟨some false,none⟩)
#guard decide ((patom 0).evalTemporalPerspectivesForward (patom 1)
  (some (.step (pcontext false (some true) (some false))
    (.choice (.step (pcontext true none (some true)) (.finish none))
      (.step (pcontext true (some false) (some false)) (.finish (some true)))))) =
        some ⟨some false,some true⟩)
#guard decide ((patom 0).evalTemporalPerspectivesForward (patom 1) none = none)
#guard decide ((patom 0).evalTemporalPerspectivesForward (patom 1) (some (.finish none)) =
  some ⟨none,none⟩)


/-! Explicit pending perspectives. The termination measure is used only
for proof; neither tree sizes nor whole path lists are computed by the
evaluator. Pending branches carry their own immutable prefix. -/
private abbrev PerspectiveTask (C : Type u) := OrderedUntilSummary × TemporalPerspective C

private def perspectiveCost {C : Type u} : TemporalPerspective C → Nat
  | .finish _ => 1
  | .step _ rest => perspectiveCost rest + 1
  | .choice first second => perspectiveCost first + perspectiveCost second + 1

private def pendingCost {C : Type u} : List (PerspectiveTask C) → Nat
  | [] => 0
  | task :: rest => perspectiveCost task.2 + pendingCost rest

private def pendingReference {C : Type u} (left right : C → Option Bool) :
    List (PerspectiveTask C) → TemporalTruthRange
  | [] => rangeUnit
  | (prior,tree) :: rest =>
    (tree.evalRangeForwardFrom prior left right).combine (pendingReference left right rest)

private theorem range_unit_right (a : TemporalTruthRange) : a.combine rangeUnit = a := by
  rcases a with ⟨l,r⟩
  rcases l with _ | l
  all_goals rcases r with _ | r
  all_goals try cases l
  all_goals try cases r
  all_goals rfl

private theorem perspective_cost_positive {C : Type u} (tree : TemporalPerspective C) :
    0 < perspectiveCost tree := by
  cases tree <;> simp [perspectiveCost]

private theorem forward_settled {C : Type u} (prior : OrderedUntilSummary)
    (left right : C → Option Bool) (tree : TemporalPerspective C)
    (value : Option Bool) (h : prior.settledBoundary = some value) :
    tree.evalRangeForwardFrom prior left right = TemporalTruthRange.single value := by
  rw [temporal_perspective_forward_from_exact]
  exact range_after_summary_settled _ prior value h

private theorem forward_step_full {C : Type u} (prior : OrderedUntilSummary)
    (left right : C → Option Bool) (context : C) (rest : TemporalPerspective C) :
    (TemporalPerspective.step context rest).evalRangeForwardFrom prior left right =
      rest.evalRangeForwardFrom (prior.append ⟨left context,right context⟩) left right := by
  rw [temporal_perspective_forward_from_exact,temporal_perspective_forward_from_exact,
    perspective_step_full,range_after_summary_append]

private theorem forward_choice_full {C : Type u} (prior : OrderedUntilSummary)
    (left right : C → Option Bool) (first second : TemporalPerspective C) :
    (TemporalPerspective.choice first second).evalRangeForwardFrom prior left right =
      (first.evalRangeForwardFrom prior left right).combine
        (second.evalRangeForwardFrom prior left right) := by
  simp only [temporal_perspective_forward_from_exact,perspective_choice_full,
    TemporalTruthRange.afterSummary,temporal_range_prepend_combine]

private def evaluatePending {C : Type u} (left right : C → Option Bool)
    (acc : TemporalTruthRange) (tasks : List (PerspectiveTask C)) : TemporalTruthRange :=
  if acc.allPaths == some false && acc.somePath == some true then acc
  else
    match tasks with
    | [] => acc
    | (prior,tree) :: rest =>
      match prior.settledBoundary with
      | some value => evaluatePending left right (acc.combine (.single value)) rest
      | none =>
        match tree with
        | .finish terminal =>
          evaluatePending left right (acc.combine (.single (prior.atBoundary terminal))) rest
        | .step context tail =>
          let found := prior.atBoundary (right context)
          if found == some true then
            evaluatePending left right (acc.combine (.single (some true))) rest
          else
            evaluatePending left right acc
              ((⟨conjTruth prior.prefixTruth (left context),found⟩,tail)::rest)
        | .choice first second =>
          evaluatePending left right acc ((prior,first)::(prior,second)::rest)
termination_by pendingCost tasks
decreasing_by
  all_goals simp_wf
  all_goals simp only [pendingCost, perspectiveCost]
  all_goals try have hp := perspective_cost_positive tree
  all_goals try omega

private theorem evaluate_pending_exact {C : Type u} (left right : C → Option Bool)
    (acc : TemporalTruthRange) (tasks : List (PerspectiveTask C)) :
    evaluatePending left right acc tasks = acc.combine (pendingReference left right tasks) := by
  rw [evaluatePending.eq_def]
  by_cases extremes : acc.allPaths = some false ∧ acc.somePath = some true
  · have eq : acc = ⟨some false,some true⟩ := by cases acc; simp_all
    simp [eq,range_extremes_absorb]
  · have notExtreme : (acc.allPaths == some false && acc.somePath == some true) = false := by
      simpa using extremes
    simp only [notExtreme, Bool.false_eq_true, ite_false]
    cases tasks with
    | nil => exact (range_unit_right acc).symm
    | cons task rest =>
      rcases task with ⟨prior,tree⟩
      cases h : prior.settledBoundary with
      | some value =>
        simp only [h,pendingReference]
        rw [evaluate_pending_exact left right (acc.combine (.single value)) rest,
          forward_settled prior left right tree value h,range_combine_assoc]
      | none =>
        simp only [h,pendingReference]
        cases tree with
        | finish terminal =>
          simp only
          rw [evaluate_pending_exact left right (acc.combine (.single (prior.atBoundary terminal))) rest]
          simp only [TemporalPerspective.evalRangeForwardFrom,range_combine_assoc]
        | step context tail =>
          rw [forward_step_full]
          by_cases found : prior.atBoundary (right context) = some true
          · simp only [beq_iff_eq,found,ite_true]
            rw [evaluate_pending_exact left right (acc.combine (.single (some true))) rest,
              range_combine_assoc]
            have w : (prior.append ⟨left context,right context⟩).witnessTruth = some true := found
            rw [temporal_perspective_forward_from_exact]
            simp [TemporalTruthRange.afterSummary,w,range_prepend_true]
          · simp only [beq_iff_eq,found,ite_false]
            rw [evaluate_pending_exact left right acc
              ((⟨conjTruth prior.prefixTruth (left context),prior.atBoundary (right context)⟩,tail)::rest)]
            rfl
        | choice first second =>
          simp only
          rw [evaluate_pending_exact left right acc ((prior,first)::(prior,second)::rest),
            pendingReference,pendingReference,forward_choice_full,range_combine_assoc]
termination_by pendingCost tasks
decreasing_by
  all_goals simp_wf
  all_goals simp only [pendingCost, perspectiveCost]
  all_goals try have hp := perspective_cost_positive tree
  all_goals try omega

/-- Explicit stack of pending branches; equivalent to forward evaluation.
The worklist may require heap space proportional to pending branches.
Caller-owned tree construction and destruction are separate. -/
def TemporalPerspective.evalRangeWorklistFrom {C : Type u} (prior : OrderedUntilSummary)
    (left right : C → Option Bool) (tree : TemporalPerspective C) : TemporalTruthRange :=
  evaluatePending left right rangeUnit [(prior,tree)]

theorem temporal_perspective_worklist_from_exact {C : Type u} (prior : OrderedUntilSummary)
    (left right : C → Option Bool) (tree : TemporalPerspective C) :
    tree.evalRangeWorklistFrom prior left right = tree.evalRangeForwardFrom prior left right := by
  rw [TemporalPerspective.evalRangeWorklistFrom,evaluate_pending_exact]
  simp [pendingReference,range_unit_left,range_unit_right]

def TemporalPerspective.evalRangeWorklist {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) : TemporalTruthRange :=
  tree.evalRangeWorklistFrom OrderedUntilSummary.empty left right

theorem temporal_perspective_worklist_exact {C : Type u}
    (left right : C → Option Bool) (tree : TemporalPerspective C) :
    tree.evalRangeWorklist left right = tree.evalRange left right := by
  rw [TemporalPerspective.evalRangeWorklist,temporal_perspective_worklist_from_exact]
  exact temporal_perspective_forward_exact left right tree

def Formula.evalTemporalPerspectivesWorklist {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (tree : Option (TemporalPerspective ((Fin n → E) × KnowledgeState E V R F D))) :
    Option TemporalTruthRange :=
  tree.map (TemporalPerspective.evalRangeWorklist
    (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
    (fun c => right.eval c.1 c.2.free c.2.domains c.2.model))

theorem eval_temporal_perspectives_worklist_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (tree : Option (TemporalPerspective ((Fin n → E) × KnowledgeState E V R F D))) :
    left.evalTemporalPerspectivesWorklist right tree = left.evalTemporalPerspectives right tree := by
  cases tree with
  | none => rfl
  | some snapshots => exact congrArg some (temporal_perspective_worklist_exact _ _ _)

private def worklistCheck (tree : TemporalPerspective TP) : Bool :=
  let answers := tree.paths.map perspectiveIndexed
  decide (tree.evalRangeWorklist Prod.fst Prod.snd = ⟨allTruth answers,someTruth answers⟩) &&
  tpairs.all (fun (p,w) =>
    let prior : OrderedUntilSummary := ⟨p,w⟩
    let transformed := answers.map fun v => disjTruth w (conjTruth p v)
    decide (tree.evalRangeWorklistFrom prior Prod.fst Prod.snd =
      ⟨allTruth transformed,someTruth transformed⟩))

#guard (List.range 3).all fun n => (perspectiveTrees n).all worklistCheck
#guard decide ((patom 0).evalTemporalPerspectivesWorklist (patom 1)
  (some (.step (pcontext false (some true) (some false))
    (.choice (.step (pcontext true none (some true)) (.finish none))
      (.step (pcontext true (some false) (some false)) (.finish (some true)))))) =
        some ⟨some false,some true⟩)
#guard decide ((patom 0).evalTemporalPerspectivesWorklist (patom 1) none = none)
#guard decide ((patom 0).evalTemporalPerspectivesWorklist (patom 1) (some (.finish none)) =
  some ⟨none,none⟩)

end Laiu.OriginQuantification.Dependent
