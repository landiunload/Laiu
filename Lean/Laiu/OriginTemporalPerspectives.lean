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

end Laiu.OriginQuantification.Dependent
