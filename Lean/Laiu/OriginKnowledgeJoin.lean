import Laiu.OriginRefinement

/-! ORIGIN-35: least common refinement of two finite semantic projections.
Unknown semantic values may acquire information; known complete values must
agree exactly. This is NOT a merge of immutable observation histories. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k

/-- Outer none is a conflict, some none is accepted unknown. -/
def joinInfo {A : Type u} [DecidableEq A] (first second : Option A) : Option (Option A) :=
  match first,second with
  | none,x => some x
  | x,none => some x
  | some a,some b => if a = b then some (some a) else none

private theorem refines_none {A : Type u} (a : Option A) : InfoRefines none a := by
  simp [InfoRefines]

theorem join_info_refines {A : Type u} [DecidableEq A] {a b out : Option A}
    (accepted : joinInfo a b = some out) :
    InfoRefines a out ∧ InfoRefines b out := by
  cases a with
  | none =>
    simp [joinInfo] at accepted
    subst out
    exact ⟨refines_none _,info_refines_refl _⟩
  | some x =>
    cases b with
    | none =>
      simp [joinInfo] at accepted
      subst out
      exact ⟨info_refines_refl _,refines_none _⟩
    | some y =>
      by_cases same : x = y
      · subst y
        simp [joinInfo] at accepted
        subst out
        exact ⟨info_refines_refl _,info_refines_refl _⟩
      · simp [joinInfo,same] at accepted

theorem join_info_least {A : Type u} [DecidableEq A] {a b out upper : Option A}
    (accepted : joinInfo a b = some out)
    (left : InfoRefines a upper) (right : InfoRefines b upper) : InfoRefines out upper := by
  cases a with
  | none =>
    simp [joinInfo] at accepted
    subst out
    exact right
  | some x =>
    cases b with
    | none =>
      simp [joinInfo] at accepted
      subst out
      exact left
    | some y =>
      by_cases same : x = y
      · subst y
        simp [joinInfo] at accepted
        subst out
        exact left
      · simp [joinInfo,same] at accepted

theorem join_info_comm {A : Type u} [DecidableEq A] (a b : Option A) :
    joinInfo a b = joinInfo b a := by
  cases a <;> cases b <;> simp [joinInfo,eq_comm]
  rename_i x y
  by_cases same : x = y <;> simp [same]

theorem join_info_conflict {A : Type u} [DecidableEq A] (a b : Option A) :
    joinInfo a b = none ↔ ∃ x y, a = some x ∧ b = some y ∧ x ≠ y := by
  cases a <;> cases b <;> simp [joinInfo]

theorem join_info_no_common_refinement {A : Type u} [DecidableEq A] (a b : Option A) :
    joinInfo a b = none ↔ ¬ ∃ upper, InfoRefines a upper ∧ InfoRefines b upper := by
  constructor
  · intro refused ⟨upper,left,right⟩
    obtain ⟨x,y,hx,hy,differ⟩ := (join_info_conflict a b).1 refused
    have same := (left x hx).symm.trans (right y hy)
    exact differ (Option.some.inj same)
  · intro impossible
    cases joined : joinInfo a b with
    | none => rfl
    | some out =>
      exact False.elim (impossible ⟨out,join_info_refines joined⟩)

/-- Join any finite family of partial values for one semantic key.
Outer none means conflict, while some none means no known value. -/
def joinInfoList {A : Type u} [DecidableEq A] : List (Option A) → Option (Option A)
  | [] => some none
  | head::tail => (joinInfoList tail).bind (joinInfo head)

theorem join_info_list_refines {A : Type u} [DecidableEq A]
    (values : List (Option A)) (out : Option A)
    (accepted : joinInfoList values = some out) :
    ∀ a ∈ values, InfoRefines a out := by
  induction values generalizing out with
  | nil => simp
  | cons head tail ih =>
    cases h : joinInfoList tail with
    | none => simp [joinInfoList,h] at accepted
    | some merged =>
      have pair : joinInfo head merged = some out := by
        simpa [joinInfoList,h] using accepted
      obtain ⟨left,right⟩ := join_info_refines pair
      intro a member
      rcases List.mem_cons.mp member with rfl | inside
      · exact left
      · exact info_refines_trans (ih merged h a inside) right

theorem join_info_list_least {A : Type u} [DecidableEq A]
    (values : List (Option A)) (out upper : Option A)
    (accepted : joinInfoList values = some out)
    (common : ∀ a ∈ values, InfoRefines a upper) : InfoRefines out upper := by
  induction values generalizing out with
  | nil =>
    simp [joinInfoList] at accepted
    subst out
    simp [InfoRefines]
  | cons head tail ih =>
    cases h : joinInfoList tail with
    | none => simp [joinInfoList,h] at accepted
    | some merged =>
      have pair : joinInfo head merged = some out := by
        simpa [joinInfoList,h] using accepted
      exact join_info_least pair (common head (by simp))
        (ih merged h (fun a mem => common a (List.mem_cons_of_mem _ mem)))

theorem join_info_list_exists {A : Type u} [DecidableEq A]
    (values : List (Option A)) :
    (∃ out, joinInfoList values = some out) ↔
      ∃ upper, ∀ a ∈ values, InfoRefines a upper := by
  constructor
  · rintro ⟨out,h⟩
    exact ⟨out,join_info_list_refines values out h⟩
  · rintro ⟨upper,common⟩
    induction values with
    | nil => exact ⟨none,rfl⟩
    | cons head tail ih =>
      obtain ⟨merged,h⟩ := ih (fun a mem => common a (List.mem_cons_of_mem _ mem))
      have right := join_info_list_least tail merged upper h
        (fun a mem => common a (List.mem_cons_of_mem _ mem))
      have left := common head (by simp)
      cases pair : joinInfo head merged with
      | none =>
        exact False.elim ((join_info_no_common_refinement head merged).1 pair
          ⟨upper,left,right⟩)
      | some out =>
        exact ⟨out,by simp [joinInfoList,h,pair]⟩

example : joinInfoList ([] : List (Option Nat)) = some none ∧
    joinInfoList [none,some 2,some 2,none] = some (some 2) ∧
    joinInfoList [none,some 2,none,some 3] = none := by decide

private def joinInfoListCases : Nat → List (List (Option Nat))
  | 0 => [[]]
  | n+1 => [] :: ([none,some 0,some 1,some 2].flatMap fun head =>
      (joinInfoListCases n).map (head :: ·))

private def joinInfoListReference (values : List (Option Nat)) : Option (Option Nat) :=
  match values.filterMap id with
  | [] => some none
  | head::tail => if tail.all (· == head) then some (some head) else none

#guard (joinInfoListCases 5).length == 1365
#guard (joinInfoListCases 5).all (fun values =>
  joinInfoList values == joinInfoListReference values)

/-- Rebracketing a finite join preserves both conflict and unknown. -/
theorem join_info_assoc {A : Type u} [DecidableEq A] (a b c : Option A) :
    (joinInfo a b).bind (fun x => joinInfo x c) =
      (joinInfo b c).bind (joinInfo a) := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      cases c with
      | none => rfl
      | some z => by_cases h : y = z <;> simp [joinInfo,h]
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      cases c with
      | none => by_cases h : x = y <;> simp [joinInfo,h]
      | some z =>
        by_cases hxy : x = y
        · subst y
          by_cases hxz : x = z <;> simp [joinInfo,hxz]
        · by_cases hyz : y = z
          · subst z
            simp [joinInfo,hxy]
          · simp [joinInfo,hxy,hyz]

/-- Stream from the left with a constant-size accumulator. Once a conflict
is seen, the suffix is immaterial for this operation's conflict-only result.
This favors early conflicts, not conflicts near the end of the input. -/
def joinInfoListFrom {A : Type u} [DecidableEq A] (current : Option A) :
    List (Option A) → Option (Option A)
  | [] => some current
  | head::tail =>
    match joinInfo current head with
    | none => none
    | some next => joinInfoListFrom next tail

def joinInfoListForward {A : Type u} [DecidableEq A] (values : List (Option A)) :
    Option (Option A) := joinInfoListFrom none values

theorem join_info_list_from_eq {A : Type u} [DecidableEq A]
    (current : Option A) (values : List (Option A)) :
    joinInfoListFrom current values = (joinInfoList values).bind (joinInfo current) := by
  induction values generalizing current with
  | nil => cases current <;> rfl
  | cons head tail ih =>
    cases h : joinInfoList tail with
    | none =>
      cases j : joinInfo current head <;>
        simp [joinInfoListFrom,joinInfoList,j,h,ih]
    | some out =>
      have assoc := join_info_assoc current head out
      cases j : joinInfo current head <;>
        simpa [joinInfoListFrom,joinInfoList,j,h,ih] using assoc

theorem join_info_list_forward_eq {A : Type u} [DecidableEq A]
    (values : List (Option A)) : joinInfoListForward values = joinInfoList values := by
  rw [joinInfoListForward,join_info_list_from_eq]
  cases joinInfoList values <;> rfl

#guard (joinInfoListCases 5).all (fun values =>
  joinInfoListForward values == joinInfoListReference values)

/-- Joining successive batches is equivalent to joining their concatenation,
including the distinction between conflict and accepted unknown. -/
theorem join_info_list_from_append {A : Type u} [DecidableEq A]
    (current : Option A) (first second : List (Option A)) :
    joinInfoListFrom current (first ++ second) =
      (joinInfoListFrom current first).bind
        (fun next => joinInfoListFrom next second) := by
  induction first generalizing current with
  | nil => rfl
  | cons head tail ih =>
    cases h : joinInfo current head <;>
      simp [joinInfoListFrom,h,ih]

/-- Consume batches directly instead of materializing their flattened list.
A conflict aborts both the current batch and the remainder. -/
def joinInfoChunksFrom {A : Type u} [DecidableEq A] (current : Option A) :
    List (List (Option A)) → Option (Option A)
  | [] => some current
  | chunk::rest =>
    match joinInfoListFrom current chunk with
    | none => none
    | some next => joinInfoChunksFrom next rest

def joinInfoChunks {A : Type u} [DecidableEq A]
    (chunks : List (List (Option A))) : Option (Option A) :=
  joinInfoChunksFrom none chunks

theorem join_info_chunks_from_eq {A : Type u} [DecidableEq A]
    (current : Option A) (chunks : List (List (Option A))) :
    joinInfoChunksFrom current chunks = joinInfoListFrom current chunks.flatten := by
  induction chunks generalizing current with
  | nil => rfl
  | cons chunk rest ih =>
    simp only [List.flatten_cons,join_info_list_from_append]
    cases h : joinInfoListFrom current chunk <;>
      simp [joinInfoChunksFrom,h,ih]

theorem join_info_chunks_eq {A : Type u} [DecidableEq A]
    (chunks : List (List (Option A))) :
    joinInfoChunks chunks = joinInfoList chunks.flatten := by
  rw [joinInfoChunks,join_info_chunks_from_eq,← joinInfoListForward,
    join_info_list_forward_eq]

/- Every pair of lists of length at most three, including empty batches,
has the same result as the independent known-value reference. -/
#guard (joinInfoListCases 3).all (fun first =>
  (joinInfoListCases 3).all (fun second =>
    joinInfoChunks [first,[],second] == joinInfoListReference (first ++ second)))

#guard joinInfoChunks ([[],[]] : List (List (Option Nat))) == some none
#guard joinInfoChunks [[some 2],[],[none,some 2],[some 3]] == none

/-- Mutual information refinement identifies a partial value exactly. -/
theorem info_refines_antisymm {A : Type u} {a b : Option A}
    (left : InfoRefines a b) (right : InfoRefines b a) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact (right y rfl)
  | some x => exact (left x rfl).symm

/-- The result depends on the set of known values, not the number or order
of projections or the number of unknowns. This does not identify their
provenance or observation histories. -/
theorem join_info_list_same_known {A : Type u} [DecidableEq A]
    (first second : List (Option A))
    (same : ∀ x, some x ∈ first ↔ some x ∈ second) :
    joinInfoList first = joinInfoList second := by
  have common (upper : Option A) :
      (∀ a ∈ first, InfoRefines a upper) ↔
      (∀ a ∈ second, InfoRefines a upper) := by
    constructor
    · intro h a mem
      cases a with
      | none => exact refines_none _
      | some x => exact h _ ((same x).2 mem)
    · intro h a mem
      cases a with
      | none => exact refines_none _
      | some x => exact h _ ((same x).1 mem)
  cases l : joinInfoList first with
  | none =>
    cases r : joinInfoList second with
    | none => rfl
    | some out =>
      have ⟨next,ok⟩ := (join_info_list_exists first).2
        ⟨out,(common out).2 (join_info_list_refines second out r)⟩
      simp [l] at ok
  | some a =>
    cases r : joinInfoList second with
    | none =>
      have ⟨next,ok⟩ := (join_info_list_exists second).2
        ⟨a,(common a).1 (join_info_list_refines first a l)⟩
      simp [r] at ok
    | some b =>
      have ab := join_info_list_least first a b l
        ((common b).2 (join_info_list_refines second b r))
      have ba := join_info_list_least second b a r
        ((common a).1 (join_info_list_refines first a l))
      rw [info_refines_antisymm ab ba]

theorem join_info_list_perm {A : Type u} [DecidableEq A]
    {first second : List (Option A)} (perm : first.Perm second) :
    joinInfoList first = joinInfoList second :=
  join_info_list_same_known first second (fun _ => perm.mem_iff)

/-- A finite family yields accepted unknown exactly when there is no
known member. A conflict is not accepted unknown. -/
theorem join_info_list_unknown_iff {A : Type u} [DecidableEq A]
    (values : List (Option A)) :
    joinInfoList values = some none ↔ ∀ x, some x ∉ values := by
  constructor
  · intro h x mem
    have impossible := join_info_list_refines values none h (some x) mem x rfl
    contradiction
  · intro h
    have eq := join_info_list_same_known values []
      (fun x => by simp [h x])
    simpa [joinInfoList] using eq

/- Reorder, duplicate, and remove unknowns in every finite regression input.
The independent reference also checks the accepted-unknown criterion. -/
#guard (joinInfoListCases 5).all (fun values =>
  let expected := joinInfoListReference values
  joinInfoList values.reverse == expected &&
  joinInfoList (none :: (values ++ values)) == expected &&
  joinInfoList (values.filter Option.isSome) == expected &&
  (expected == some none) == values.all Option.isNone)

/-- An accepted known result actually occurs among the inputs. -/
theorem join_info_list_known_member {A : Type u} [DecidableEq A]
    (values : List (Option A)) (x : A)
    (accepted : joinInfoList values = some (some x)) :
    some x ∈ values := by
  by_cases member : some x ∈ values
  · exact member
  · have allUnknown : ∀ a ∈ values, InfoRefines a none := by
      intro a mem
      cases a with
      | none => exact refines_none _
      | some y =>
        have same := join_info_list_refines values (some x) accepted (some y) mem y rfl
        have eq := Option.some.inj same
        subst y
        exact False.elim (member mem)
    have impossible := join_info_list_least values (some x) none accepted allUnknown x rfl
    contradiction

/-- A known result has both a supporting member and agreement of every
known input. A complete ordered value is compared as a whole. -/
theorem join_info_list_known_iff {A : Type u} [DecidableEq A]
    (values : List (Option A)) (x : A) :
    joinInfoList values = some (some x) ↔
      some x ∈ values ∧ ∀ y, some y ∈ values → y = x := by
  constructor
  · intro accepted
    refine ⟨join_info_list_known_member values x accepted,?_⟩
    intro y mem
    exact (Option.some.inj
      (join_info_list_refines values (some x) accepted (some y) mem y rfl)).symm
  · rintro ⟨member,agreement⟩
    have same : ∀ y, some y ∈ values ↔ some y ∈ [some x] := by
      intro y
      constructor
      · intro mem
        simp [agreement y mem]
      · intro mem
        have eq : y = x := by simpa using mem
        subst y
        exact member
    simpa [joinInfoList,joinInfo] using
      join_info_list_same_known values [some x] same

/-- A conflict is equivalent to an incompatible pair of known members,
not just a failed attempt to find a common value. -/
theorem join_info_list_conflict_iff {A : Type u} [DecidableEq A]
    (values : List (Option A)) :
    joinInfoList values = none ↔
      ∃ x y, some x ∈ values ∧ some y ∈ values ∧ x ≠ y := by
  constructor
  · intro conflict
    induction values with
    | nil => simp [joinInfoList] at conflict
    | cons head tail ih =>
      cases h : joinInfoList tail with
      | none =>
        obtain ⟨x,y,hx,hy,neq⟩ := ih h
        exact ⟨x,y,List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy,neq⟩
      | some merged =>
        have pair : joinInfo head merged = none := by
          simpa [joinInfoList,h] using conflict
        obtain ⟨x,y,hx,hy,neq⟩ := (join_info_conflict head merged).1 pair
        have mem : some y ∈ tail :=
          join_info_list_known_member tail y (by simpa [hy] using h)
        exact ⟨x,y,by simp [hx],List.mem_cons_of_mem _ mem,neq⟩
  · rintro ⟨x,y,hx,hy,neq⟩
    cases joined : joinInfoList values with
    | none => rfl
    | some out =>
      have left := join_info_list_refines values out joined (some x) hx x rfl
      have right := join_info_list_refines values out joined (some y) hy y rfl
      exact False.elim (neq (Option.some.inj (left.symm.trans right)))

/- Independent pairwise conflict and supporting-member tests. -/
#guard (joinInfoListCases 5).all (fun values =>
  let known := values.filterMap id
  let failed := known.any (fun x => known.any (fun y => x != y))
  (joinInfoList values == none) == failed &&
  [0,1,2].all (fun x =>
    (joinInfoList values == some (some x)) ==
      (known.contains x && known.all (· == x))))

/-- Like the forward join, but retain an incompatible pair when the first
mismatch with the accumulated known value is encountered. This reports
values, not their source identities or immutable observation history. -/
def joinInfoDiagnoseFrom {A : Type u} [DecidableEq A] (current : Option A) :
    List (Option A) → Except (A × A) (Option A)
  | [] => .ok current
  | none::tail => joinInfoDiagnoseFrom current tail
  | some value::tail =>
    match current with
    | none => joinInfoDiagnoseFrom (some value) tail
    | some known =>
      if known = value then joinInfoDiagnoseFrom current tail
      else .error (known,value)

def joinInfoDiagnose {A : Type u} [DecidableEq A] (values : List (Option A)) :
    Except (A × A) (Option A) := joinInfoDiagnoseFrom none values

/-- Forget only the diagnostic payload, preserving conflict versus unknown. -/
def diagnosisValue {A : Type u} : Except (A × A) (Option A) → Option (Option A)
  | .error _ => none
  | .ok value => some value

theorem join_info_diagnose_from_eq {A : Type u} [DecidableEq A]
    (current : Option A) (values : List (Option A)) :
    diagnosisValue (joinInfoDiagnoseFrom current values) =
      joinInfoListFrom current values := by
  induction values generalizing current with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none =>
      cases current <;> simpa [joinInfoDiagnoseFrom,joinInfoListFrom,joinInfo] using ih _
    | some y =>
      cases current with
      | none => simpa [joinInfoDiagnoseFrom,joinInfoListFrom,joinInfo] using ih (some y)
      | some x =>
        by_cases h : x = y
        · simpa [joinInfoDiagnoseFrom,joinInfoListFrom,joinInfo,h] using ih (some x)
        · simp [joinInfoDiagnoseFrom,joinInfoListFrom,joinInfo,h,diagnosisValue]

theorem join_info_diagnose_eq {A : Type u} [DecidableEq A]
    (values : List (Option A)) :
    diagnosisValue (joinInfoDiagnose values) = joinInfoList values := by
  rw [joinInfoDiagnose,join_info_diagnose_from_eq,← joinInfoListForward,
    join_info_list_forward_eq]

/-- Every reported conflict consists of two distinct actual input values.
The initial accumulator counts as an input in the generalized version. -/
theorem join_info_diagnose_from_sound {A : Type u} [DecidableEq A]
    (current : Option A) (values : List (Option A)) (x y : A)
    (refused : joinInfoDiagnoseFrom current values = .error (x,y)) :
    some x ∈ current::values ∧ some y ∈ current::values ∧ x ≠ y := by
  induction values generalizing current with
  | nil => simp [joinInfoDiagnoseFrom] at refused
  | cons head tail ih =>
    have lift (next : Option A) (source : next = current ∨ next = head)
        (err : joinInfoDiagnoseFrom next tail = .error (x,y)) :
        some x ∈ current::head::tail ∧ some y ∈ current::head::tail ∧ x ≠ y := by
      obtain ⟨hx,hy,neq⟩ := ih next err
      have promote (a : Option A) (mem : a ∈ next::tail) :
          a ∈ current::head::tail := by
        rcases List.mem_cons.mp mem with eq | inside
        · rcases source with same | same <;> simp [eq,same]
        · simp [inside]
      exact ⟨promote _ hx,promote _ hy,neq⟩
    cases head with
    | none => exact lift current (Or.inl rfl) (by simpa [joinInfoDiagnoseFrom] using refused)
    | some v =>
      cases current with
      | none =>
        exact lift (some v) (Or.inr rfl) (by simpa [joinInfoDiagnoseFrom] using refused)
      | some w =>
        by_cases same : w = v
        · exact lift (some w) (Or.inl rfl)
            (by simpa [joinInfoDiagnoseFrom,same] using refused)
        · simp [joinInfoDiagnoseFrom,same] at refused
          rcases refused with ⟨rfl,rfl⟩
          exact ⟨by simp,by simp,same⟩

theorem join_info_diagnose_sound {A : Type u} [DecidableEq A]
    (values : List (Option A)) (x y : A)
    (refused : joinInfoDiagnose values = .error (x,y)) :
    some x ∈ values ∧ some y ∈ values ∧ x ≠ y := by
  simpa using join_info_diagnose_from_sound none values x y refused

theorem join_info_diagnose_conflict_iff {A : Type u} [DecidableEq A]
    (values : List (Option A)) :
    (∃ x y, joinInfoDiagnose values = .error (x,y)) ↔ joinInfoList values = none := by
  rw [← join_info_diagnose_eq]
  cases h : joinInfoDiagnose values with
  | error pair =>
    rcases pair with ⟨x,y⟩
    simp [diagnosisValue]
  | ok value => simp [diagnosisValue]

private def diagnosisEq (left right : Except (Nat × Nat) (Option Nat)) : Bool :=
  match left,right with
  | .error a,.error b => a == b
  | .ok a,.ok b => a == b
  | _,_ => false

private def diagnoseReference (values : List (Option Nat)) :
    Except (Nat × Nat) (Option Nat) :=
  match values.filterMap id with
  | [] => .ok none
  | head::tail =>
    match tail.find? (· != head) with
    | none => .ok (some head)
    | some value => .error (head,value)

/- Check exact pair and successful unknown/known against an independent
materializing reference, as well as equality to the old join. -/
#guard (joinInfoListCases 5).all (fun values =>
  diagnosisEq (joinInfoDiagnose values) (diagnoseReference values) &&
  diagnosisValue (joinInfoDiagnose values) == joinInfoListReference values)

/-- A successful diagnostic prefix passes its retained value to the next
batch. A failed prefix preserves the same pair and never inspects the suffix. -/
theorem join_info_diagnose_from_append {A : Type u} [DecidableEq A]
    (current : Option A) (first second : List (Option A)) :
    joinInfoDiagnoseFrom current (first ++ second) =
      (joinInfoDiagnoseFrom current first).bind
        (fun next => joinInfoDiagnoseFrom next second) := by
  induction first generalizing current with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => simpa [joinInfoDiagnoseFrom] using ih current
    | some y =>
      cases current with
      | none => simpa [joinInfoDiagnoseFrom] using ih (some y)
      | some x =>
        by_cases h : x = y
        · simpa [joinInfoDiagnoseFrom,h] using ih (some x)
        · simp [joinInfoDiagnoseFrom,h,Except.bind]

/-- Process batches without materializing their flattened list. The order
of batches and members is preserved, including the diagnostic pair. -/
def joinInfoDiagnoseChunksFrom {A : Type u} [DecidableEq A] (current : Option A) :
    List (List (Option A)) → Except (A × A) (Option A)
  | [] => .ok current
  | chunk::rest =>
    match joinInfoDiagnoseFrom current chunk with
    | .error pair => .error pair
    | .ok next => joinInfoDiagnoseChunksFrom next rest

def joinInfoDiagnoseChunks {A : Type u} [DecidableEq A]
    (chunks : List (List (Option A))) : Except (A × A) (Option A) :=
  joinInfoDiagnoseChunksFrom none chunks

theorem join_info_diagnose_chunks_from_eq {A : Type u} [DecidableEq A]
    (current : Option A) (chunks : List (List (Option A))) :
    joinInfoDiagnoseChunksFrom current chunks = joinInfoDiagnoseFrom current chunks.flatten := by
  induction chunks generalizing current with
  | nil => rfl
  | cons chunk rest ih =>
    simp only [List.flatten_cons,join_info_diagnose_from_append]
    cases h : joinInfoDiagnoseFrom current chunk <;>
      simp [joinInfoDiagnoseChunksFrom,h,Except.bind,ih]

theorem join_info_diagnose_chunks_eq {A : Type u} [DecidableEq A]
    (chunks : List (List (Option A))) :
    joinInfoDiagnoseChunks chunks = joinInfoDiagnose chunks.flatten := by
  exact join_info_diagnose_chunks_from_eq none chunks

/-- A diagnostic batch boundary cannot create or change a conflict.
Forgetting the pair is exactly the existing non-diagnostic batch result. -/
theorem join_info_diagnose_chunks_value {A : Type u} [DecidableEq A]
    (chunks : List (List (Option A))) :
    diagnosisValue (joinInfoDiagnoseChunks chunks) = joinInfoChunks chunks := by
  rw [join_info_diagnose_chunks_eq,join_info_diagnose_eq,join_info_chunks_eq]

/- Every pair of lists of length at most three, with an empty middle batch,
compared against the independent materializing reference. -/
#guard (joinInfoListCases 3).all (fun first =>
  (joinInfoListCases 3).all (fun second =>
    diagnosisEq (joinInfoDiagnoseChunks [first,[],second])
      (diagnoseReference (first ++ second)) &&
    diagnosisValue (joinInfoDiagnoseChunks [first,[],second]) ==
      joinInfoChunks [first,[],second]))

#guard diagnosisEq (joinInfoDiagnoseChunks [[some 0],[],[none,some 1],[some 2]])
  (.error (0,1))
#guard diagnosisEq (joinInfoDiagnoseChunks [[],[]]) (.ok none)

/-- Evaluate a finite family of projections at one key without first
materializing all of their values. Stop at the first incompatible value. -/
def joinSourcesAtFrom {K : Type k} {A : Type u} [DecidableEq A]
    (current : Option A) (key : K) :
    List (K → Option A) → Except (A × A) (Option A)
  | [] => .ok current
  | source::tail =>
    match source key with
    | none => joinSourcesAtFrom current key tail
    | some value =>
      match current with
      | none => joinSourcesAtFrom (some value) key tail
      | some known =>
        if known = value then joinSourcesAtFrom current key tail
        else .error (known,value)

def joinSourcesAt {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) (key : K) :
    Except (A × A) (Option A) := joinSourcesAtFrom none key sources

theorem join_sources_at_from_eq {K : Type k} {A : Type u} [DecidableEq A]
    (current : Option A) (key : K) (sources : List (K → Option A)) :
    joinSourcesAtFrom current key sources =
      joinInfoDiagnoseFrom current (sources.map (fun source => source key)) := by
  induction sources generalizing current with
  | nil => rfl
  | cons source tail ih =>
    cases h : source key with
    | none => simpa [joinSourcesAtFrom,joinInfoDiagnoseFrom,h] using ih current
    | some y =>
      cases current with
      | none => simpa [joinSourcesAtFrom,joinInfoDiagnoseFrom,h] using ih (some y)
      | some x =>
        by_cases same : x = y
        · simpa [joinSourcesAtFrom,joinInfoDiagnoseFrom,h,same] using ih (some x)
        · simp [joinSourcesAtFrom,joinInfoDiagnoseFrom,h,same]

theorem join_sources_at_eq {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) (key : K) :
    joinSourcesAt sources key = joinInfoDiagnose (sources.map (fun source => source key)) :=
  join_sources_at_from_eq none key sources

theorem join_sources_at_value {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) (key : K) :
    diagnosisValue (joinSourcesAt sources key) =
      joinInfoList (sources.map (fun source => source key)) := by
  rw [join_sources_at_eq,join_info_diagnose_eq]

/-- Merge a finite family on an explicit ordered inventory. A refusal
contains the conflicting key and incompatible known values, not source IDs.
No value outside this inventory, nor confidence or provenance, is asserted. -/
def joinManyOn {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) :
    List K → Except (K × A × A) (List (K × Option A))
  | [] => .ok []
  | key::rest =>
    match joinSourcesAt sources key with
    | .error (x,y) => .error (key,x,y)
    | .ok value => (joinManyOn sources rest).map (fun rows => (key,value)::rows)

theorem join_many_on_rows {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K) (rows : List (K × Option A))
    (ok : joinManyOn sources keys = .ok rows) :
    rows.map Prod.fst = keys ∧
      ∀ row ∈ rows, joinInfoList (sources.map (fun source => source row.1)) = some row.2 := by
  induction keys generalizing rows with
  | nil =>
    simp [joinManyOn] at ok
    subst rows
    simp
  | cons key rest ih =>
    cases h : joinSourcesAt sources key with
    | error pair =>
      rcases pair with ⟨x,y⟩
      simp [joinManyOn,h] at ok
    | ok value =>
      cases tail : joinManyOn sources rest with
      | error err => simp [joinManyOn,h,tail,Except.map] at ok
      | ok entries =>
        simp [joinManyOn,h,tail,Except.map] at ok
        subst rows
        obtain ⟨order,valid⟩ := ih entries tail
        constructor
        · simp [order]
        · intro row mem
          rcases List.mem_cons.mp mem with eq | inside
          · subst row
            rw [← join_sources_at_value,h]
            rfl
          · exact valid row inside

theorem join_many_on_conflict {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K) (key : K) (x y : A)
    (refused : joinManyOn sources keys = .error (key,x,y)) :
    key ∈ keys ∧
      some x ∈ sources.map (fun source => source key) ∧
      some y ∈ sources.map (fun source => source key) ∧ x ≠ y := by
  induction keys with
  | nil => simp [joinManyOn] at refused
  | cons head rest ih =>
    cases h : joinSourcesAt sources head with
    | error pair =>
      rcases pair with ⟨a,b⟩
      simp [joinManyOn,h] at refused
      rcases refused with ⟨rfl,rfl,rfl⟩
      have sound := join_info_diagnose_sound _ _ _ ((join_sources_at_eq sources _).symm.trans h)
      exact ⟨by simp,sound⟩
    | ok value =>
      cases t : joinManyOn sources rest with
      | ok rows => simp [joinManyOn,h,t,Except.map] at refused
      | error err =>
        have same : err = (key,x,y) := by simpa [joinManyOn,h,t,Except.map] using refused
        subst err
        obtain ⟨member,sound⟩ := ih t
        exact ⟨List.mem_cons_of_mem _ member,sound⟩

/-- A diagnostic conflict has actual supporting projections at the reported
key. It does not identify a unique source or decide which is trustworthy. -/
theorem join_many_on_conflict_sources {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K) (key : K) (x y : A)
    (refused : joinManyOn sources keys = .error (key,x,y)) :
    ∃ left right, left ∈ sources ∧ right ∈ sources ∧
      left key = some x ∧ right key = some y ∧ x ≠ y := by
  obtain ⟨_,hx,hy,neq⟩ := join_many_on_conflict sources keys key x y refused
  obtain ⟨left,lmem,lval⟩ := List.mem_map.mp hx
  obtain ⟨right,rmem,rval⟩ := List.mem_map.mp hy
  exact ⟨left,right,lmem,rmem,lval,rval,neq⟩

private def manyReference (sources : List (Nat → Option Nat)) (keys : List Nat) :
    Except (Nat × Nat × Nat) (List (Nat × Option Nat)) :=
  let rows := keys.map (fun key => (key,diagnoseReference (sources.map (fun src => src key))))
  match rows.find? (fun row =>
      match row.2 with | .error _ => true | .ok _ => false) with
  | some (key,.error (x,y)) => .error (key,x,y)
  | _ => .ok (rows.filterMap (fun row =>
    match row.2 with | .ok value => some (row.1,value) | .error _ => none))

private def manyEq (left right : Except (Nat × Nat × Nat) (List (Nat × Option Nat))) : Bool :=
  match left,right with
  | .error a,.error b => a == b
  | .ok a,.ok b => a == b
  | _,_ => false

private def projectionPairs : List (Option Nat × Option Nat) :=
  [none,some 0,some 1].flatMap (fun a => [none,some 0,some 1].map (fun b => (a,b)))

private def pairProjection (p : Option Nat × Option Nat) (key : Nat) : Option Nat :=
  if key = 0 then p.1 else p.2

/- All three-projection combinations over two keys, with empty, reordered,
and duplicate inventories, compared against a separate materializing reference. -/
#guard projectionPairs.all (fun a => projectionPairs.all (fun b =>
  projectionPairs.all (fun c =>
    let sources := [a,b,c].map pairProjection
    [[],[0],[1],[0,1],[1,0],[0,0],[0,1,0]].all (fun keys =>
      manyEq (joinManyOn sources keys) (manyReference sources keys)))))

#guard manyEq (joinManyOn ([] : List (Nat → Option Nat)) [0,1]) (.ok [(0,none),(1,none)])

/-- The finite inventory is explicit. Outside it no value is asserted. The
first conflicting key (in the supplied order) is returned, not a partial
merged table. Duplicate inventory keys have identical results. -/
def joinOn {K : Type k} {A : Type u} [DecidableEq A]
    (first second : K → Option A) :
    List K → Except K (List (K × Option A))
  | [] => .ok []
  | key::rest =>
    match joinInfo (first key) (second key) with
    | none => .error key
    | some value => (joinOn first second rest).map (fun rows => (key,value)::rows)

def readKnowledge {K : Type k} {A : Type u} [DecidableEq K]
    (key : K) : List (K × Option A) → Option A
  | [] => none
  | (other,value)::rest => if key = other then value else readKnowledge key rest

/-- Coverage is a premise about a semantic projection, not a statement that
all possible entities or requests have been enumerated. Unknown outside
the inventory is allowed; known outside is not. -/
def Covers {K : Type k} {A : Type u} (keys : List K) (source : K → Option A) : Prop :=
  ∀ key, source key ≠ none → key ∈ keys

theorem join_on_rows {K : Type k} {A : Type u} [DecidableEq A]
    (first second : K → Option A) (keys : List K) (rows : List (K × Option A))
    (ok : joinOn first second keys = .ok rows) :
    rows.map Prod.fst = keys ∧
      ∀ row ∈ rows, joinInfo (first row.1) (second row.1) = some row.2 := by
  induction keys generalizing rows with
  | nil =>
    simp [joinOn] at ok
    subst rows
    simp
  | cons key rest ih =>
    cases h : joinInfo (first key) (second key) with
    | none => simp [joinOn,h] at ok
    | some value =>
      cases tail : joinOn first second rest with
      | error err => simp [joinOn,h,tail,Except.map] at ok
      | ok entries =>
        simp [joinOn,h,tail,Except.map] at ok
        subst rows
        obtain ⟨order,valid⟩ := ih entries tail
        constructor
        · simp [order]
        · intro row mem
          rcases List.mem_cons.mp mem with eq | mem
          · subst row
            exact h
          · exact valid row mem

theorem join_on_first_conflict {K : Type k} {A : Type u} [DecidableEq A]
    (first second : K → Option A) (keys : List K) (key : K) :
    joinOn first second keys = .error key ↔
      keys.find? (fun k => (joinInfo (first k) (second k)).isNone) = some key := by
  induction keys with
  | nil => simp [joinOn]
  | cons head rest ih =>
    cases h : joinInfo (first head) (second head) with
    | none => simp [joinOn,h]
    | some value =>
      cases tail : joinOn first second rest <;>
        simp_all [joinOn,Except.map]

theorem join_on_conflict_key {K : Type k} {A : Type u} [DecidableEq A]
    (first second : K → Option A) (keys : List K) (key : K)
    (refused : joinOn first second keys = .error key) :
    joinInfo (first key) (second key) = none := by
  have found := (join_on_first_conflict first second keys key).1 refused
  simpa using List.find?_some found

private theorem read_outside {K : Type k} {A : Type u} [DecidableEq K]
    (rows : List (K × Option A)) (key : K) (notFound : key ∉ rows.map Prod.fst) :
    readKnowledge key rows = none := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨other,value⟩
    simp only [List.map_cons,List.mem_cons,not_or] at notFound
    simp [readKnowledge,notFound.1,ih notFound.2]

private theorem read_joined {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (first second : K → Option A) (rows : List (K × Option A)) (key : K)
    (mem : key ∈ rows.map Prod.fst)
    (valid : ∀ row ∈ rows, joinInfo (first row.1) (second row.1) = some row.2) :
    joinInfo (first key) (second key) = some (readKnowledge key rows) := by
  induction rows with
  | nil => simp at mem
  | cons row rest ih =>
    rcases row with ⟨other,value⟩
    by_cases same : key = other
    · subst other
      simpa [readKnowledge] using valid (key,value) (List.mem_cons_self ..)
    · have inside : key ∈ rest.map Prod.fst := by simpa [same] using mem
      simpa [readKnowledge,same] using ih inside
        (fun row hm => valid row (List.mem_cons_of_mem _ hm))

theorem join_on_read {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (first second : K → Option A) (keys : List K) (rows : List (K × Option A))
    (ok : joinOn first second keys = .ok rows) (key : K) (mem : key ∈ keys) :
    joinInfo (first key) (second key) = some (readKnowledge key rows) := by
  obtain ⟨order,valid⟩ := join_on_rows first second keys rows ok
  exact read_joined first second rows key (order.symm ▸ mem) valid

/-- Full semantic preservation requires both projections' known keys to be
covered. No claim is made for omitted known values of a scoped join. -/
theorem join_on_refines {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (first second : K → Option A) (keys : List K) (rows : List (K × Option A))
    (ok : joinOn first second keys = .ok rows)
    (leftCovered : Covers keys first) (rightCovered : Covers keys second) (key : K) :
    InfoRefines (first key) (readKnowledge key rows) ∧
      InfoRefines (second key) (readKnowledge key rows) := by
  by_cases mem : key ∈ keys
  · exact join_info_refines (join_on_read first second keys rows ok key mem)
  · have l : first key = none := by
      cases h : first key with
      | none => rfl
      | some value => exact False.elim (mem (leftCovered key (by simp [h])))
    have r : second key = none := by
      cases h : second key with
      | none => rfl
      | some value => exact False.elim (mem (rightCovered key (by simp [h])))
    rw [l,r]
    exact ⟨refines_none _,refines_none _⟩

theorem join_on_least {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (first second upper : K → Option A) (keys : List K) (rows : List (K × Option A))
    (ok : joinOn first second keys = .ok rows)
    (left : ∀ key, InfoRefines (first key) (upper key))
    (right : ∀ key, InfoRefines (second key) (upper key)) (key : K) :
    InfoRefines (readKnowledge key rows) (upper key) := by
  by_cases mem : key ∈ keys
  · exact join_info_least (join_on_read first second keys rows ok key mem) (left key) (right key)
  · have order := (join_on_rows first second keys rows ok).1
    have outside : key ∉ rows.map Prod.fst := by simpa [order] using mem
    rw [read_outside rows key outside]
    exact refines_none _

private theorem read_many_joined {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (sources : List (K → Option A)) (rows : List (K × Option A)) (key : K)
    (mem : key ∈ rows.map Prod.fst)
    (valid : ∀ row ∈ rows, joinInfoList (sources.map (fun src => src row.1)) = some row.2) :
    joinInfoList (sources.map (fun src => src key)) = some (readKnowledge key rows) := by
  induction rows with
  | nil => simp at mem
  | cons row rest ih =>
    rcases row with ⟨other,value⟩
    by_cases same : key = other
    · subst other
      simpa [readKnowledge] using valid (key,value) (List.mem_cons_self ..)
    · have inside : key ∈ rest.map Prod.fst := by simpa [same] using mem
      simpa [readKnowledge,same] using ih inside
        (fun row hm => valid row (List.mem_cons_of_mem _ hm))

theorem join_many_on_read {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K) (rows : List (K × Option A))
    (ok : joinManyOn sources keys = .ok rows) (key : K) (mem : key ∈ keys) :
    joinInfoList (sources.map (fun src => src key)) = some (readKnowledge key rows) := by
  obtain ⟨order,valid⟩ := join_many_on_rows sources keys rows ok
  exact read_many_joined sources rows key (order.symm ▸ mem) valid

/-- All known values of every input must be covered before claiming a
global common refinement, not merely a successful scoped join. -/
theorem join_many_on_refines {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K) (rows : List (K × Option A))
    (ok : joinManyOn sources keys = .ok rows)
    (covered : ∀ source ∈ sources, Covers keys source)
    (source : K → Option A) (member : source ∈ sources) (key : K) :
    InfoRefines (source key) (readKnowledge key rows) := by
  by_cases mem : key ∈ keys
  · exact join_info_list_refines _ _ (join_many_on_read sources keys rows ok key mem)
      _ (List.mem_map.mpr ⟨source,member,rfl⟩)
  · have unknown : source key = none := by
      cases h : source key with
      | none => rfl
      | some x => exact False.elim (mem (covered source member key (by simp [h])))
    rw [unknown]
    exact refines_none _

/-- Even a scoped successful result refines every global common upper
bound. Coverage is needed for the result to be a common bound itself. -/
theorem join_many_on_least {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K) (rows : List (K × Option A))
    (ok : joinManyOn sources keys = .ok rows) (upper : K → Option A)
    (common : ∀ source ∈ sources, ∀ key, InfoRefines (source key) (upper key))
    (key : K) : InfoRefines (readKnowledge key rows) (upper key) := by
  by_cases mem : key ∈ keys
  · apply join_info_list_least _ _ _ (join_many_on_read sources keys rows ok key mem)
    intro a inside
    obtain ⟨source,member,rfl⟩ := List.mem_map.mp inside
    exact common source member key
  · have order := (join_many_on_rows sources keys rows ok).1
    have outside : key ∉ rows.map Prod.fst := by simpa [order] using mem
    rw [read_outside rows key outside]
    exact refines_none _

/-- An observed conflict refutes any global common bound even without
coverage. It does not choose which projection to trust. -/
theorem join_many_on_no_common_refinement {K : Type k} {A : Type u} [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K) (key : K) (x y : A)
    (refused : joinManyOn sources keys = .error (key,x,y))
    (upper : K → Option A)
    (common : ∀ source ∈ sources, ∀ key, InfoRefines (source key) (upper key)) : False := by
  obtain ⟨left,right,lmem,rmem,lval,rval,neq⟩ :=
    join_many_on_conflict_sources sources keys key x y refused
  have a := common left lmem key x lval
  have b := common right rmem key y rval
  exact neq (Option.some.inj (a.symm.trans b))

/-- With coverage, finite merge success is equivalent to existence of
a global common information refinement. An omitted key is not a proof
of compatibility. -/
theorem join_many_on_exists {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (sources : List (K → Option A)) (keys : List K)
    (covered : ∀ source ∈ sources, Covers keys source) :
    (∃ rows, joinManyOn sources keys = .ok rows) ↔
      ∃ upper : K → Option A,
        ∀ source ∈ sources, ∀ key, InfoRefines (source key) (upper key) := by
  constructor
  · rintro ⟨rows,ok⟩
    exact ⟨fun key => readKnowledge key rows,
      fun source member key => join_many_on_refines sources keys rows ok covered source member key⟩
  · rintro ⟨upper,common⟩
    cases h : joinManyOn sources keys with
    | ok rows => exact ⟨rows,rfl⟩
    | error err =>
      rcases err with ⟨key,x,y⟩
      exact False.elim (join_many_on_no_common_refinement sources keys key x y h upper common)

private def boolProjection (p : Option Nat × Option Nat) (key : Bool) : Option Nat :=
  if key then p.2 else p.1

private def partialRefines (a b : Option Nat) : Bool :=
  match a with | none => true | some x => b == some x

private def pairRefines (a b : Option Nat × Option Nat) : Bool :=
  partialRefines a.1 b.1 && partialRefines a.2 b.2

private def pairCovered (keys : List Bool) (p : Option Nat × Option Nat) : Bool :=
  (p.1.isNone || keys.contains false) && (p.2.isNone || keys.contains true)

private def coveredJoinCheck (pairs : List (Option Nat × Option Nat)) (keys : List Bool) : Bool :=
  if pairs.all (pairCovered keys) then
    let common := fun upper => pairs.all (fun p => pairRefines p upper)
    match joinManyOn (pairs.map boolProjection) keys with
    | .error _ => !(projectionPairs.any common)
    | .ok rows =>
      let result := (readKnowledge false rows,readKnowledge true rows)
      common result && projectionPairs.all (fun upper =>
        !common upper || pairRefines result upper)
  else true

/- Finite two-key model with nine possible upper bounds. Only covered
inventories enter the global-success test. -/
#guard projectionPairs.all (fun a => projectionPairs.all (fun b =>
  projectionPairs.all (fun c =>
    [[],[false],[true],[false,true],[true,false],[false,false],[false,true,false]].all
      (coveredJoinCheck [a,b,c]))))

/- Omitting a conflicting known key can produce a scoped success. -/
#guard match joinManyOn ([ (none,some 0),(none,some 1) ].map boolProjection) [false] with
  | .ok rows => rows == [(false,none)]
  | .error _ => false

/-- An executable view of the three stores; history/provenance is not part
of this value and must stay separately available to establish trust. -/
structure KnowledgeState (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  free : V → Option E
  domains : Domains E D
  model : Atom E R F → Option Bool

structure KnowledgeInventory (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  free : List V
  domains : List (D × List E)
  atoms : List (Atom E R F)

def KnowledgeInventory.covers {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (keys : KnowledgeInventory E V R F D) (state : KnowledgeState E V R F D) : Prop :=
  Covers keys.free state.free ∧ Covers keys.domains (fun k => state.domains k.1 k.2) ∧
    Covers keys.atoms state.model

inductive KnowledgeConflict (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  | free (key : V)
  | domain (key : D × List E)
  | atom (key : Atom E R F)

private def stateFromRows {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (free : List (V × Option E)) (domains : List ((D × List E) × Option (List E)))
    (atoms : List (Atom E R F × Option Bool)) : KnowledgeState E V R F D :=
  ⟨fun key => readKnowledge key free,fun key args => readKnowledge (key,args) domains,
    fun atom => readKnowledge atom atoms⟩

/-- Global merge requires explicit coverage evidence for both input states.
A conflict reports the relevant full key including the kind of store.
No previous history or input state is rewritten. -/
def mergeKnowledge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (left right : KnowledgeState E V R F D)
    (_leftCovered : keys.covers left) (_rightCovered : keys.covers right) :
    Except (KnowledgeConflict E V R F D) (KnowledgeState E V R F D) :=
  match joinOn left.free right.free keys.free with
  | .error key => .error (.free key)
  | .ok free =>
    match joinOn (fun k => left.domains k.1 k.2) (fun k => right.domains k.1 k.2) keys.domains with
    | .error key => .error (.domain key)
    | .ok domains =>
      match joinOn left.model right.model keys.atoms with
      | .error key => .error (.atom key)
      | .ok atoms => .ok (stateFromRows free domains atoms)

private theorem merged_rows {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (left right result : KnowledgeState E V R F D)
    (lc : keys.covers left) (rc : keys.covers right)
    (ok : mergeKnowledge keys left right lc rc = .ok result) :
    ∃ free domains atoms, joinOn left.free right.free keys.free = .ok free ∧
      joinOn (fun k => left.domains k.1 k.2) (fun k => right.domains k.1 k.2) keys.domains = .ok domains ∧
      joinOn left.model right.model keys.atoms = .ok atoms ∧ result = stateFromRows free domains atoms := by
  unfold mergeKnowledge at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact ⟨_,_,_,‹_›,‹_›,‹_›,rfl⟩

theorem merge_knowledge_refines {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (left right result : KnowledgeState E V R F D)
    (lc : keys.covers left) (rc : keys.covers right)
    (ok : mergeKnowledge keys left right lc rc = .ok result) :
    SemanticRefines left.free result.free left.domains result.domains left.model result.model ∧
    SemanticRefines right.free result.free right.domains result.domains right.model result.model := by
  obtain ⟨free,domains,atoms,hf,hd,ha,rfl⟩ := merged_rows keys left right result lc rc ok
  have f := join_on_refines left.free right.free keys.free free hf lc.1 rc.1
  have d := join_on_refines (fun k => left.domains k.1 k.2) (fun k => right.domains k.1 k.2)
    keys.domains domains hd lc.2.1 rc.2.1
  have a := join_on_refines left.model right.model keys.atoms atoms ha lc.2.2 rc.2.2
  exact ⟨⟨fun k => (f k).1,fun k args => (d (k,args)).1,fun k => (a k).1⟩,
    ⟨fun k => (f k).2,fun k args => (d (k,args)).2,fun k => (a k).2⟩⟩

theorem merge_knowledge_least {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (left right result upper : KnowledgeState E V R F D)
    (lc : keys.covers left) (rc : keys.covers right)
    (ok : mergeKnowledge keys left right lc rc = .ok result)
    (l : SemanticRefines left.free upper.free left.domains upper.domains left.model upper.model)
    (r : SemanticRefines right.free upper.free right.domains upper.domains right.model upper.model) :
    SemanticRefines result.free upper.free result.domains upper.domains result.model upper.model := by
  obtain ⟨free,domains,atoms,hf,hd,ha,rfl⟩ := merged_rows keys left right result lc rc ok
  exact ⟨join_on_least left.free right.free upper.free keys.free free hf l.free r.free,
    fun key args => join_on_least (fun (k : D × List E) => left.domains k.1 k.2) (fun k => right.domains k.1 k.2)
      (fun k => upper.domains k.1 k.2) keys.domains domains hd
      (fun k => l.domains k.1 k.2) (fun k => r.domains k.1 k.2) (key,args),
    join_on_least left.model right.model upper.model keys.atoms atoms ha l.model r.model⟩

/-- The typed conflict is an actual incompatible semantic value, not a
generic failed lookup or incomplete-coverage report. -/
theorem merge_knowledge_conflict {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (left right : KnowledgeState E V R F D)
    (lc : keys.covers left) (rc : keys.covers right) (conflict : KnowledgeConflict E V R F D)
    (refused : mergeKnowledge keys left right lc rc = .error conflict) :
    match conflict with
    | .free key => joinInfo (left.free key) (right.free key) = none
    | .domain key => joinInfo (left.domains key.1 key.2) (right.domains key.1 key.2) = none
    | .atom a => joinInfo (left.model a) (right.model a) = none := by
  unfold mergeKnowledge at refused
  split at refused
  · cases refused
    exact join_on_conflict_key _ _ _ _ ‹_›
  · split at refused
    · cases refused
      exact join_on_conflict_key (fun (k : D × List E) => left.domains k.1 k.2)
        (fun k => right.domains k.1 k.2) keys.domains _ ‹_›
    · split at refused
      · cases refused
        exact join_on_conflict_key _ _ _ _ ‹_›
      · contradiction

theorem merge_knowledge_no_common_refinement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (left right upper : KnowledgeState E V R F D)
    (lc : keys.covers left) (rc : keys.covers right) (conflict : KnowledgeConflict E V R F D)
    (refused : mergeKnowledge keys left right lc rc = .error conflict)
    (l : SemanticRefines left.free upper.free left.domains upper.domains left.model upper.model)
    (r : SemanticRefines right.free upper.free right.domains upper.domains right.model upper.model) : False := by
  have reason := merge_knowledge_conflict keys left right lc rc conflict refused
  cases conflict with
  | free key =>
    exact (join_info_no_common_refinement _ _).1 reason ⟨_,l.free key,r.free key⟩
  | domain key =>
    exact (join_info_no_common_refinement _ _).1 reason ⟨_,l.domains key.1 key.2,r.domains key.1 key.2⟩
  | atom a =>
    exact (join_info_no_common_refinement _ _).1 reason ⟨_,l.model a,r.model a⟩

theorem merge_knowledge_preserves_decisions {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (left right result : KnowledgeState E V R F D)
    (lc : keys.covers left) (rc : keys.covers right)
    (ok : mergeKnowledge keys left right lc rc = .ok result)
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) :
    InfoRefines (formula.eval bound left.free left.domains left.model)
      (formula.eval bound result.free result.domains result.model) ∧
    InfoRefines (formula.eval bound right.free right.domains right.model)
      (formula.eval bound result.free result.domains result.model) := by
  have h := merge_knowledge_refines keys left right result lc rc ok
  exact ⟨eval_refines formula bound h.1,eval_refines formula bound h.2⟩

/-- A conflict in a finite family retains the store, full key and
two incompatible known values. It is not a verdict on either source. -/
inductive KnowledgeFamilyConflict (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  | free (key : V) (left right : E)
  | domain (key : D × List E) (left right : List E)
  | atom (key : Atom E R F) (left right : Bool)

/-- Globally merge a finite family under explicit coverage of every
source. All three stores are joined once; an error returns no partial state.
History and provenance are deliberately not part of this semantic view. -/
def mergeKnowledgeFamily {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (_covered : ∀ source ∈ sources, keys.covers source) :
    Except (KnowledgeFamilyConflict E V R F D) (KnowledgeState E V R F D) :=
  match joinManyOn (sources.map (fun src => src.free)) keys.free with
  | .error (key,x,y) => .error (.free key x y)
  | .ok free =>
    match joinManyOn (sources.map (fun src (k : D × List E) => src.domains k.1 k.2)) keys.domains with
    | .error (key,x,y) => .error (.domain key x y)
    | .ok domains =>
      match joinManyOn (sources.map (fun src => src.model)) keys.atoms with
      | .error (key,x,y) => .error (.atom key x y)
      | .ok atoms => .ok (stateFromRows free domains atoms)

private theorem family_merged_rows {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (result : KnowledgeState E V R F D) (covered : ∀ source ∈ sources, keys.covers source)
    (ok : mergeKnowledgeFamily keys sources covered = .ok result) :
    ∃ free domains atoms,
      joinManyOn (sources.map (fun src => src.free)) keys.free = .ok free ∧
      joinManyOn (sources.map (fun src (k : D × List E) => src.domains k.1 k.2)) keys.domains = .ok domains ∧
      joinManyOn (sources.map (fun src => src.model)) keys.atoms = .ok atoms ∧
      result = stateFromRows free domains atoms := by
  unfold mergeKnowledgeFamily at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact ⟨_,_,_,‹_›,‹_›,‹_›,rfl⟩

theorem merge_knowledge_family_refines {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (result : KnowledgeState E V R F D) (covered : ∀ source ∈ sources, keys.covers source)
    (ok : mergeKnowledgeFamily keys sources covered = .ok result)
    (source : KnowledgeState E V R F D) (member : source ∈ sources) :
    SemanticRefines source.free result.free source.domains result.domains source.model result.model := by
  obtain ⟨free,domains,atoms,hf,hd,ha,rfl⟩ := family_merged_rows keys sources result covered ok
  have fc : ∀ p ∈ sources.map (fun src => src.free), Covers keys.free p := by
    intro p mem
    obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
    exact (covered src inside).1
  have dc : ∀ p ∈ sources.map (fun src (k : D × List E) => src.domains k.1 k.2),
      Covers keys.domains p := by
    intro p mem
    obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
    exact (covered src inside).2.1
  have ac : ∀ p ∈ sources.map (fun src => src.model), Covers keys.atoms p := by
    intro p mem
    obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
    exact (covered src inside).2.2
  exact ⟨fun key => join_many_on_refines _ _ _ hf fc _ (List.mem_map.mpr ⟨source,member,rfl⟩) key,
    fun key args => join_many_on_refines _ _ _ hd dc _ (List.mem_map.mpr ⟨source,member,rfl⟩) (key,args),
    fun atom => join_many_on_refines _ _ _ ha ac _ (List.mem_map.mpr ⟨source,member,rfl⟩) atom⟩

theorem merge_knowledge_family_least {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (result upper : KnowledgeState E V R F D) (covered : ∀ source ∈ sources, keys.covers source)
    (ok : mergeKnowledgeFamily keys sources covered = .ok result)
    (common : ∀ src ∈ sources,
      SemanticRefines src.free upper.free src.domains upper.domains src.model upper.model) :
    SemanticRefines result.free upper.free result.domains upper.domains result.model upper.model := by
  obtain ⟨free,domains,atoms,hf,hd,ha,rfl⟩ := family_merged_rows keys sources result covered ok
  exact ⟨join_many_on_least _ _ _ hf _ (by
      intro p mem key
      obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
      exact (common src inside).free key),
    fun key args => join_many_on_least _ _ _ hd (fun (k : D × List E) => upper.domains k.1 k.2) (by
      intro p mem k
      obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
      exact (common src inside).domains k.1 k.2) (key,args),
    join_many_on_least _ _ _ ha _ (by
      intro p mem atom
      obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
      exact (common src inside).model atom)⟩

theorem merge_knowledge_family_conflict {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (covered : ∀ source ∈ sources, keys.covers source)
    (conflict : KnowledgeFamilyConflict E V R F D)
    (refused : mergeKnowledgeFamily keys sources covered = .error conflict) :
    match conflict with
    | .free key x y => joinManyOn (sources.map (fun src => src.free)) keys.free = .error (key,x,y)
    | .domain key x y =>
      joinManyOn (sources.map (fun src (k : D × List E) => src.domains k.1 k.2)) keys.domains = .error (key,x,y)
    | .atom key x y => joinManyOn (sources.map (fun src => src.model)) keys.atoms = .error (key,x,y) := by
  cases hf : joinManyOn (sources.map (fun src => src.free)) keys.free with
  | error err =>
    rcases err with ⟨key,x,y⟩
    simp [mergeKnowledgeFamily,hf] at refused
    subst conflict
    rfl
  | ok free =>
    cases hd : joinManyOn
      (sources.map (fun src (k : D × List E) => src.domains k.1 k.2)) keys.domains with
    | error err =>
      rcases err with ⟨key,x,y⟩
      simp [mergeKnowledgeFamily,hf,hd] at refused
      subst conflict
      rfl
    | ok domains =>
      cases ha : joinManyOn (sources.map (fun src => src.model)) keys.atoms with
      | error err =>
        rcases err with ⟨key,x,y⟩
        simp [mergeKnowledgeFamily,hf,hd,ha] at refused
        subst conflict
        rfl
      | ok atoms => simp [mergeKnowledgeFamily,hf,hd,ha] at refused

theorem merge_knowledge_family_no_common_refinement
    {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (covered : ∀ source ∈ sources, keys.covers source)
    (conflict : KnowledgeFamilyConflict E V R F D)
    (refused : mergeKnowledgeFamily keys sources covered = .error conflict)
    (upper : KnowledgeState E V R F D)
    (common : ∀ src ∈ sources,
      SemanticRefines src.free upper.free src.domains upper.domains src.model upper.model) : False := by
  have reason := merge_knowledge_family_conflict keys sources covered conflict refused
  cases conflict with
  | free key x y =>
    exact join_many_on_no_common_refinement _ _ _ _ _ reason upper.free (by
      intro p mem k
      obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
      exact (common src inside).free k)
  | domain key x y =>
    exact join_many_on_no_common_refinement _ _ _ _ _ reason
      (fun (k : D × List E) => upper.domains k.1 k.2) (by
      intro p mem k
      obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
      exact (common src inside).domains k.1 k.2)
  | atom key x y =>
    exact join_many_on_no_common_refinement _ _ _ _ _ reason upper.model (by
      intro p mem k
      obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mem
      exact (common src inside).model k)

theorem merge_knowledge_family_exists
    {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (covered : ∀ source ∈ sources, keys.covers source) :
    (∃ result, mergeKnowledgeFamily keys sources covered = .ok result) ↔
      ∃ upper : KnowledgeState E V R F D, ∀ src ∈ sources,
        SemanticRefines src.free upper.free src.domains upper.domains src.model upper.model := by
  constructor
  · rintro ⟨result,ok⟩
    exact ⟨result,merge_knowledge_family_refines keys sources result covered ok⟩
  · rintro ⟨upper,common⟩
    cases h : mergeKnowledgeFamily keys sources covered with
    | ok result => exact ⟨result,rfl⟩
    | error conflict =>
      exact False.elim (merge_knowledge_family_no_common_refinement keys sources covered conflict h upper common)

theorem merge_knowledge_family_preserves_decisions
    {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (result : KnowledgeState E V R F D) (covered : ∀ source ∈ sources, keys.covers source)
    (ok : mergeKnowledgeFamily keys sources covered = .ok result)
    (source : KnowledgeState E V R F D) (member : source ∈ sources)
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) :
    InfoRefines (formula.eval bound source.free source.domains source.model)
      (formula.eval bound result.free result.domains result.model) :=
  eval_refines formula bound (merge_knowledge_family_refines keys sources result covered ok source member)

private abbrev FamilyConfig := Option Nat × Option (List Nat) × Option Bool

private def familyTestAtom : Atom Nat Unit Unit := ⟨⟨(),0⟩,[],(),rfl⟩
private def otherTestAtom : Atom Nat Unit Unit := ⟨⟨(),1⟩,[0],(),rfl⟩

private def familyTestInventory : KnowledgeInventory Nat Unit Unit Unit Unit :=
  ⟨[()],[((),[])],[familyTestAtom]⟩

private def familyTestState (c : FamilyConfig) : KnowledgeState Nat Unit Unit Unit Unit :=
  ⟨fun _ => c.1,fun _ args => if args = [] then c.2.1 else none,
    fun atom => if atom = familyTestAtom then c.2.2 else none⟩

private theorem family_test_state_covered (c : FamilyConfig) :
    familyTestInventory.covers (familyTestState c) := by
  refine ⟨?_,?_,?_⟩
  · intro key _
    cases key
    simp [familyTestInventory]
  · intro key known
    rcases key with ⟨domain,args⟩
    cases domain
    by_cases h : args = []
    · simp [familyTestInventory,h]
    · exact False.elim (known (by simp [familyTestState,h]))
  · intro key known
    by_cases h : key = familyTestAtom
    · simp [familyTestInventory,h]
    · exact False.elim (known (by simp [familyTestState,h]))

private theorem family_test_covered (cs : List FamilyConfig) :
    ∀ src ∈ cs.map familyTestState, familyTestInventory.covers src := by
  intro src mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  exact family_test_state_covered c

private def familyValueReference {A : Type u} [BEq A] (values : List (Option A)) :
    Except (A × A) (Option A) :=
  match values.filterMap id with
  | [] => .ok none
  | first::rest =>
    match rest.find? (· != first) with
    | none => .ok (some first)
    | some other => .error (first,other)

private def familyCheck (cs : List FamilyConfig) : Bool :=
  let got := mergeKnowledgeFamily familyTestInventory (cs.map familyTestState) (family_test_covered cs)
  match familyValueReference (cs.map (·.1)) with
  | .error (x,y) =>
    match got with | .error (.free _ a b) => a == x && b == y | _ => false
  | .ok free =>
    match familyValueReference (cs.map (·.2.1)) with
    | .error (x,y) =>
      match got with | .error (.domain k a b) => k == ((),[]) && a == x && b == y | _ => false
    | .ok domain =>
      match familyValueReference (cs.map (·.2.2)) with
      | .error (x,y) =>
        match got with
        | .error (.atom k a b) => decide (k = familyTestAtom) && a == x && b == y
        | _ => false
      | .ok value =>
        match got with
        | .ok state =>
          state.free () == free && state.domains () [] == domain &&
          state.model familyTestAtom == value && state.domains () [0] == none &&
          state.model otherTestAtom == none
        | .error _ => false

private def familyConfigs : List FamilyConfig :=
  [none,some 0,some 1].flatMap (fun free =>
    [none,some [],some [0]].flatMap (fun domain =>
      [none,some false,some true].map (fun atom => (free,domain,atom))))

/- Exercise typed conflict priority and all three semantic stores.
Known empty domains and known false atoms differ from unknown. -/
#guard familyConfigs.all (fun a => familyConfigs.all (fun b =>
  familyConfigs.all (fun c => familyCheck [a,b,c])))
#guard familyCheck []

/-- Read a semantic projection directly from the original source list.
This avoids allocating a list of closures before the first conflict is known. -/
def joinProjectedAtFrom {S : Type v} {K : Type k} {A : Type u} [DecidableEq A]
    (project : S → K → Option A) (current : Option A) (key : K) :
    List S → Except (A × A) (Option A)
  | [] => .ok current
  | source::tail =>
    match project source key with
    | none => joinProjectedAtFrom project current key tail
    | some value =>
      match current with
      | none => joinProjectedAtFrom project (some value) key tail
      | some known =>
        if known = value then joinProjectedAtFrom project current key tail
        else .error (known,value)

theorem join_projected_at_from_eq {S : Type v} {K : Type k} {A : Type u} [DecidableEq A]
    (project : S → K → Option A) (current : Option A) (key : K) (sources : List S) :
    joinProjectedAtFrom project current key sources =
      joinSourcesAtFrom current key (sources.map project) := by
  induction sources generalizing current with
  | nil => rfl
  | cons source tail ih =>
    cases h : project source key with
    | none => simpa [joinProjectedAtFrom,joinSourcesAtFrom,h] using ih current
    | some y =>
      cases current with
      | none => simpa [joinProjectedAtFrom,joinSourcesAtFrom,h] using ih (some y)
      | some x =>
        by_cases same : x = y
        · simpa [joinProjectedAtFrom,joinSourcesAtFrom,h,same] using ih (some x)
        · simp [joinProjectedAtFrom,joinSourcesAtFrom,h,same]

/-- Retain the supplied key order and first conflicting values exactly,
without constructing a projected source list for each store. -/
def joinProjectedManyOn {S : Type v} {K : Type k} {A : Type u} [DecidableEq A]
    (project : S → K → Option A) (sources : List S) :
    List K → Except (K × A × A) (List (K × Option A))
  | [] => .ok []
  | key::rest =>
    match joinProjectedAtFrom project none key sources with
    | .error (x,y) => .error (key,x,y)
    | .ok value => (joinProjectedManyOn project sources rest).map (fun rows => (key,value)::rows)

theorem join_projected_many_on_eq {S : Type v} {K : Type k} {A : Type u} [DecidableEq A]
    (project : S → K → Option A) (sources : List S) (keys : List K) :
    joinProjectedManyOn project sources keys = joinManyOn (sources.map project) keys := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    simp only [joinProjectedManyOn,joinManyOn,joinSourcesAt,join_projected_at_from_eq,ih]

/-- Direct family merge. The same coverage premise and exact result
apply, including the selected store, key and ordered conflict pair. -/
def mergeKnowledgeFamilyDirect {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (_covered : ∀ source ∈ sources, keys.covers source) :
    Except (KnowledgeFamilyConflict E V R F D) (KnowledgeState E V R F D) :=
  match joinProjectedManyOn (fun src => src.free) sources keys.free with
  | .error (key,x,y) => .error (.free key x y)
  | .ok free =>
    match joinProjectedManyOn (fun src (k : D × List E) => src.domains k.1 k.2) sources keys.domains with
    | .error (key,x,y) => .error (.domain key x y)
    | .ok domains =>
      match joinProjectedManyOn (fun src => src.model) sources keys.atoms with
      | .error (key,x,y) => .error (.atom key x y)
      | .ok atoms => .ok (stateFromRows free domains atoms)

theorem merge_knowledge_family_direct_eq {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (keys : KnowledgeInventory E V R F D) (sources : List (KnowledgeState E V R F D))
    (covered : ∀ source ∈ sources, keys.covers source) :
    mergeKnowledgeFamilyDirect keys sources covered = mergeKnowledgeFamily keys sources covered := by
  simp only [mergeKnowledgeFamilyDirect,mergeKnowledgeFamily,join_projected_many_on_eq]

/- Independent previously checked reference, identical inventory and
values. Vary order and duplicates in the direct projected scan. -/
#guard projectionPairs.all (fun a => projectionPairs.all (fun b =>
  projectionPairs.all (fun c =>
    let sources := [a,b,c]
    [[],[0],[1],[0,1],[1,0],[0,0],[0,1,0]].all (fun keys =>
      manyEq (joinProjectedManyOn pairProjection sources keys)
        (manyReference (sources.map pairProjection) keys)))))

#guard manyEq (joinProjectedManyOn pairProjection ([] : List (Option Nat × Option Nat)) [0,1])
  (.ok [(0,none),(1,none)])

private def familyDirectCheck (cs : List FamilyConfig) : Bool :=
  let got := mergeKnowledgeFamilyDirect familyTestInventory (cs.map familyTestState) (family_test_covered cs)
  match familyValueReference (cs.map (·.1)) with
  | .error (x,y) =>
    match got with | .error (.free _ a b) => a == x && b == y | _ => false
  | .ok free =>
    match familyValueReference (cs.map (·.2.1)) with
    | .error (x,y) =>
      match got with | .error (.domain k a b) => k == ((),[]) && a == x && b == y | _ => false
    | .ok domain =>
      match familyValueReference (cs.map (·.2.2)) with
      | .error (x,y) =>
        match got with
        | .error (.atom k a b) => decide (k = familyTestAtom) && a == x && b == y
        | _ => false
      | .ok value =>
        match got with
        | .ok state =>
          state.free () == free && state.domains () [] == domain &&
          state.model familyTestAtom == value && state.domains () [0] == none &&
          state.model otherTestAtom == none
        | .error _ => false

#guard familyConfigs.all (fun a => familyConfigs.all (fun b =>
  familyConfigs.all (fun c => familyDirectCheck [a,b,c])))
#guard familyDirectCheck []

end Laiu.OriginQuantification.Dependent
