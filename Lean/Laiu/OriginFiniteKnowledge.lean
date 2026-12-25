import Laiu.OriginKnowledgeJoin

/-! ORIGIN-36: finite known-only semantic records with certified unique
keys. Untrusted record lists are checked at the boundary; coverage then
follows from the representation, not an externally asserted key inventory.
This is not an immutable observation history (absence here is unknown). -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k

def readFact {K : Type k} {A : Type u} [DecidableEq K]
    (key : K) : List (K × A) → Option A
  | [] => none
  | (other,value)::rest => if key = other then some value else readFact key rest

theorem read_fact_member {K : Type k} {A : Type u} [DecidableEq K]
    (rows : List (K × A)) (key : K) (value : A)
    (known : readFact key rows = some value) : (key,value) ∈ rows := by
  induction rows with
  | nil => simp [readFact] at known
  | cons row rest ih =>
    rcases row with ⟨other,answer⟩
    by_cases same : key = other
    · subst other
      simp [readFact] at known
      subst answer
      exact List.mem_cons_self ..
    · simp [readFact,same] at known
      exact List.mem_cons_of_mem _ (ih known)

private theorem read_fact_absence {K : Type k} {A : Type u} [DecidableEq K]
    (rows : List (K × A)) (key : K) (absent : readFact key rows = none) :
    ∀ row ∈ rows, key ≠ row.1 := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    rcases row with ⟨other,value⟩
    by_cases same : key = other
    · simp [readFact,same] at absent
    · simp [readFact,same] at absent
      intro entry mem
      rcases List.mem_cons.mp mem with eq | inside
      · subst entry
        exact same
      · exact ih absent entry inside

theorem read_fact_unique_member {K : Type k} {A : Type u} [DecidableEq K]
    (rows : List (K × A)) (unique : rows.Pairwise (fun a b => a.1 ≠ b.1))
    (key : K) (value : A) (mem : (key,value) ∈ rows) :
    readFact key rows = some value := by
  induction rows with
  | nil => simp at mem
  | cons row rest ih =>
    rcases row with ⟨other,answer⟩
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq
      simp [readFact]
    · have diff : key ≠ other := Ne.symm (head (key,value) inside)
      simp [readFact,diff,ih tail inside]

structure CheckedFacts (K : Type k) (A : Type u) where
  rows : List (K × A)
  unique : rows.Pairwise (fun a b => a.1 ≠ b.1)

def CheckedFacts.empty {K : Type k} {A : Type u} : CheckedFacts K A := ⟨[],.nil⟩

def CheckedFacts.read {K : Type k} {A : Type u} [DecidableEq K]
    (facts : CheckedFacts K A) (key : K) : Option A :=
  readFact key facts.rows

theorem checked_facts_read_iff {K : Type k} {A : Type u} [DecidableEq K]
    (facts : CheckedFacts K A) (key : K) (value : A) :
    facts.read key = some value ↔ (key,value) ∈ facts.rows :=
  ⟨read_fact_member facts.rows key value,
   read_fact_unique_member facts.rows facts.unique key value⟩

/-- Prepend only a genuinely new key; equal duplicates do no work on the
record list. A different known value is a refusal, never an overwrite. -/
def CheckedFacts.insert {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (entry : K × A) : Except K (CheckedFacts K A) :=
  match found : facts.read entry.1 with
  | none => .ok ⟨entry::facts.rows,
      List.pairwise_cons.mpr ⟨read_fact_absence facts.rows entry.1 found,facts.unique⟩⟩
  | some value => if value = entry.2 then .ok facts else .error entry.1

theorem insert_fact_members {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (entry : K × A) (result : CheckedFacts K A)
    (ok : facts.insert entry = .ok result) (row : K × A) :
    row ∈ result.rows ↔ row = entry ∨ row ∈ facts.rows := by
  unfold CheckedFacts.insert at ok
  split at ok
  · cases ok
    exact List.mem_cons
  · rename_i value found
    split at ok
    · rename_i same
      cases ok
      have inside := (checked_facts_read_iff facts entry.1 value).1 found
      rw [same] at inside
      have mem : entry ∈ facts.rows := by simpa using inside
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact mem
        · exact h
    · contradiction

theorem insert_known_fact_noop {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (entry : K × A) (known : entry ∈ facts.rows) :
    facts.insert entry = .ok facts := by
  have found := (checked_facts_read_iff facts entry.1 entry.2).2 (by simpa using known)
  unfold CheckedFacts.insert
  split <;> simp_all

theorem insert_fact_conflict {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (entry : K × A) (key : K)
    (refused : facts.insert entry = .error key) :
    key = entry.1 ∧ ∃ old, (key,old) ∈ facts.rows ∧ old ≠ entry.2 := by
  unfold CheckedFacts.insert at refused
  split at refused
  · contradiction
  · rename_i value found
    split at refused
    · contradiction
    · rename_i differ
      cases refused
      exact ⟨rfl,value,(checked_facts_read_iff facts entry.1 value).1 found,differ⟩

/-- The extension stops at the first incompatible supplied record. It is
pure: even after accepting a prefix, a refusal returns no partial state. -/
def CheckedFacts.ingest {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) : List (K × A) → Except K (CheckedFacts K A)
  | [] => .ok facts
  | entry::rest =>
    match facts.insert entry with
    | .error key => .error key
    | .ok updated => updated.ingest rest

theorem ingest_fact_members {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts result : CheckedFacts K A) (records : List (K × A))
    (ok : facts.ingest records = .ok result) (row : K × A) :
    row ∈ result.rows ↔ row ∈ facts.rows ∨ row ∈ records := by
  induction records generalizing facts result with
  | nil =>
    simp [CheckedFacts.ingest] at ok
    subst result
    simp
  | cons entry rest ih =>
    cases h : facts.insert entry with
    | error err => simp [CheckedFacts.ingest,h] at ok
    | ok middle =>
      simp only [CheckedFacts.ingest,h] at ok
      rw [ih middle result ok,insert_fact_members facts entry middle h,List.mem_cons]
      simp only [or_assoc,or_left_comm,or_comm]

theorem ingest_known_facts_noop {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (records : List (K × A))
    (known : ∀ row ∈ records, row ∈ facts.rows) : facts.ingest records = .ok facts := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    rw [CheckedFacts.ingest,insert_known_fact_noop facts entry (known entry (List.mem_cons_self ..))]
    exact ih (fun row mem => known row (List.mem_cons_of_mem _ mem))

theorem ingest_fact_conflict {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (records : List (K × A)) (key : K)
    (refused : facts.ingest records = .error key) :
    ∃ a b, a ≠ b ∧ (key,a) ∈ facts.rows ++ records ∧ (key,b) ∈ facts.rows ++ records := by
  induction records generalizing facts with
  | nil => simp [CheckedFacts.ingest] at refused
  | cons entry rest ih =>
    cases h : facts.insert entry with
    | error failed =>
      simp [CheckedFacts.ingest,h] at refused
      subst failed
      obtain ⟨same,old,mem,differ⟩ := insert_fact_conflict facts entry key h
      subst key
      exact ⟨old,entry.2,differ,List.mem_append.mpr (Or.inl mem),
        List.mem_append.mpr (Or.inr (by simp))⟩
    | ok middle =>
      simp only [CheckedFacts.ingest,h] at refused
      obtain ⟨a,b,differ,ha,hb⟩ := ih middle refused
      have move : ∀ row ∈ middle.rows ++ rest, row ∈ facts.rows ++ entry::rest := by
        intro row mem
        rw [List.mem_append] at mem ⊢
        rcases mem with inside | tail
        · rcases (insert_fact_members facts entry middle h row).1 inside with eq | old
          · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
          · exact Or.inl old
        · exact Or.inr (List.mem_cons_of_mem _ tail)
      exact ⟨a,b,differ,move _ ha,move _ hb⟩

def CheckedFacts.fromRecords {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (records : List (K × A)) : Except K (CheckedFacts K A) :=
  (CheckedFacts.empty : CheckedFacts K A).ingest records

theorem from_records_exact {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (records : List (K × A)) (result : CheckedFacts K A)
    (ok : CheckedFacts.fromRecords records = .ok result) (key : K) (value : A) :
    result.read key = some value ↔ (key,value) ∈ records := by
  rw [checked_facts_read_iff]
  simpa [CheckedFacts.empty] using ingest_fact_members CheckedFacts.empty result records ok (key,value)

theorem from_records_conflict {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (records : List (K × A)) (key : K) (refused : CheckedFacts.fromRecords records = .error key) :
    ∃ a b, a ≠ b ∧ (key,a) ∈ records ∧ (key,b) ∈ records := by
  simpa [CheckedFacts.empty] using ingest_fact_conflict CheckedFacts.empty records key refused

theorem from_records_no_conflicts {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (records : List (K × A)) :
    (∃ result, CheckedFacts.fromRecords records = .ok result) ↔
      ∀ key a b, (key,a) ∈ records → (key,b) ∈ records → a = b := by
  constructor
  · rintro ⟨result,accepted⟩ key a b ha hb
    have first := (from_records_exact records result accepted key a).2 ha
    have second := (from_records_exact records result accepted key b).2 hb
    exact Option.some.inj (first.symm.trans second)
  · intro consistent
    cases found : CheckedFacts.fromRecords records with
    | ok result => exact ⟨result,rfl⟩
    | error key =>
      obtain ⟨a,b,differ,ha,hb⟩ := from_records_conflict records key found
      exact False.elim (differ (consistent key a b ha hb))

theorem facts_cover {K : Type k} {A : Type u} [DecidableEq K]
    (facts : CheckedFacts K A) : Covers (facts.rows.map Prod.fst) facts.read := by
  intro key known
  cases h : facts.read key with
  | none => exact False.elim (known h)
  | some value =>
    exact List.mem_map.mpr ⟨(key,value),(checked_facts_read_iff facts key value).1 h,rfl⟩

/-- Both inputs are already checked; the left table is not revalidated.
Only records in the right table are visited by the ingest operation. -/
def CheckedFacts.merge {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right : CheckedFacts K A) : Except K (CheckedFacts K A) :=
  left.ingest right.rows

theorem merge_facts_idempotent {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) : facts.merge facts = .ok facts :=
  ingest_known_facts_noop facts facts.rows (fun _ mem => mem)

theorem merge_facts_exact {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right result : CheckedFacts K A) (ok : left.merge right = .ok result)
    (key : K) (value : A) :
    result.read key = some value ↔ left.read key = some value ∨ right.read key = some value := by
  simp only [checked_facts_read_iff]
  exact ingest_fact_members left result right.rows ok (key,value)

theorem merge_facts_join {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right result : CheckedFacts K A) (ok : left.merge right = .ok result) (key : K) :
    joinInfo (left.read key) (right.read key) = some (result.read key) := by
  cases l : left.read key with
  | none =>
    cases r : right.read key with
    | none =>
      cases out : result.read key with
      | none => simp [joinInfo]
      | some value =>
        rcases (merge_facts_exact left right result ok key value).1 out with h | h <;> simp_all
    | some value =>
      have out := (merge_facts_exact left right result ok key value).2 (Or.inr r)
      simp [joinInfo,out]
  | some value =>
    have out := (merge_facts_exact left right result ok key value).2 (Or.inl l)
    cases r : right.read key with
    | none => simp [joinInfo,out]
    | some other =>
      have equal := (merge_facts_exact left right result ok key other).2 (Or.inr r)
      rw [out] at equal
      cases equal
      simp [joinInfo,out]

theorem merge_facts_conflict {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right : CheckedFacts K A) (key : K) (refused : left.merge right = .error key) :
    joinInfo (left.read key) (right.read key) = none := by
  obtain ⟨a,b,differ,ha,hb⟩ := ingest_fact_conflict left right.rows key refused
  rcases List.mem_append.mp ha with la | ra <;> rcases List.mem_append.mp hb with lb | rb
  · have same := ((checked_facts_read_iff left key a).2 la).symm.trans
      ((checked_facts_read_iff left key b).2 lb)
    exact False.elim (differ (Option.some.inj same))
  · exact (join_info_conflict _ _).2 ⟨a,b,(checked_facts_read_iff left key a).2 la,
      (checked_facts_read_iff right key b).2 rb,differ⟩
  · exact (join_info_conflict _ _).2 ⟨b,a,(checked_facts_read_iff left key b).2 lb,
      (checked_facts_read_iff right key a).2 ra,Ne.symm differ⟩
  · have same := ((checked_facts_read_iff right key a).2 ra).symm.trans
      ((checked_facts_read_iff right key b).2 rb)
    exact False.elim (differ (Option.some.inj same))

/-- A finite data boundary for the semantic state, containing only known
facts, never substituting an observation history for a partial function. -/
structure FiniteKnowledge (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  free : CheckedFacts V E
  domains : CheckedFacts (D × List E) (List E)
  atoms : CheckedFacts (Atom E R F) Bool

def FiniteKnowledge.empty {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} :
    FiniteKnowledge E V R F D := ⟨CheckedFacts.empty,CheckedFacts.empty,CheckedFacts.empty⟩

def FiniteKnowledge.state {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (facts : FiniteKnowledge E V R F D) : KnowledgeState E V R F D :=
  ⟨facts.free.read,fun key args => facts.domains.read (key,args),facts.atoms.read⟩

def FiniteKnowledge.inventory {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (facts : FiniteKnowledge E V R F D) : KnowledgeInventory E V R F D :=
  ⟨facts.free.rows.map Prod.fst,facts.domains.rows.map Prod.fst,facts.atoms.rows.map Prod.fst⟩

theorem finite_knowledge_covered {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (facts : FiniteKnowledge E V R F D) : facts.inventory.covers facts.state :=
  ⟨facts_cover facts.free,facts_cover facts.domains,facts_cover facts.atoms⟩

/-- Import external known records with typed conflict reporting, or extend an
already checked finite state. No external coverage proof is required. -/
def FiniteKnowledge.ingest {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (facts : FiniteKnowledge E V R F D) (free : List (V × E))
    (domains : List ((D × List E) × List E)) (atoms : List (Atom E R F × Bool)) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  match facts.free.ingest free with
  | .error key => .error (.free key)
  | .ok f =>
    match facts.domains.ingest domains with
    | .error key => .error (.domain key)
    | .ok d =>
      match facts.atoms.ingest atoms with
      | .error key => .error (.atom key)
      | .ok a => .ok ⟨f,d,a⟩

def FiniteKnowledge.fromRecords {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (free : List (V × E)) (domains : List ((D × List E) × List E)) (atoms : List (Atom E R F × Bool)) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  FiniteKnowledge.empty.ingest free domains atoms

def FiniteKnowledge.merge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  left.ingest right.free.rows right.domains.rows right.atoms.rows

private theorem finite_ingest_components {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (facts result : FiniteKnowledge E V R F D) (free : List (V × E))
    (domains : List ((D × List E) × List E)) (atoms : List (Atom E R F × Bool))
    (ok : facts.ingest free domains atoms = .ok result) :
    facts.free.ingest free = .ok result.free ∧ facts.domains.ingest domains = .ok result.domains ∧
      facts.atoms.ingest atoms = .ok result.atoms := by
  unfold FiniteKnowledge.ingest at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact ⟨‹_›,‹_›,‹_›⟩

/-- The imported records are exactly represented. Equal duplicates do not
multiply semantic keys, and no known value is introduced or silently lost. -/
theorem finite_records_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (free : List (V × E)) (domains : List ((D × List E) × List E)) (atoms : List (Atom E R F × Bool))
    (result : FiniteKnowledge E V R F D)
    (ok : FiniteKnowledge.fromRecords free domains atoms = .ok result) :
    (∀ key value, result.state.free key = some value ↔ (key,value) ∈ free) ∧
    (∀ key args value, result.state.domains key args = some value ↔ ((key,args),value) ∈ domains) ∧
    (∀ key value, result.state.model key = some value ↔ (key,value) ∈ atoms) := by
  have h := finite_ingest_components FiniteKnowledge.empty result free domains atoms ok
  exact ⟨from_records_exact free result.free h.1,
    fun key args => from_records_exact domains result.domains h.2.1 (key,args),
    from_records_exact atoms result.atoms h.2.2⟩

/-- Invalid incoming records identify an actual conflicting known pair in
the corresponding raw input, rather than inventing a missing-data error. -/
theorem finite_records_conflict {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (free : List (V × E)) (domains : List ((D × List E) × List E)) (atoms : List (Atom E R F × Bool))
    (conflict : KnowledgeConflict E V R F D)
    (refused : FiniteKnowledge.fromRecords free domains atoms = .error conflict) :
    match conflict with
    | .free key => ∃ a b, a ≠ b ∧ (key,a) ∈ free ∧ (key,b) ∈ free
    | .domain key => ∃ a b, a ≠ b ∧ (key,a) ∈ domains ∧ (key,b) ∈ domains
    | .atom key => ∃ a b, a ≠ b ∧ (key,a) ∈ atoms ∧ (key,b) ∈ atoms := by
  unfold FiniteKnowledge.fromRecords FiniteKnowledge.ingest at refused
  split at refused
  · cases refused
    exact from_records_conflict free _ ‹_›
  · split at refused
    · cases refused
      exact from_records_conflict domains _ ‹_›
    · split at refused
      · cases refused
        exact from_records_conflict atoms _ ‹_›
      · contradiction

theorem finite_merge_idempotent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (facts : FiniteKnowledge E V R F D) : facts.merge facts = .ok facts := by
  unfold FiniteKnowledge.merge FiniteKnowledge.ingest
  rw [← CheckedFacts.merge,merge_facts_idempotent]
  rw [← CheckedFacts.merge,merge_facts_idempotent]
  rw [← CheckedFacts.merge,merge_facts_idempotent]

theorem finite_merge_conflict {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) (conflict : KnowledgeConflict E V R F D)
    (refused : left.merge right = .error conflict) :
    match conflict with
    | .free key => joinInfo (left.state.free key) (right.state.free key) = none
    | .domain key => joinInfo (left.state.domains key.1 key.2) (right.state.domains key.1 key.2) = none
    | .atom key => joinInfo (left.state.model key) (right.state.model key) = none := by
  unfold FiniteKnowledge.merge FiniteKnowledge.ingest at refused
  split at refused
  · cases refused
    exact merge_facts_conflict left.free right.free _ ‹_›
  · split at refused
    · cases refused
      exact merge_facts_conflict left.domains right.domains _ ‹_›
    · split at refused
      · cases refused
        exact merge_facts_conflict left.atoms right.atoms _ ‹_›
      · contradiction

theorem finite_merge_refines {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right result : FiniteKnowledge E V R F D) (ok : left.merge right = .ok result) :
    SemanticRefines left.state.free result.state.free left.state.domains result.state.domains
        left.state.model result.state.model ∧
      SemanticRefines right.state.free result.state.free right.state.domains result.state.domains
        right.state.model result.state.model := by
  have h := finite_ingest_components left result right.free.rows right.domains.rows right.atoms.rows ok
  have f := fun key => join_info_refines (merge_facts_join left.free right.free result.free h.1 key)
  have d := fun key => join_info_refines (merge_facts_join left.domains right.domains result.domains h.2.1 key)
  have a := fun key => join_info_refines (merge_facts_join left.atoms right.atoms result.atoms h.2.2 key)
  exact ⟨⟨fun key => (f key).1,fun key args => (d (key,args)).1,fun key => (a key).1⟩,
    ⟨fun key => (f key).2,fun key args => (d (key,args)).2,fun key => (a key).2⟩⟩

theorem finite_merge_least {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right result : FiniteKnowledge E V R F D) (upper : KnowledgeState E V R F D)
    (ok : left.merge right = .ok result)
    (l : SemanticRefines left.state.free upper.free left.state.domains upper.domains left.state.model upper.model)
    (r : SemanticRefines right.state.free upper.free right.state.domains upper.domains right.state.model upper.model) :
    SemanticRefines result.state.free upper.free result.state.domains upper.domains result.state.model upper.model := by
  have h := finite_ingest_components left result right.free.rows right.domains.rows right.atoms.rows ok
  exact ⟨fun key => join_info_least (merge_facts_join left.free right.free result.free h.1 key)
      (l.free key) (r.free key),
    fun key args => join_info_least (merge_facts_join left.domains right.domains result.domains h.2.1 (key,args))
      (l.domains key args) (r.domains key args),
    fun key => join_info_least (merge_facts_join left.atoms right.atoms result.atoms h.2.2 key)
      (l.model key) (r.model key)⟩

theorem finite_merge_no_common_refinement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) (upper : KnowledgeState E V R F D)
    (conflict : KnowledgeConflict E V R F D) (refused : left.merge right = .error conflict)
    (l : SemanticRefines left.state.free upper.free left.state.domains upper.domains left.state.model upper.model)
    (r : SemanticRefines right.state.free upper.free right.state.domains upper.domains right.state.model upper.model) :
    False := by
  have reason := finite_merge_conflict left right conflict refused
  cases conflict with
  | free key =>
    exact (join_info_no_common_refinement _ _).1 reason ⟨_,l.free key,r.free key⟩
  | domain key =>
    exact (join_info_no_common_refinement _ _).1 reason ⟨_,l.domains key.1 key.2,r.domains key.1 key.2⟩
  | atom a =>
    exact (join_info_no_common_refinement _ _).1 reason ⟨_,l.model a,r.model a⟩

/-- Derive a complete known-key inventory of both finite views. The old
function-based merge can consequently be called without assuming coverage. -/
def FiniteKnowledge.unionInventory {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (left right : FiniteKnowledge E V R F D) : KnowledgeInventory E V R F D :=
  ⟨left.inventory.free ++ right.inventory.free,left.inventory.domains ++ right.inventory.domains,
    left.inventory.atoms ++ right.inventory.atoms⟩

theorem finite_union_covered {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) :
    (left.unionInventory right).covers left.state ∧ (left.unionInventory right).covers right.state := by
  have l := finite_knowledge_covered left
  have r := finite_knowledge_covered right
  exact ⟨⟨fun key known => List.mem_append.mpr (Or.inl (l.1 key known)),
      fun key known => List.mem_append.mpr (Or.inl (l.2.1 key known)),
      fun key known => List.mem_append.mpr (Or.inl (l.2.2 key known))⟩,
    ⟨fun key known => List.mem_append.mpr (Or.inr (r.1 key known)),
      fun key known => List.mem_append.mpr (Or.inr (r.2.1 key known)),
      fun key known => List.mem_append.mpr (Or.inr (r.2.2 key known))⟩⟩

def FiniteKnowledge.mergeView {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) :
    Except (KnowledgeConflict E V R F D) (KnowledgeState E V R F D) :=
  mergeKnowledge (left.unionInventory right) left.state right.state
    (finite_union_covered left right).1 (finite_union_covered left right).2

theorem finite_merge_acceptance_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) :
    (∃ result, left.merge right = .ok result) ↔ (∃ result, left.mergeView right = .ok result) := by
  constructor
  · rintro ⟨result,accepted⟩
    cases old : left.mergeView right with
    | ok view => exact ⟨view,rfl⟩
    | error conflict =>
      have h := finite_merge_refines left right result accepted
      exact False.elim (merge_knowledge_no_common_refinement (left.unionInventory right)
        left.state right.state result.state (finite_union_covered left right).1
        (finite_union_covered left right).2 conflict old h.1 h.2)
  · rintro ⟨result,accepted⟩
    cases current : left.merge right with
    | ok finite => exact ⟨finite,rfl⟩
    | error conflict =>
      have h := merge_knowledge_refines (left.unionInventory right) left.state right.state result
        (finite_union_covered left right).1 (finite_union_covered left right).2 accepted
      exact False.elim (finite_merge_no_common_refinement left right result conflict current h.1 h.2)

private theorem info_refines_antisymmetric {A : Type u} {a b : Option A}
    (h : InfoRefines a b) (k : InfoRefines b a) : a = b := by
  cases a with
  | some value => exact (h value rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some value => have impossible := k value rfl; contradiction

theorem finite_merge_view_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right result : FiniteKnowledge E V R F D) (view : KnowledgeState E V R F D)
    (current : left.merge right = .ok result) (old : left.mergeView right = .ok view) :
    result.state = view := by
  have l := finite_merge_refines left right result current
  have r := merge_knowledge_refines (left.unionInventory right) left.state right.state view
    (finite_union_covered left right).1 (finite_union_covered left right).2 old
  have f := finite_merge_least left right result view current r.1 r.2
  have g := merge_knowledge_least (left.unionInventory right) left.state right.state view result.state
    (finite_union_covered left right).1 (finite_union_covered left right).2 old l.1 l.2
  cases h : result.state
  rcases view with ⟨free,domains,model⟩
  rw [h] at f g
  simp only [KnowledgeState.mk.injEq]
  exact ⟨funext (fun k => info_refines_antisymmetric (f.free k) (g.free k)),
    funext (fun k => funext (fun args => info_refines_antisymmetric (f.domains k args) (g.domains k args))),
    funext (fun key => info_refines_antisymmetric (f.model key) (g.model key))⟩

theorem finite_merge_preserves_decisions {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right result : FiniteKnowledge E V R F D) (ok : left.merge right = .ok result)
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) :
    InfoRefines (formula.eval bound left.state.free left.state.domains left.state.model)
      (formula.eval bound result.state.free result.state.domains result.state.model) ∧
    InfoRefines (formula.eval bound right.state.free right.state.domains right.state.model)
      (formula.eval bound result.state.free result.state.domains result.state.model) := by
  have h := finite_merge_refines left right result ok
  exact ⟨eval_refines formula bound h.1,eval_refines formula bound h.2⟩

end Laiu.OriginQuantification.Dependent
