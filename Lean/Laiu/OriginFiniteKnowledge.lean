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

section FiniteFamilies

variable {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

/-- Merge a sequence of certified finite records without manufacturing
an external inventory or materializing a list of projections. The first
refusal follows source order, then that source's store and row order.
This is a finite state, not an observation history. -/
def FiniteKnowledge.mergeFamilyFrom (current : FiniteKnowledge E V R F D) :
    List (FiniteKnowledge E V R F D) →
      Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D)
  | [] => .ok current
  | source::rest =>
    match current.merge source with
    | .error conflict => .error conflict
    | .ok updated => updated.mergeFamilyFrom rest

def FiniteKnowledge.mergeFamily (sources : List (FiniteKnowledge E V R F D)) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  FiniteKnowledge.empty.mergeFamilyFrom sources

omit [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D] in
private theorem finite_state_refl (s : KnowledgeState E V R F D) :
    SemanticRefines s.free s.free s.domains s.domains s.model s.model :=
  ⟨fun key => info_refines_refl (s.free key),fun key args => info_refines_refl (s.domains key args),
    fun atom => info_refines_refl (s.model atom)⟩

omit [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D] in
private theorem finite_state_trans (a b c : KnowledgeState E V R F D)
    (ab : SemanticRefines a.free b.free a.domains b.domains a.model b.model)
    (bc : SemanticRefines b.free c.free b.domains c.domains b.model c.model) :
    SemanticRefines a.free c.free a.domains c.domains a.model c.model :=
  ⟨fun key => info_refines_trans (ab.free key) (bc.free key),
    fun key args => info_refines_trans (ab.domains key args) (bc.domains key args),
    fun atom => info_refines_trans (ab.model atom) (bc.model atom)⟩

private theorem finite_empty_refines (upper : KnowledgeState E V R F D) :
    let empty : FiniteKnowledge E V R F D := FiniteKnowledge.empty
    SemanticRefines empty.state.free upper.free empty.state.domains upper.domains empty.state.model upper.model := by
  constructor <;> simp [FiniteKnowledge.empty,FiniteKnowledge.state,CheckedFacts.empty,
    CheckedFacts.read,readFact,InfoRefines]

theorem finite_merge_family_from_refines
    (current result : FiniteKnowledge E V R F D) (sources : List (FiniteKnowledge E V R F D))
    (ok : current.mergeFamilyFrom sources = .ok result)
    (source : FiniteKnowledge E V R F D) (member : source ∈ current::sources) :
    SemanticRefines source.state.free result.state.free source.state.domains result.state.domains
      source.state.model result.state.model := by
  induction sources generalizing current result source with
  | nil =>
    simp [FiniteKnowledge.mergeFamilyFrom] at ok
    subst result
    simp at member
    subst source
    exact finite_state_refl _
  | cons head rest ih =>
    cases h : current.merge head with
    | error err => simp [FiniteKnowledge.mergeFamilyFrom,h] at ok
    | ok middle =>
      have tail : middle.mergeFamilyFrom rest = .ok result := by
        simpa [FiniteKnowledge.mergeFamilyFrom,h] using ok
      have step := finite_merge_refines current head middle h
      have onward : SemanticRefines middle.state.free result.state.free
          middle.state.domains result.state.domains middle.state.model result.state.model :=
        ih middle result tail middle (by simp)
      rcases List.mem_cons.mp member with eq | inside
      · subst source
        exact finite_state_trans _ _ _ step.1 onward
      · rcases List.mem_cons.mp inside with eq | remaining
        · subst source
          exact finite_state_trans _ _ _ step.2 onward
        · exact ih middle result tail source (List.mem_cons_of_mem _ remaining)

theorem finite_merge_family_from_least
    (current result : FiniteKnowledge E V R F D) (sources : List (FiniteKnowledge E V R F D))
    (ok : current.mergeFamilyFrom sources = .ok result) (upper : KnowledgeState E V R F D)
    (common : ∀ src ∈ current::sources,
      SemanticRefines src.state.free upper.free src.state.domains upper.domains src.state.model upper.model) :
    SemanticRefines result.state.free upper.free result.state.domains upper.domains result.state.model upper.model := by
  induction sources generalizing current result with
  | nil =>
    simp [FiniteKnowledge.mergeFamilyFrom] at ok
    subst result
    exact common current (by simp)
  | cons head rest ih =>
    cases h : current.merge head with
    | error err => simp [FiniteKnowledge.mergeFamilyFrom,h] at ok
    | ok middle =>
      have tail : middle.mergeFamilyFrom rest = .ok result := by
        simpa [FiniteKnowledge.mergeFamilyFrom,h] using ok
      have mid := finite_merge_least current head middle upper h
        (common current (by simp)) (common head (by simp))
      apply ih middle result tail
      intro src mem
      rcases List.mem_cons.mp mem with eq | inside
      · subst src
        exact mid
      · exact common src (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside))

theorem finite_merge_family_from_no_common_refinement
    (current : FiniteKnowledge E V R F D) (sources : List (FiniteKnowledge E V R F D))
    (conflict : KnowledgeConflict E V R F D) (refused : current.mergeFamilyFrom sources = .error conflict)
    (upper : KnowledgeState E V R F D)
    (common : ∀ src ∈ current::sources,
      SemanticRefines src.state.free upper.free src.state.domains upper.domains src.state.model upper.model) :
    False := by
  induction sources generalizing current with
  | nil => simp [FiniteKnowledge.mergeFamilyFrom] at refused
  | cons head rest ih =>
    cases h : current.merge head with
    | error err =>
      exact finite_merge_no_common_refinement current head upper err h
        (common current (by simp)) (common head (by simp))
    | ok middle =>
      have tail : middle.mergeFamilyFrom rest = .error conflict := by
        simpa [FiniteKnowledge.mergeFamilyFrom,h] using refused
      have mid := finite_merge_least current head middle upper h
        (common current (by simp)) (common head (by simp))
      apply ih middle tail
      intro src mem
      rcases List.mem_cons.mp mem with eq | inside
      · subst src
        exact mid
      · exact common src (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside))

theorem finite_merge_family_refines
    (sources : List (FiniteKnowledge E V R F D)) (result : FiniteKnowledge E V R F D)
    (ok : FiniteKnowledge.mergeFamily sources = .ok result)
    (source : FiniteKnowledge E V R F D) (member : source ∈ sources) :
    SemanticRefines source.state.free result.state.free source.state.domains result.state.domains
      source.state.model result.state.model :=
  finite_merge_family_from_refines FiniteKnowledge.empty result sources ok source
    (List.mem_cons_of_mem _ member)

theorem finite_merge_family_least
    (sources : List (FiniteKnowledge E V R F D)) (result : FiniteKnowledge E V R F D)
    (ok : FiniteKnowledge.mergeFamily sources = .ok result) (upper : KnowledgeState E V R F D)
    (common : ∀ src ∈ sources,
      SemanticRefines src.state.free upper.free src.state.domains upper.domains src.state.model upper.model) :
    SemanticRefines result.state.free upper.free result.state.domains upper.domains result.state.model upper.model := by
  apply finite_merge_family_from_least FiniteKnowledge.empty result sources ok upper
  intro src mem
  rcases List.mem_cons.mp mem with eq | inside
  · subst src
    exact finite_empty_refines upper
  · exact common src inside

theorem finite_merge_family_no_common_refinement
    (sources : List (FiniteKnowledge E V R F D)) (conflict : KnowledgeConflict E V R F D)
    (refused : FiniteKnowledge.mergeFamily sources = .error conflict)
    (upper : KnowledgeState E V R F D)
    (common : ∀ src ∈ sources,
      SemanticRefines src.state.free upper.free src.state.domains upper.domains src.state.model upper.model) :
    False := by
  apply finite_merge_family_from_no_common_refinement FiniteKnowledge.empty sources conflict refused upper
  intro src mem
  rcases List.mem_cons.mp mem with eq | inside
  · subst src
    exact finite_empty_refines upper
  · exact common src inside

theorem finite_merge_family_exists (sources : List (FiniteKnowledge E V R F D)) :
    (∃ result, FiniteKnowledge.mergeFamily sources = .ok result) ↔
      ∃ upper : KnowledgeState E V R F D, ∀ src ∈ sources,
        SemanticRefines src.state.free upper.free src.state.domains upper.domains src.state.model upper.model := by
  constructor
  · rintro ⟨result,ok⟩
    exact ⟨result.state,finite_merge_family_refines sources result ok⟩
  · rintro ⟨upper,common⟩
    cases h : FiniteKnowledge.mergeFamily sources with
    | ok result => exact ⟨result,rfl⟩
    | error conflict =>
      exact False.elim (finite_merge_family_no_common_refinement sources conflict h upper common)

theorem finite_merge_family_preserves_decisions
    (sources : List (FiniteKnowledge E V R F D)) (result : FiniteKnowledge E V R F D)
    (ok : FiniteKnowledge.mergeFamily sources = .ok result)
    (source : FiniteKnowledge E V R F D) (member : source ∈ sources)
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) :
    InfoRefines (formula.eval bound source.state.free source.state.domains source.state.model)
      (formula.eval bound result.state.free result.state.domains result.state.model) :=
  eval_refines formula bound (finite_merge_family_refines sources result ok source member)

/-- Derive an inventory directly from certified finite sources.
Duplicate keys here are harmless; each known key has a supporting record. -/
def FiniteKnowledge.familyInventory (sources : List (FiniteKnowledge E V R F D)) :
    KnowledgeInventory E V R F D :=
  ⟨sources.flatMap (fun src => src.inventory.free),
    sources.flatMap (fun src => src.inventory.domains),
    sources.flatMap (fun src => src.inventory.atoms)⟩

theorem finite_family_inventory_covered (sources : List (FiniteKnowledge E V R F D))
    (source : KnowledgeState E V R F D) (member : source ∈ sources.map FiniteKnowledge.state) :
    (FiniteKnowledge.familyInventory sources).covers source := by
  obtain ⟨src,inside,rfl⟩ := List.mem_map.mp member
  have cov := finite_knowledge_covered src
  exact ⟨fun key known => List.mem_flatMap.mpr ⟨src,inside,cov.1 key known⟩,
    fun key known => List.mem_flatMap.mpr ⟨src,inside,cov.2.1 key known⟩,
    fun key known => List.mem_flatMap.mpr ⟨src,inside,cov.2.2 key known⟩⟩

theorem finite_merge_family_view_exact
    (sources : List (FiniteKnowledge E V R F D)) (result : FiniteKnowledge E V R F D)
    (accepted : FiniteKnowledge.mergeFamily sources = .ok result)
    (keys : KnowledgeInventory E V R F D)
    (covered : ∀ src ∈ sources.map FiniteKnowledge.state, keys.covers src)
    (view : KnowledgeState E V R F D)
    (same : mergeKnowledgeFamilyDirect keys (sources.map FiniteKnowledge.state) covered = .ok view) :
    result.state = view := by
  rw [merge_knowledge_family_direct_eq] at same
  have l := finite_merge_family_least sources result accepted view (by
    intro src mem
    exact merge_knowledge_family_refines keys (sources.map FiniteKnowledge.state) view covered same
      src.state (List.mem_map.mpr ⟨src,mem,rfl⟩))
  have r := merge_knowledge_family_least keys (sources.map FiniteKnowledge.state) view result.state covered same (by
    intro src mem
    obtain ⟨s,inside,rfl⟩ := List.mem_map.mp mem
    exact finite_merge_family_refines sources result accepted s inside)
  cases h : result.state
  rcases view with ⟨free,domains,model⟩
  rw [h] at l r
  simp only [KnowledgeState.mk.injEq]
  exact ⟨funext (fun k => info_refines_antisymmetric (l.free k) (r.free k)),
    funext (fun k => funext (fun args => info_refines_antisymmetric (l.domains k args) (r.domains k args))),
    funext (fun key => info_refines_antisymmetric (l.model key) (r.model key))⟩

theorem finite_merge_family_view_acceptance_iff
    (sources : List (FiniteKnowledge E V R F D)) (keys : KnowledgeInventory E V R F D)
    (covered : ∀ src ∈ sources.map FiniteKnowledge.state, keys.covers src) :
    (∃ result, FiniteKnowledge.mergeFamily sources = .ok result) ↔
      ∃ view, mergeKnowledgeFamilyDirect keys (sources.map FiniteKnowledge.state) covered = .ok view := by
  simp only [merge_knowledge_family_direct_eq,finite_merge_family_exists,merge_knowledge_family_exists]
  constructor
  · rintro ⟨upper,common⟩
    refine ⟨upper,?_⟩
    intro src mem
    obtain ⟨s,inside,rfl⟩ := List.mem_map.mp mem
    exact common s inside
  · rintro ⟨upper,common⟩
    exact ⟨upper,fun src mem => common src.state (List.mem_map.mpr ⟨src,mem,rfl⟩)⟩

end FiniteFamilies


private abbrev FamilyConfig := Option Nat × Option (List Nat) × Option Bool
private abbrev FamilyFinite := FiniteKnowledge Nat Unit Unit Unit Unit

private def familyAtom : Atom Nat Unit Unit := ⟨⟨(),0⟩,[],(),rfl⟩

private def singleFact {K A : Type} (key : K) (value : Option A) : CheckedFacts K A :=
  match value with
  | none => CheckedFacts.empty
  | some v => ⟨[(key,v)],by simp⟩

private def finiteSource (c : FamilyConfig) : FamilyFinite :=
  ⟨singleFact () c.1,singleFact ((),[]) c.2.1,singleFact familyAtom c.2.2⟩

private def finiteFamilyConfig : List FamilyConfig :=
  [none,some 0,some 1].flatMap (fun free =>
    [none,some [],some [0]].flatMap (fun domain =>
      [none,some false,some true].map (fun atom => (free,domain,atom))))

private def finiteFamilyCheck (cs : List FamilyConfig) : Bool :=
  let states := cs.map finiteSource
  let keys := FiniteKnowledge.familyInventory states
  let current := FiniteKnowledge.mergeFamily states
  let view := mergeKnowledgeFamilyDirect keys (states.map FiniteKnowledge.state)
    (finite_family_inventory_covered states)
  match current,view with
  | .error _,.error _ => true
  | .ok result,.ok expected =>
    result.state.free () == expected.free () &&
    result.state.domains () [] == expected.domains () [] &&
    result.state.model familyAtom == expected.model familyAtom &&
    result.state.domains () [0] == none
  | _,_ => false

-- Conflict diagnostics need not have the same ordering across stores.
#guard finiteFamilyConfig.all (fun a => finiteFamilyConfig.all (fun b =>
  finiteFamilyConfig.all (fun c => finiteFamilyCheck [a,b,c])))
#guard finiteFamilyCheck []

-- Earlier source conflict in an atom takes precedence over a later free
-- conflict in the finite fold, whereas the projection-first view checks free.
#guard
  let states := [(some 0,none,some false),(some 0,none,some true),(some 1,none,none)].map finiteSource
  let keys := FiniteKnowledge.familyInventory states
  match FiniteKnowledge.mergeFamily states,
      mergeKnowledgeFamilyDirect keys (states.map FiniteKnowledge.state) (finite_family_inventory_covered states) with
  | .error (.atom k),.error (.free _ x y) => decide (k = familyAtom) && x == 0 && y == 1
  | _,_ => false

/-- Ingest two ordered batches without changing the first refused key. -/
theorem ingest_facts_append {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (first second : List (K × A)) :
    facts.ingest (first ++ second) =
      match facts.ingest first with
      | .error key => .error key
      | .ok updated => updated.ingest second := by
  induction first generalizing facts with
  | nil => rfl
  | cons entry rest ih =>
    cases h : facts.insert entry with
    | error err => simp [CheckedFacts.ingest,h]
    | ok middle => simpa [CheckedFacts.ingest,h] using ih middle

/-- Ingest records from original sources without flattening their lists.
The order of sources and records is preserved, including refusals. -/
def CheckedFacts.ingestProjected {S : Type v} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (project : S → List (K × A))
    (facts : CheckedFacts K A) : List S → Except K (CheckedFacts K A)
  | [] => .ok facts
  | source::rest =>
    match facts.ingest (project source) with
    | .error key => .error key
    | .ok updated => updated.ingestProjected project rest

theorem ingest_projected_eq {S : Type v} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (project : S → List (K × A))
    (facts : CheckedFacts K A) (sources : List S) :
    facts.ingestProjected project sources = facts.ingest (sources.flatMap project) := by
  induction sources generalizing facts with
  | nil => rfl
  | cons source rest ih =>
    cases h : facts.ingest (project source) with
    | error key => simp [CheckedFacts.ingestProjected,List.flatMap_cons,ingest_facts_append,h]
    | ok middle =>
      simpa [CheckedFacts.ingestProjected,List.flatMap_cons,ingest_facts_append,h] using ih middle

section StoreFamilies

variable {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

/-- Store-first finite merge alternative: all free records, all domains,
then all atoms, each in original source and row order. A conflict skips
subsequent stores. This deliberately does NOT preserve the source-first
diagnostic priority of mergeFamilyFrom when several conflicts exist. -/
def FiniteKnowledge.mergeFamilyByStoreFrom (current : FiniteKnowledge E V R F D)
    (sources : List (FiniteKnowledge E V R F D)) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  match current.free.ingestProjected (fun src => src.free.rows) sources with
  | .error key => .error (.free key)
  | .ok free =>
    match current.domains.ingestProjected (fun src => src.domains.rows) sources with
    | .error key => .error (.domain key)
    | .ok domains =>
      match current.atoms.ingestProjected (fun src => src.atoms.rows) sources with
      | .error key => .error (.atom key)
      | .ok atoms => .ok ⟨free,domains,atoms⟩

def FiniteKnowledge.mergeFamilyByStore (sources : List (FiniteKnowledge E V R F D)) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  FiniteKnowledge.empty.mergeFamilyByStoreFrom sources

theorem finite_merge_by_store_from_eq
    (current : FiniteKnowledge E V R F D) (sources : List (FiniteKnowledge E V R F D)) :
    current.mergeFamilyByStoreFrom sources =
      current.ingest (sources.flatMap (fun src => src.free.rows))
        (sources.flatMap (fun src => src.domains.rows))
        (sources.flatMap (fun src => src.atoms.rows)) := by
  simp only [FiniteKnowledge.mergeFamilyByStoreFrom,FiniteKnowledge.ingest,ingest_projected_eq]

theorem finite_merge_by_store_eq (sources : List (FiniteKnowledge E V R F D)) :
    FiniteKnowledge.mergeFamilyByStore sources =
      FiniteKnowledge.fromRecords (sources.flatMap (fun src => src.free.rows))
        (sources.flatMap (fun src => src.domains.rows))
        (sources.flatMap (fun src => src.atoms.rows)) :=
  finite_merge_by_store_from_eq FiniteKnowledge.empty sources

/-- Successful source-first merges produce the identical certified rows
in the store-first path, not merely an equivalent functional view. -/
theorem finite_merge_by_store_from_accepted (current result : FiniteKnowledge E V R F D)
    (sources : List (FiniteKnowledge E V R F D))
    (ok : current.mergeFamilyFrom sources = .ok result) :
    current.mergeFamilyByStoreFrom sources = .ok result := by
  induction sources generalizing current result with
  | nil =>
    simp [FiniteKnowledge.mergeFamilyFrom] at ok
    subst result
    rfl
  | cons source rest ih =>
    cases h : current.merge source with
    | error key => simp [FiniteKnowledge.mergeFamilyFrom,h] at ok
    | ok middle =>
      have tail : middle.mergeFamilyFrom rest = .ok result := by
        simpa [FiniteKnowledge.mergeFamilyFrom,h] using ok
      have parts := finite_ingest_components current middle source.free.rows source.domains.rows source.atoms.rows h
      simpa [FiniteKnowledge.mergeFamilyByStoreFrom,CheckedFacts.ingestProjected,
        parts.1,parts.2.1,parts.2.2] using ih middle result tail

theorem finite_merge_by_store_accepted (sources : List (FiniteKnowledge E V R F D))
    (result : FiniteKnowledge E V R F D) (ok : FiniteKnowledge.mergeFamily sources = .ok result) :
    FiniteKnowledge.mergeFamilyByStore sources = .ok result :=
  finite_merge_by_store_from_accepted FiniteKnowledge.empty result sources ok

theorem finite_merge_by_store_refines (sources : List (FiniteKnowledge E V R F D))
    (result : FiniteKnowledge E V R F D)
    (ok : FiniteKnowledge.mergeFamilyByStore sources = .ok result)
    (source : FiniteKnowledge E V R F D) (member : source ∈ sources) :
    SemanticRefines source.state.free result.state.free source.state.domains result.state.domains
      source.state.model result.state.model := by
  rw [finite_merge_by_store_eq] at ok
  have exacts := finite_records_exact _ _ _ result ok
  exact ⟨fun key value known => (exacts.1 key value).2 (List.mem_flatMap.mpr
      ⟨source,member,(checked_facts_read_iff source.free key value).1 known⟩),
    fun key args value known => (exacts.2.1 key args value).2 (List.mem_flatMap.mpr
      ⟨source,member,(checked_facts_read_iff source.domains (key,args) value).1 known⟩),
    fun key value known => (exacts.2.2 key value).2 (List.mem_flatMap.mpr
      ⟨source,member,(checked_facts_read_iff source.atoms key value).1 known⟩)⟩

theorem finite_merge_by_store_acceptance_iff (sources : List (FiniteKnowledge E V R F D)) :
    (∃ result, FiniteKnowledge.mergeFamilyByStore sources = .ok result) ↔
      ∃ result, FiniteKnowledge.mergeFamily sources = .ok result := by
  constructor
  · rintro ⟨result,accepted⟩
    exact (finite_merge_family_exists sources).2
      ⟨result.state,finite_merge_by_store_refines sources result accepted⟩
  · rintro ⟨result,accepted⟩
    exact ⟨result,finite_merge_by_store_accepted sources result accepted⟩

theorem finite_merge_by_store_success_exact (sources : List (FiniteKnowledge E V R F D))
    (result : FiniteKnowledge E V R F D) :
    FiniteKnowledge.mergeFamilyByStore sources = .ok result ↔
      FiniteKnowledge.mergeFamily sources = .ok result := by
  constructor
  · intro accepted
    obtain ⟨other,ok⟩ := (finite_merge_by_store_acceptance_iff sources).1 ⟨result,accepted⟩
    have equality := (finite_merge_by_store_accepted sources other ok).symm.trans accepted
    cases equality
    exact ok
  · exact finite_merge_by_store_accepted sources result

/-- Every refused key has two actual incompatible supplied values in
the reported store. The records, not a conjectured missing key, witness
the conflict; this still does not select a trustworthy source. -/
theorem finite_merge_by_store_conflict (sources : List (FiniteKnowledge E V R F D))
    (key : KnowledgeConflict E V R F D)
    (refused : FiniteKnowledge.mergeFamilyByStore sources = .error key) :
    match key with
    | .free k => ∃ a b, a ≠ b ∧
        (∃ src ∈ sources, src.state.free k = some a) ∧
        (∃ src ∈ sources, src.state.free k = some b)
    | .domain k => ∃ a b, a ≠ b ∧
        (∃ src ∈ sources, src.state.domains k.1 k.2 = some a) ∧
        (∃ src ∈ sources, src.state.domains k.1 k.2 = some b)
    | .atom k => ∃ a b, a ≠ b ∧
        (∃ src ∈ sources, src.state.model k = some a) ∧
        (∃ src ∈ sources, src.state.model k = some b) := by
  rw [finite_merge_by_store_eq] at refused
  have witness := finite_records_conflict _ _ _ key refused
  cases key with
  | free k =>
    obtain ⟨a,b,neq,ha,hb⟩ := witness
    obtain ⟨sa,ma,ra⟩ := List.mem_flatMap.mp ha
    obtain ⟨sb,mb,rb⟩ := List.mem_flatMap.mp hb
    exact ⟨a,b,neq,⟨sa,ma,(checked_facts_read_iff sa.free k a).2 ra⟩,
      ⟨sb,mb,(checked_facts_read_iff sb.free k b).2 rb⟩⟩
  | domain k =>
    obtain ⟨a,b,neq,ha,hb⟩ := witness
    obtain ⟨sa,ma,ra⟩ := List.mem_flatMap.mp ha
    obtain ⟨sb,mb,rb⟩ := List.mem_flatMap.mp hb
    exact ⟨a,b,neq,⟨sa,ma,(checked_facts_read_iff sa.domains k a).2 ra⟩,
      ⟨sb,mb,(checked_facts_read_iff sb.domains k b).2 rb⟩⟩
  | atom k =>
    obtain ⟨a,b,neq,ha,hb⟩ := witness
    obtain ⟨sa,ma,ra⟩ := List.mem_flatMap.mp ha
    obtain ⟨sb,mb,rb⟩ := List.mem_flatMap.mp hb
    exact ⟨a,b,neq,⟨sa,ma,(checked_facts_read_iff sa.atoms k a).2 ra⟩,
      ⟨sb,mb,(checked_facts_read_iff sb.atoms k b).2 rb⟩⟩

end StoreFamilies

private def projectedRecordEq (a b : Except Nat (CheckedFacts Nat Nat)) : Bool :=
  match a,b with
  | .error x,.error y => x == y
  | .ok x,.ok y => x.rows == y.rows
  | _,_ => false

private def recordConfigs : List (List (Nat × Nat)) :=
  [[],[(0,0)],[(0,1)],[(1,0)],[(1,1)],[(0,0),(1,1)],[(1,0),(0,1)],
    [(0,0),(0,0)],[(1,0),(1,1)]]

#guard recordConfigs.all (fun a => recordConfigs.all (fun b =>
  recordConfigs.all (fun c =>
    let sources := [a,b,c]
    projectedRecordEq (CheckedFacts.empty.ingestProjected id sources)
      (CheckedFacts.fromRecords sources.flatten))))

private def storeFamilyCheck (cs : List FamilyConfig) : Bool :=
  let states := cs.map finiteSource
  let old := FiniteKnowledge.mergeFamily states
  let byStore := FiniteKnowledge.mergeFamilyByStore states
  let flat := FiniteKnowledge.fromRecords (states.flatMap (fun src => src.free.rows))
    (states.flatMap (fun src => src.domains.rows)) (states.flatMap (fun src => src.atoms.rows))
  let sameRows (left right : FamilyFinite) : Bool :=
    left.free.rows == right.free.rows && left.domains.rows == right.domains.rows &&
      decide (left.atoms.rows = right.atoms.rows)
  let sameConflict (a b : KnowledgeConflict Nat Unit Unit Unit Unit) : Bool :=
    match a,b with
    | .free x,.free y => x == y
    | .domain x,.domain y => x == y
    | .atom x,.atom y => decide (x = y)
    | _,_ => false
  match old,byStore,flat with
  | .ok a,.ok b,.ok c => sameRows a b && sameRows b c
  | .error _,.error b,.error c => sameConflict b c
  | _,_,_ => false

#guard finiteFamilyConfig.all (fun a => finiteFamilyConfig.all (fun b =>
  finiteFamilyConfig.all (fun c => storeFamilyCheck [a,b,c])))
#guard storeFamilyCheck []

#guard
  let states := [(some 0,none,some false),(some 0,none,some true),(some 1,none,none)].map finiteSource
  match FiniteKnowledge.mergeFamily states,FiniteKnowledge.mergeFamilyByStore states with
  | .error (.atom k),.error (.free _) => decide (k = familyAtom)
  | _,_ => false

/-- Retain only identical known facts in both inputs, preserving the
left record order. Different known values and missing data both become
unknown in this common view; the original states remain untouched.
Unlike merge, this operation never reports an incompatibility. -/
def CheckedFacts.common {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right : CheckedFacts K A) : CheckedFacts K A :=
  ⟨left.rows.filter (fun row => decide (right.read row.1 = some row.2)),
    List.Pairwise.sublist List.filter_sublist left.unique⟩

theorem common_facts_exact {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right : CheckedFacts K A) (key : K) (value : A) :
    (left.common right).read key = some value ↔
      left.read key = some value ∧ right.read key = some value := by
  rw [checked_facts_read_iff,checked_facts_read_iff left]
  simp [CheckedFacts.common]

theorem common_facts_lower {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right : CheckedFacts K A) (key : K) :
    InfoRefines ((left.common right).read key) (left.read key) ∧
      InfoRefines ((left.common right).read key) (right.read key) :=
  ⟨fun value h => ((common_facts_exact left right key value).1 h).1,
   fun value h => ((common_facts_exact left right key value).1 h).2⟩

theorem common_facts_greatest {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right : CheckedFacts K A) (key : K) (lower : Option A)
    (l : InfoRefines lower (left.read key)) (r : InfoRefines lower (right.read key)) :
    InfoRefines lower ((left.common right).read key) :=
  fun value h => (common_facts_exact left right key value).2 ⟨l value h,r value h⟩

/-- Finite greatest common lower bound in the semantic information order.
This is the knowledge shared by the supplied states, not the knowledge
obtainable from reasoning about their disjunction. Complete ordered
domain replies must coincide exactly, not merely overlap as sets. -/
def FiniteKnowledge.common {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) : FiniteKnowledge E V R F D :=
  ⟨left.free.common right.free,left.domains.common right.domains,left.atoms.common right.atoms⟩

theorem finite_common_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) :
    (∀ key value, (left.common right).state.free key = some value ↔
        left.state.free key = some value ∧ right.state.free key = some value) ∧
    (∀ key args value, (left.common right).state.domains key args = some value ↔
        left.state.domains key args = some value ∧ right.state.domains key args = some value) ∧
    (∀ key value, (left.common right).state.model key = some value ↔
        left.state.model key = some value ∧ right.state.model key = some value) :=
  ⟨common_facts_exact left.free right.free,
   fun key args => common_facts_exact left.domains right.domains (key,args),
   common_facts_exact left.atoms right.atoms⟩

theorem finite_common_lower {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) :
    SemanticRefines (left.common right).state.free left.state.free
      (left.common right).state.domains left.state.domains
      (left.common right).state.model left.state.model ∧
    SemanticRefines (left.common right).state.free right.state.free
      (left.common right).state.domains right.state.domains
      (left.common right).state.model right.state.model := by
  have f := common_facts_lower left.free right.free
  have d := common_facts_lower left.domains right.domains
  have a := common_facts_lower left.atoms right.atoms
  exact ⟨⟨fun key => (f key).1,fun key args => (d (key,args)).1,fun key => (a key).1⟩,
    ⟨fun key => (f key).2,fun key args => (d (key,args)).2,fun key => (a key).2⟩⟩

theorem finite_common_greatest {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : FiniteKnowledge E V R F D) (lower : KnowledgeState E V R F D)
    (l : SemanticRefines lower.free left.state.free lower.domains left.state.domains lower.model left.state.model)
    (r : SemanticRefines lower.free right.state.free lower.domains right.state.domains lower.model right.state.model) :
    SemanticRefines lower.free (left.common right).state.free
      lower.domains (left.common right).state.domains lower.model (left.common right).state.model :=
  ⟨fun key => common_facts_greatest left.free right.free key (lower.free key) (l.free key) (r.free key),
    fun key args => common_facts_greatest left.domains right.domains (key,args)
      (lower.domains key args) (l.domains key args) (r.domains key args),
    fun key => common_facts_greatest left.atoms right.atoms key (lower.model key) (l.model key) (r.model key)⟩

/-- A known decision on the common view is sound in both supplied states.
The converse is not claimed: different witnesses/branches may decide
the same formula, even when the shared view cannot decide it. -/
theorem finite_common_preserves_decisions {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (left right : FiniteKnowledge E V R F D) :
    InfoRefines
      (formula.eval bound (left.common right).state.free (left.common right).state.domains
        (left.common right).state.model)
      (formula.eval bound left.state.free left.state.domains left.state.model) ∧
    InfoRefines
      (formula.eval bound (left.common right).state.free (left.common right).state.domains
        (left.common right).state.model)
      (formula.eval bound right.state.free right.state.domains right.state.model) :=
  ⟨eval_refines formula bound (finite_common_lower left right).1,
    eval_refines formula bound (finite_common_lower left right).2⟩

private def commonExpected {A : Type} [DecidableEq A] (a b : Option A) : Option A :=
  if a = b then a else none

private def finiteCommonCheck (a b : FamilyConfig) : Bool :=
  let left := finiteSource a
  let right := finiteSource b
  let out := left.common right
  out.state.free () == commonExpected a.1 b.1 &&
  out.state.domains () [] == commonExpected a.2.1 b.2.1 &&
  out.state.domains () [0] == none &&
  out.state.model familyAtom == commonExpected a.2.2 b.2.2

#guard finiteFamilyConfig.all fun a => finiteFamilyConfig.all (finiteCommonCheck a)

-- Empty known domain is not unknown; complete ordered domain replies
-- are compared as lists, not intersected as subsets.
#guard ((finiteSource (none,some [],none)).common (finiteSource (none,some [],none))).state.domains () [] == some []
#guard ((finiteSource (none,some [],none)).common (finiteSource (none,none,none))).state.domains () [] == none
private def commonDomainLeft : FamilyFinite :=
  ⟨.empty,singleFact ((),[0]) (some [0,1]),.empty⟩
private def commonDomainRight : FamilyFinite :=
  ⟨.empty,singleFact ((),[0]) (some [1,0]),.empty⟩
#guard (commonDomainLeft.common commonDomainRight).state.domains () [0] == none

private def commonAtomA : Atom Nat Unit Unit := familyAtom
private def commonAtomB : Atom Nat Unit Unit := ⟨⟨(),1⟩,[0],(),rfl⟩
private def commonLeft : FamilyFinite := ⟨.empty,.empty,singleFact commonAtomA (some true)⟩
private def commonRight : FamilyFinite := ⟨.empty,.empty,singleFact commonAtomB (some true)⟩
private def commonDisjunction : Formula Nat Unit Unit Unit Unit 0 :=
  .orElse (.claim ⟨⟨⟨(),0⟩,[],(),rfl⟩,false⟩)
          (.claim ⟨⟨⟨(),1⟩,[.entity 0],(),rfl⟩,false⟩)
private def commonEval (f : FamilyFinite) : Option Bool :=
  commonDisjunction.eval Fin.elim0 f.state.free f.state.domains f.state.model
#guard commonEval commonLeft == some true
#guard commonEval commonRight == some true
#guard commonEval (commonLeft.common commonRight) == none

private def commonRecordsCheck (a b : List (Nat × Nat)) : Bool :=
  match CheckedFacts.fromRecords a, CheckedFacts.fromRecords b with
  | .ok left,.ok right =>
    let rows := left.rows.filter (fun entry => right.rows.contains entry)
    let out := left.common right
    out.rows == rows &&
    [0,1,2].all (fun key => out.read key == commonExpected (left.read key) (right.read key))
  | _,_ => true
#guard recordConfigs.all fun a => recordConfigs.all (commonRecordsCheck a)

/-- Filter the first certified table once, checking the same complete
record in every projected source. A failed membership check short
circuits that row; no intermediate common tables are materialized. -/
def CheckedFacts.commonProjected {S : Type v} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (first : CheckedFacts K A)
    (project : S → CheckedFacts K A) (rest : List S) : CheckedFacts K A :=
  match rest with
  | [] => first
  | source::tail =>
    ⟨first.rows.filter (fun row =>
        (source::tail).all (fun other => decide ((project other).read row.1 = some row.2))),
      List.Pairwise.sublist List.filter_sublist first.unique⟩

theorem common_projected_exact {S : Type v} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (first : CheckedFacts K A)
    (project : S → CheckedFacts K A) (rest : List S) (key : K) (value : A) :
    (first.commonProjected project rest).read key = some value ↔
      first.read key = some value ∧
        ∀ source ∈ rest, (project source).read key = some value := by
  cases rest with
  | nil => simp [CheckedFacts.commonProjected]
  | cons source tail =>
    rw [checked_facts_read_iff,checked_facts_read_iff first]
    simp [CheckedFacts.commonProjected,List.all_eq_true]

theorem common_projected_nil {S : Type v} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (first : CheckedFacts K A)
    (project : S → CheckedFacts K A) :
    first.commonProjected project [] = first := by
  rfl

theorem common_projected_cons {S : Type v} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (first : CheckedFacts K A)
    (project : S → CheckedFacts K A) (source : S) (rest : List S) :
    first.commonProjected project (source::rest) =
      (first.common (project source)).commonProjected project rest := by
  cases rest <;>
    simp [CheckedFacts.commonProjected,CheckedFacts.common,List.all_cons,List.filter_filter,Bool.and_comm]

theorem common_projected_fold {S : Type v} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (first : CheckedFacts K A)
    (project : S → CheckedFacts K A) (rest : List S) :
    first.commonProjected project rest =
      rest.foldl (fun current source => current.common (project source)) first := by
  induction rest generalizing first with
  | nil => simp [common_projected_nil]
  | cons source rest ih =>
    rw [common_projected_cons,List.foldl_cons,ih]

/-- The nonempty family is represented by its first member and the
remaining sources. Every returned known value occurs in every source.
The first member determines physical record order, even for repeats. -/
def FiniteKnowledge.commonWithRest {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D)) :
    FiniteKnowledge E V R F D :=
  ⟨first.free.commonProjected FiniteKnowledge.free rest,
   first.domains.commonProjected FiniteKnowledge.domains rest,
   first.atoms.commonProjected FiniteKnowledge.atoms rest⟩

/-- An empty collection has no designated finite common view. This is
distinct from a nonempty collection whose shared knowledge is empty. -/
def FiniteKnowledge.commonFamily {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D] :
    List (FiniteKnowledge E V R F D) → Option (FiniteKnowledge E V R F D)
  | [] => none
  | first::rest => some (first.commonWithRest rest)

theorem finite_common_family_none_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (sources : List (FiniteKnowledge E V R F D)) :
    FiniteKnowledge.commonFamily sources = none ↔ sources = [] := by
  cases sources <;> simp [FiniteKnowledge.commonFamily]

theorem finite_common_with_rest_fold {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D)) :
    first.commonWithRest rest = rest.foldl FiniteKnowledge.common first := by
  induction rest generalizing first with
  | nil =>
    cases first
    simp [FiniteKnowledge.commonWithRest,common_projected_nil]
  | cons source rest ih =>
    rw [List.foldl_cons,← ih (first.common source)]
    simp [FiniteKnowledge.commonWithRest,FiniteKnowledge.common,common_projected_cons]

theorem finite_common_with_rest_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D)) :
    (∀ key value, (first.commonWithRest rest).state.free key = some value ↔
        ∀ source ∈ first::rest, source.state.free key = some value) ∧
    (∀ key args value, (first.commonWithRest rest).state.domains key args = some value ↔
        ∀ source ∈ first::rest, source.state.domains key args = some value) ∧
    (∀ key value, (first.commonWithRest rest).state.model key = some value ↔
        ∀ source ∈ first::rest, source.state.model key = some value) := by
  constructor
  · intro key value
    simpa [FiniteKnowledge.commonWithRest,FiniteKnowledge.state,List.forall_mem_cons] using
      common_projected_exact first.free FiniteKnowledge.free rest key value
  · constructor
    · intro key args value
      simpa [FiniteKnowledge.commonWithRest,FiniteKnowledge.state,List.forall_mem_cons] using
        common_projected_exact first.domains FiniteKnowledge.domains rest (key,args) value
    · intro key value
      simpa [FiniteKnowledge.commonWithRest,FiniteKnowledge.state,List.forall_mem_cons] using
        common_projected_exact first.atoms FiniteKnowledge.atoms rest key value

theorem finite_common_with_rest_lower {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D))
    (source : FiniteKnowledge E V R F D) (mem : source ∈ first::rest) :
    SemanticRefines (first.commonWithRest rest).state.free source.state.free
      (first.commonWithRest rest).state.domains source.state.domains
      (first.commonWithRest rest).state.model source.state.model := by
  have h := finite_common_with_rest_exact first rest
  exact ⟨fun key value known => (h.1 key value).1 known source mem,
    fun key args value known => (h.2.1 key args value).1 known source mem,
    fun key value known => (h.2.2 key value).1 known source mem⟩

theorem finite_common_with_rest_greatest {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D))
    (lower : KnowledgeState E V R F D)
    (h : ∀ source ∈ first::rest, SemanticRefines lower.free source.state.free
      lower.domains source.state.domains lower.model source.state.model) :
    SemanticRefines lower.free (first.commonWithRest rest).state.free
      lower.domains (first.commonWithRest rest).state.domains
      lower.model (first.commonWithRest rest).state.model := by
  have exactFacts := finite_common_with_rest_exact first rest
  exact ⟨fun key value known => (exactFacts.1 key value).2
      (fun source mem => (h source mem).free key value known),
    fun key args value known => (exactFacts.2.1 key args value).2
      (fun source mem => (h source mem).domains key args value known),
    fun key value known => (exactFacts.2.2 key value).2
      (fun source mem => (h source mem).model key value known)⟩

theorem finite_common_with_rest_preserves_decisions {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D))
    (source : FiniteKnowledge E V R F D) (mem : source ∈ first::rest) :
    InfoRefines
      (formula.eval bound (first.commonWithRest rest).state.free
        (first.commonWithRest rest).state.domains (first.commonWithRest rest).state.model)
      (formula.eval bound source.state.free source.state.domains source.state.model) :=
  eval_refines formula bound (finite_common_with_rest_lower first rest source mem)

private def familyCommonRowsEq (a b : FamilyFinite) : Bool :=
  a.free.rows == b.free.rows && a.domains.rows == b.domains.rows &&
    decide (a.atoms.rows = b.atoms.rows)

private def familyCommonCheck (a b c : FamilyConfig) : Bool :=
  let first := finiteSource a
  let rest := [finiteSource b,finiteSource c]
  let out := first.commonWithRest rest
  let reference := rest.foldl FiniteKnowledge.common first
  familyCommonRowsEq out reference &&
  out.state.free () == (if a.1 = b.1 ∧ a.1 = c.1 then a.1 else none) &&
  out.state.domains () [] ==
    (if a.2.1 = b.2.1 ∧ a.2.1 = c.2.1 then a.2.1 else none) &&
  out.state.model familyAtom ==
    (if a.2.2 = b.2.2 ∧ a.2.2 = c.2.2 then a.2.2 else none)

#guard finiteFamilyConfig.all fun a =>
  finiteFamilyConfig.all fun b => finiteFamilyConfig.all (familyCommonCheck a b)

#guard (FiniteKnowledge.commonFamily ([] : List FamilyFinite)).isNone
#guard (FiniteKnowledge.commonFamily [commonLeft,commonRight]).isSome
#guard familyCommonRowsEq (commonLeft.commonWithRest []) commonLeft
#guard familyCommonRowsEq (commonLeft.commonWithRest [commonLeft,commonLeft]) commonLeft
#guard commonEval (commonLeft.commonWithRest [commonRight,commonLeft]) == none
#guard ((finiteSource (none,some [],none)).commonWithRest
  [finiteSource (none,some [],none),finiteSource (none,some [],none)]).state.domains () [] == some []

end Laiu.OriginQuantification.Dependent
