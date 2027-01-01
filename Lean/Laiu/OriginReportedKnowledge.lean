import Laiu.OriginFiniteKnowledge

/-! ORIGIN-38: reports and accepted semantic facts are different objects.
Source and event labels are supplied, not authenticated here. An explicit
selection admits known reports; unknown reports remain evidence, never facts.
Incompatible selected reports refuse the projection without losing evidence. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k s i

structure FactReport (S : Type s) (I : Type i) (K : Type k) (A : Type u) where
  source : S
  event : I
  key : K
  value : Option A
  deriving DecidableEq, Repr

private def FactReport.selectedRow {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    (approve : S → I → Bool) (report : FactReport S I K A) : Option (K × A) :=
  if approve report.source report.event then report.value.map (report.key, ·) else none

/-- All reported evidence is retained by the caller, including repeated,
unknown, unapproved and incompatible reports. No automatic source priority. -/
def selectedRows {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) : List (K × A) :=
  reports.filterMap (FactReport.selectedRow approve)

def supports {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    Prop :=
  ∃ report ∈ reports, approve report.source report.event = true ∧
    report.key = key ∧ report.value = some value

theorem selected_rows_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    (key,value) ∈ selectedRows approve reports ↔ supports approve reports key value := by
  simp only [selectedRows,supports,List.mem_filterMap,FactReport.selectedRow]
  constructor
  · rintro ⟨report,mem,h⟩
    by_cases accepted : approve report.source report.event = true
    · simp [accepted] at h
      cases val : report.value with
      | none => simp [val] at h
      | some v =>
        simp [val] at h
        exact ⟨report,mem,accepted,h.2,by simp [val,h.1]⟩
    · simp [accepted] at h
  · rintro ⟨report,mem,accepted,keyEq,val⟩
    exact ⟨report,mem,by simp [accepted,keyEq,val]⟩

/-- Retrieve supporting *reports* in exact supplied order, not a count of
independent sources or a vote. Equal repeats are kept. -/
def supportingReports {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (key : K) (value : A) :
    List (FactReport S I K A) :=
  reports.filter fun r => approve r.source r.event && r.key == key && r.value == some value

theorem supporting_reports_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (key : K) (value : A)
    (r : FactReport S I K A) :
    r ∈ supportingReports approve reports key value ↔ r ∈ reports ∧
      approve r.source r.event = true ∧ r.key = key ∧ r.value = some value := by
  simp [supportingReports,and_assoc]

theorem selected_rows_none {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    (reports : List (FactReport S I K A)) :
    selectedRows (fun _ _ => false) reports = [] := by
  induction reports with
  | nil => rfl
  | cons r rest ih => simp [selectedRows,FactReport.selectedRow] at ih ⊢

def projectReports {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) : Except K (CheckedFacts K A) :=
  CheckedFacts.fromRecords (selectedRows approve reports)

theorem project_reports_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A)
    (ok : projectReports approve reports = .ok facts) (key : K) (value : A) :
    facts.read key = some value ↔ supports approve reports key value :=
  (from_records_exact _ facts ok key value).trans (selected_rows_exact _ _ _ _)

theorem project_reports_conflict {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (key : K)
    (refused : projectReports approve reports = .error key) :
    ∃ a b, a ≠ b ∧ supports approve reports key a ∧ supports approve reports key b := by
  obtain ⟨a,b,ne,ha,hb⟩ := from_records_conflict _ key refused
  exact ⟨a,b,ne,(selected_rows_exact _ _ _ _).1 ha,(selected_rows_exact _ _ _ _).1 hb⟩

theorem project_reports_acceptance_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) :
    (∃ facts, projectReports approve reports = .ok facts) ↔
      ∀ key a b, supports approve reports key a → supports approve reports key b → a = b := by
  unfold projectReports
  rw [from_records_no_conflicts]
  simp only [selected_rows_exact]

/-- Selection applies to all records bearing the supplied source/event pair.
This is not a uniqueness check for event IDs, signature verification, or
an assertion of truth. The original reports remain independent of projection. -/
structure ReportedKnowledge (S : Type s) (I : Type i) (E : Type u) (V : Type v)
    (R : Type w) (F : Type z) (D : Type d) where
  free : List (FactReport S I V E)
  domains : List (FactReport S I (D × List E) (List E))
  atoms : List (FactReport S I (Atom E R F) Bool)

def ReportedKnowledge.project {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) (approve : S → I → Bool) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  FiniteKnowledge.fromRecords (selectedRows approve reports.free)
    (selectedRows approve reports.domains) (selectedRows approve reports.atoms)

theorem reported_knowledge_exact {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) (approve : S → I → Bool)
    (facts : FiniteKnowledge E V R F D) (accepted : reports.project approve = .ok facts) :
    (∀ key value, facts.state.free key = some value ↔ supports approve reports.free key value) ∧
    (∀ key args value, facts.state.domains key args = some value ↔
      supports approve reports.domains (key,args) value) ∧
    (∀ key value, facts.state.model key = some value ↔ supports approve reports.atoms key value) := by
  have exactness := finite_records_exact _ _ _ facts accepted
  exact ⟨fun k v => (exactness.1 k v).trans (selected_rows_exact _ _ _ _),
    fun k a v => (exactness.2.1 k a v).trans (selected_rows_exact _ _ _ _),
    fun k v => (exactness.2.2 k v).trans (selected_rows_exact _ _ _ _)⟩

theorem reported_knowledge_conflict {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) (approve : S → I → Bool)
    (conflict : KnowledgeConflict E V R F D) (refused : reports.project approve = .error conflict) :
    match conflict with
    | .free key => ∃ a b, a ≠ b ∧ supports approve reports.free key a ∧ supports approve reports.free key b
    | .domain key => ∃ a b, a ≠ b ∧ supports approve reports.domains key a ∧ supports approve reports.domains key b
    | .atom key => ∃ a b, a ≠ b ∧ supports approve reports.atoms key a ∧ supports approve reports.atoms key b := by
  have witness := finite_records_conflict _ _ _ conflict refused
  cases conflict <;> simpa only [selected_rows_exact] using witness

theorem selected_rows_append {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    (approve : S → I → Bool) (before after : List (FactReport S I K A)) :
    selectedRows approve (before ++ after) =
      selectedRows approve before ++ selectedRows approve after := by
  simp [selectedRows,List.filterMap_append]

theorem supports_append {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    (approve : S → I → Bool) (before after : List (FactReport S I K A)) (key : K) (value : A) :
    supports approve (before ++ after) key value ↔
      supports approve before key value ∨ supports approve after key value := by
  rw [← selected_rows_exact,selected_rows_append,List.mem_append,
    selected_rows_exact,selected_rows_exact]

/-- Import only selected, known reports into an existing certified table.
Unknown and unselected reports are skipped, not interpreted as retractions.
The caller retains the evidence list; this operation does not authenticate
labels, change an approval policy or assign source priority. -/
def projectReportsFrom {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (facts : CheckedFacts K A) : List (FactReport S I K A) → Except K (CheckedFacts K A)
  | [] => .ok facts
  | report::rest =>
    match report.selectedRow approve with
    | none => projectReportsFrom approve facts rest
    | some row =>
      match facts.insert row with
      | .error key => .error key
      | .ok updated => projectReportsFrom approve updated rest

theorem project_reports_from_eq {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (facts : CheckedFacts K A) (reports : List (FactReport S I K A)) :
    projectReportsFrom approve facts reports = facts.ingest (selectedRows approve reports) := by
  induction reports generalizing facts with
  | nil => rfl
  | cons report rest ih =>
    cases h : report.selectedRow approve with
    | none => simpa [projectReportsFrom,selectedRows,h] using ih facts
    | some row =>
      cases ins : facts.insert row with
      | error key => simp [projectReportsFrom,selectedRows,h,CheckedFacts.ingest,ins]
      | ok updated =>
        simpa [projectReportsFrom,selectedRows,h,CheckedFacts.ingest,ins] using ih updated

theorem project_reports_append_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (before after : List (FactReport S I K A)) (facts : CheckedFacts K A)
    (accepted : projectReports approve before = .ok facts) :
    projectReports approve (before ++ after) = projectReportsFrom approve facts after := by
  rw [project_reports_from_eq]
  unfold projectReports CheckedFacts.fromRecords at accepted ⊢
  rw [selected_rows_append,ingest_facts_append,accepted]

section ReportAppend

variable {S : Type s} {I : Type i} {E : Type u} {V : Type v}
  {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

/-- Retain all reports in their original order within each store,
including inadmissible or incompatible evidence. -/
def ReportedKnowledge.append (before after : ReportedKnowledge S I E V R F D) :
    ReportedKnowledge S I E V R F D :=
  ⟨before.free ++ after.free,before.domains ++ after.domains,before.atoms ++ after.atoms⟩

/-- Extend an accepted prefix using exactly the same selection policy.
The proof is erased at runtime. A changed policy or refused prefix needs
a fresh projection; stale facts cannot be claimed as its accepted prefix.
Unknown reports do not retract known facts. -/
def ReportedKnowledge.projectAppend
    (before after : ReportedKnowledge S I E V R F D) (approve : S → I → Bool)
    (facts : FiniteKnowledge E V R F D) (_accepted : before.project approve = .ok facts) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  match projectReportsFrom approve facts.free after.free with
  | .error key => .error (.free key)
  | .ok free =>
    match projectReportsFrom approve facts.domains after.domains with
    | .error key => .error (.domain key)
    | .ok domains =>
      match projectReportsFrom approve facts.atoms after.atoms with
      | .error key => .error (.atom key)
      | .ok atoms => .ok ⟨free,domains,atoms⟩

private theorem reported_prefix_parts
    (before : ReportedKnowledge S I E V R F D) (approve : S → I → Bool)
    (facts : FiniteKnowledge E V R F D) (accepted : before.project approve = .ok facts) :
    (CheckedFacts.empty : CheckedFacts V E).ingest (selectedRows approve before.free) = .ok facts.free ∧
    (CheckedFacts.empty : CheckedFacts (D × List E) (List E)).ingest
      (selectedRows approve before.domains) = .ok facts.domains ∧
    (CheckedFacts.empty : CheckedFacts (Atom E R F) Bool).ingest
      (selectedRows approve before.atoms) = .ok facts.atoms := by
  unfold ReportedKnowledge.project FiniteKnowledge.fromRecords FiniteKnowledge.ingest at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · cases accepted
        exact ⟨‹_›,‹_›,‹_›⟩

/-- Full replay and incremental projection are identical, including the
first refused store/key, provided the old prefix was accepted under the
same selection. Original evidence is retained separately by append. -/
theorem reported_project_append_exact
    (before after : ReportedKnowledge S I E V R F D) (approve : S → I → Bool)
    (facts : FiniteKnowledge E V R F D) (accepted : before.project approve = .ok facts) :
    (before.append after).project approve = before.projectAppend after approve facts accepted := by
  have parts := reported_prefix_parts before approve facts accepted
  simp only [ReportedKnowledge.append,ReportedKnowledge.project,FiniteKnowledge.fromRecords,
    FiniteKnowledge.ingest,FiniteKnowledge.empty,selected_rows_append,ingest_facts_append,ReportedKnowledge.projectAppend,
    project_reports_from_eq,parts.1,parts.2.1,parts.2.2]
  cases hf : facts.free.ingest (selectedRows approve after.free) <;>
    cases hd : facts.domains.ingest (selectedRows approve after.domains) <;>
    cases ha : facts.atoms.ingest (selectedRows approve after.atoms) <;>
    simp_all

theorem reported_project_append_refines
    (before after : ReportedKnowledge S I E V R F D) (approve : S → I → Bool)
    (facts result : FiniteKnowledge E V R F D) (accepted : before.project approve = .ok facts)
    (ok : before.projectAppend after approve facts accepted = .ok result) :
    SemanticRefines facts.state.free result.state.free facts.state.domains result.state.domains
      facts.state.model result.state.model := by
  have replay := (reported_project_append_exact before after approve facts accepted).trans ok
  have prev := reported_knowledge_exact before approve facts accepted
  have curr := reported_knowledge_exact (before.append after) approve result replay
  exact ⟨fun key value known => (curr.1 key value).2
      ((supports_append approve before.free after.free key value).2 (Or.inl ((prev.1 key value).1 known))),
    fun key args value known => (curr.2.1 key args value).2
      ((supports_append approve before.domains after.domains (key,args) value).2
        (Or.inl ((prev.2.1 key args value).1 known))),
    fun key value known => (curr.2.2 key value).2
      ((supports_append approve before.atoms after.atoms key value).2 (Or.inl ((prev.2.2 key value).1 known)))⟩

theorem reported_append_preserves_decisions
    (before after : ReportedKnowledge S I E V R F D) (approve : S → I → Bool)
    (facts result : FiniteKnowledge E V R F D) (accepted : before.project approve = .ok facts)
    (ok : before.projectAppend after approve facts accepted = .ok result)
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) :
    InfoRefines (formula.eval bound facts.state.free facts.state.domains facts.state.model)
      (formula.eval bound result.state.free result.state.domains result.state.model) :=
  eval_refines formula bound (reported_project_append_refines before after approve facts result accepted ok)

end ReportAppend

private abbrev TestReports := ReportedKnowledge Nat Nat Nat Unit Unit Unit Unit
private abbrev TestFinite := FiniteKnowledge Nat Unit Unit Unit Unit
private abbrev TestConfig := Option Nat × Option (List Nat) × Option Bool

private def reportAtom : Atom Nat Unit Unit := ⟨⟨(),0⟩,[],(),rfl⟩

private def makeReports (source event : Nat) (c : TestConfig) : TestReports :=
  ⟨[⟨source,event,(),c.1⟩],[⟨source,event,((),[]),c.2.1⟩],[⟨source,event,reportAtom,c.2.2⟩]⟩

private def reportConfigs : List TestConfig :=
  [none,some 0,some 1].flatMap (fun free =>
    [none,some [],some [0]].flatMap (fun domain =>
      [none,some false,some true].map (fun atom => (free,domain,atom))))

private def projectionEq
    (x y : Except (KnowledgeConflict Nat Unit Unit Unit Unit) TestFinite) : Bool :=
  match x,y with
  | .ok a,.ok b => a.free.rows == b.free.rows && a.domains.rows == b.domains.rows &&
      decide (a.atoms.rows = b.atoms.rows)
  | .error (.free a),.error (.free b) => a == b
  | .error (.domain a),.error (.domain b) => a == b
  | .error (.atom a),.error (.atom b) => decide (a = b)
  | _,_ => false

private def testAppend (before after : TestReports) (approve : Nat → Nat → Bool) : Bool :=
  match h : before.project approve with
  | .error _ => true
  | .ok facts => projectionEq ((before.append after).project approve)
      (before.projectAppend after approve facts h)

-- Three report batches, with two sources, distinct event labels, unknown,
-- known false, known empty domains, duplicate values and conflicts.
#guard reportConfigs.all (fun a => reportConfigs.all (fun b =>
  reportConfigs.all (fun c =>
    let before := (makeReports 0 0 a).append (makeReports 1 1 b)
    let after := makeReports 0 2 c
    [fun _ _ => true,fun src _ => src == 0,fun _ event => event != 1,fun _ _ => false].all
      (testAppend before after))))

#guard testAppend (⟨[],[],[]⟩ : TestReports) (⟨[],[],[]⟩ : TestReports) (fun _ _ => true)

-- Reusing a table selected under another approval policy is invalid:
-- the raw importer can carry a fact, but the new projection has revoked it.
#guard
  let before := makeReports 0 0 (some 1,none,none)
  match before.project (fun _ _ => true),before.project (fun _ _ => false) with
  | .ok old,.ok changed =>
    old.state.free () == some 1 && changed.state.free () == none &&
      !(projectionEq (.ok old) (.ok changed))
  | _,_ => false

-- A previously refused prefix is not an incremental cache. A new free
-- refusal takes precedence over an old atom refusal under full replay.
#guard
  let before := (makeReports 0 0 (some 0,none,some false)).append (makeReports 1 1 (some 0,none,some true))
  let after := makeReports 0 2 (some 1,none,none)
  match before.project (fun _ _ => true),(before.append after).project (fun _ _ => true) with
  | .error (.atom k),.error (.free _) => decide (k = reportAtom)
  | _,_ => false

/-- Check equality of the known facts with a list of admitted records.
Both directions are necessary: no new incompatible or additional fact,
and no existing fact left without support. Duplicates and order do not
matter to the semantic projection, but the original reports remain evidence. -/
def factsMatchRows {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (rows : List (K × A)) : Bool :=
  rows.all (fun row => decide (facts.read row.1 = some row.2)) &&
    facts.rows.all (fun row => decide (row ∈ rows))

theorem facts_match_rows_iff {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (rows : List (K × A)) :
    factsMatchRows facts rows = true ↔
      ∀ key value, facts.read key = some value ↔ (key,value) ∈ rows := by
  simp only [factsMatchRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h key value
    exact ⟨fun known => h.2 (key,value) ((checked_facts_read_iff facts key value).1 known),
      fun mem => h.1 (key,value) mem⟩
  · intro h
    exact ⟨fun row mem => (h row.1 row.2).2 (by simpa using mem),
      fun row mem => (h row.1 row.2).1
        ((checked_facts_read_iff facts row.1 row.2).2 (by simpa using mem))⟩

/-- Validate an existing semantic table against the current selection
without building another certified table. This is semantic equality,
not validation of source identity, order of records or exact replay proof. -/
def reportProjectionMatches {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A) : Bool :=
  factsMatchRows facts (selectedRows approve reports)

theorem report_projection_matches_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A) :
    reportProjectionMatches approve reports facts = true ↔
      ∀ key value, facts.read key = some value ↔ supports approve reports key value := by
  simp only [reportProjectionMatches,facts_match_rows_iff,selected_rows_exact]

private theorem option_same_of_known {A : Type u} (a b : Option A)
    (h : ∀ value, a = some value ↔ b = some value) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some value => have impossible := (h value).2 rfl; contradiction
  | some value => exact ((h value).1 rfl).symm

theorem report_projection_matches_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A) :
    reportProjectionMatches approve reports facts = true ↔
      ∃ result, projectReports approve reports = .ok result ∧
        ∀ key, facts.read key = result.read key := by
  rw [report_projection_matches_exact]
  constructor
  · intro matched
    have consistent : ∀ key a b, supports approve reports key a → supports approve reports key b → a = b := by
      intro key a b ha hb
      exact Option.some.inj (((matched key a).2 ha).symm.trans ((matched key b).2 hb))
    obtain ⟨result,accepted⟩ := (project_reports_acceptance_iff approve reports).2 consistent
    exact ⟨result,accepted,fun key => option_same_of_known _ _ (fun value =>
      (matched key value).trans (project_reports_exact approve reports result accepted key value).symm)⟩
  · rintro ⟨result,accepted,same⟩ key value
    rw [same]
    exact project_reports_exact approve reports result accepted key value

section SelectionRevision

variable {S : Type s} {I : Type i} {E : Type u} {V : Type v}
  {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

/-- Decide whether a revised selection has exactly the same known
semantic state. A true result is not a proof that the old certified rows
are the exact current replay or that supporting evidence stayed unchanged. -/
def ReportedKnowledge.selectionMatches (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts : FiniteKnowledge E V R F D) : Bool :=
  reportProjectionMatches approve reports.free facts.free &&
    (reportProjectionMatches approve reports.domains facts.domains &&
      reportProjectionMatches approve reports.atoms facts.atoms)

theorem reported_selection_matches_exact (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts : FiniteKnowledge E V R F D) :
    reports.selectionMatches approve facts = true ↔
      (∀ key value, facts.state.free key = some value ↔ supports approve reports.free key value) ∧
      (∀ key args value, facts.state.domains key args = some value ↔
        supports approve reports.domains (key,args) value) ∧
      (∀ key value, facts.state.model key = some value ↔ supports approve reports.atoms key value) := by
  simp only [ReportedKnowledge.selectionMatches,Bool.and_eq_true,report_projection_matches_exact,
    FiniteKnowledge.state]
  constructor
  · rintro ⟨f,d,a⟩
    exact ⟨f,fun key args => d (key,args),a⟩
  · rintro ⟨f,d,a⟩
    exact ⟨f,fun key => d key.1 key.2,a⟩

/-- Necessary and sufficient for an accepted full replay with equal
semantic state. The accepted finite row order may differ even when
every formula evaluation is unchanged. -/
theorem reported_selection_matches_iff (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts : FiniteKnowledge E V R F D) :
    reports.selectionMatches approve facts = true ↔
      ∃ result, reports.project approve = .ok result ∧ facts.state = result.state := by
  constructor
  · intro matched
    have stores : reportProjectionMatches approve reports.free facts.free = true ∧
        reportProjectionMatches approve reports.domains facts.domains = true ∧
        reportProjectionMatches approve reports.atoms facts.atoms = true := by
      simpa only [ReportedKnowledge.selectionMatches,Bool.and_eq_true] using matched
    obtain ⟨f,hf,sf⟩ := (report_projection_matches_iff approve reports.free facts.free).1 stores.1
    obtain ⟨d,hd,sd⟩ := (report_projection_matches_iff approve reports.domains facts.domains).1 stores.2.1
    obtain ⟨a,ha,sa⟩ := (report_projection_matches_iff approve reports.atoms facts.atoms).1 stores.2.2
    let result : FiniteKnowledge E V R F D := ⟨f,d,a⟩
    have ok : reports.project approve = .ok result := by
      unfold projectReports CheckedFacts.fromRecords at hf hd ha
      simp only [ReportedKnowledge.project,FiniteKnowledge.fromRecords,FiniteKnowledge.ingest,FiniteKnowledge.empty,
        hf,hd,ha,result]
    refine ⟨result,ok,?_⟩
    change KnowledgeState.mk facts.free.read (fun key args => facts.domains.read (key,args)) facts.atoms.read =
      KnowledgeState.mk f.read (fun key args => d.read (key,args)) a.read
    simp only [KnowledgeState.mk.injEq]
    exact ⟨funext sf,funext (fun key => funext (fun args => sd (key,args))),funext sa⟩
  · rintro ⟨result,accepted,same⟩
    apply (reported_selection_matches_exact reports approve facts).2
    rw [same]
    exact reported_knowledge_exact reports approve result accepted

theorem reported_selection_matches_eval (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts result : FiniteKnowledge E V R F D)
    (matched : reports.selectionMatches approve facts = true)
    (accepted : reports.project approve = .ok result)
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) :
    formula.eval bound facts.state.free facts.state.domains facts.state.model =
      formula.eval bound result.state.free result.state.domains result.state.model := by
  obtain ⟨other,ok,same⟩ := (reported_selection_matches_iff reports approve facts).1 matched
  have eq := ok.symm.trans accepted
  cases eq
  rw [same]

end SelectionRevision

private def revisionCheck (reports : TestReports) (old new : Nat → Nat → Bool) : Bool :=
  match reports.project old with
  | .error _ => true
  | .ok facts =>
    let expected := match reports.project new with
      | .error _ => false
      | .ok current => facts.state.free () == current.state.free () &&
          facts.state.domains () [] == current.state.domains () [] &&
          facts.state.model reportAtom == current.state.model reportAtom
    reports.selectionMatches new facts == expected

private def revisionPolicies : List (Nat → Nat → Bool) :=
  [fun _ _ => true,fun src _ => src == 0,fun src _ => src == 1,fun _ _ => false]

-- Two reports, all ordered selection-policy pairs with accepted caches.
#guard reportConfigs.all (fun a => reportConfigs.all (fun b =>
  let reports := (makeReports 0 0 a).append (makeReports 1 1 b)
  revisionPolicies.all (fun old => revisionPolicies.all (revisionCheck reports old))))

-- A different supporting event can replace a revoked one without changing
-- semantic facts, but a conflicting new selected event must be rejected.
#guard reportConfigs.all (fun a => reportConfigs.all (fun b =>
  reportConfigs.all (fun c =>
    let reports := ((makeReports 0 0 a).append (makeReports 1 1 b)).append (makeReports 0 2 c)
    revisionCheck reports (fun _ event => event != 2) (fun _ event => event != 0))))

-- Same values, different first-seen ordering: semantic equality does NOT
-- certify the old table as precisely the new replay.
#guard
  let reports : List (FactReport Nat Nat Nat Nat) :=
    [⟨0,0,0,some 7⟩,⟨0,1,1,some 8⟩,⟨0,2,0,some 7⟩]
  match projectReports (fun _ event => event != 2) reports,
      projectReports (fun _ event => event != 0) reports with
  | .ok old,.ok changed =>
    reportProjectionMatches (fun _ event => event != 0) reports old &&
      old.rows != changed.rows && old.read 0 == changed.read 0 && old.read 1 == changed.read 1
  | _,_ => false

-- Both directions are required: removal of a last support, addition of
-- a new fact or a changed value cannot masquerade as an unchanged table.
#guard
  let reports := makeReports 0 0 (some 0,none,none)
  match reports.project (fun _ _ => true) with
  | .error _ => false
  | .ok old =>
    !(reports.selectionMatches (fun _ _ => false) old) &&
      !((reports.append (makeReports 0 1 (none,some [],none))).selectionMatches (fun _ _ => true) old) &&
      !((reports.append (makeReports 0 1 (some 1,none,none))).selectionMatches (fun _ _ => true) old) &&
      (reports.append (makeReports 1 1 (some 0,none,none))).selectionMatches (fun src _ => src == 1) old

/-- Explain a mismatch against an existing table, not a conflict of
the new selection with itself. Row order is not semantic information. -/
inductive SelectionMismatch (K : Type k) (A : Type u) where
  | newKnown (key : K) (value : A)
  | differentKnown (key : K) (previous admitted : A)
  | unsupported (key : K) (previous : A)
  deriving DecidableEq, Repr

/-- Prefer the first admitted record inconsistent with the cached table
in supplied order; otherwise report the first cached record with no selected
support. This is one witness, not a complete list or a minimum repair. -/
def diagnoseRows {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (rows : List (K × A)) : Option (SelectionMismatch K A) :=
  match rows.find? (fun row => decide (facts.read row.1 ≠ some row.2)) with
  | some (key,value) =>
    match facts.read key with
    | none => some (.newKnown key value)
    | some old => some (.differentKnown key old value)
  | none =>
    match facts.rows.find? (fun row => decide (row ∉ rows)) with
    | none => none
    | some (key,old) => some (.unsupported key old)

theorem diagnose_rows_none_iff {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (rows : List (K × A)) :
    diagnoseRows facts rows = none ↔ factsMatchRows facts rows = true := by
  have added : (rows.find? (fun row => decide (facts.read row.1 ≠ some row.2)) = none) ↔
      ∀ row ∈ rows, facts.read row.1 = some row.2 := by
    simp [List.find?_eq_none]
  have lost : (facts.rows.find? (fun row => decide (row ∉ rows)) = none) ↔
      ∀ row ∈ facts.rows, row ∈ rows := by
    simp [List.find?_eq_none]
  simp only [factsMatchRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,← added,← lost]
  cases h : rows.find? (fun row => decide (facts.read row.1 ≠ some row.2)) with
  | none =>
    cases t : facts.rows.find? (fun row => decide (row ∉ rows)) with
    | none => simp only [diagnoseRows,h,t] <;> simp
    | some row =>
      rcases row with ⟨key,value⟩
      simp only [diagnoseRows,h,t] <;> simp
  | some row =>
    rcases row with ⟨key,value⟩
    cases known : facts.read key <;> simp only [diagnoseRows,h,known] <;> simp

def rowMismatchWitness {K : Type k} {A : Type u} [DecidableEq K]
    (facts : CheckedFacts K A) (rows : List (K × A)) : SelectionMismatch K A → Prop
  | .newKnown key value => (key,value) ∈ rows ∧ facts.read key = none
  | .differentKnown key previous admitted =>
    (key,admitted) ∈ rows ∧ facts.read key = some previous ∧ previous ≠ admitted
  | .unsupported key previous => facts.read key = some previous ∧ (key,previous) ∉ rows

theorem diagnose_rows_sound {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (rows : List (K × A)) (reason : SelectionMismatch K A)
    (found : diagnoseRows facts rows = some reason) : rowMismatchWitness facts rows reason := by
  cases h : rows.find? (fun row => decide (facts.read row.1 ≠ some row.2)) with
  | some row =>
    rcases row with ⟨key,value⟩
    have mem := List.mem_of_find?_eq_some h
    have neq : facts.read key ≠ some value := by simpa using List.find?_some h
    cases known : facts.read key with
    | none =>
      simp only [diagnoseRows,h,known,Option.some.injEq] at found
      subst reason
      exact ⟨mem,known⟩
    | some old =>
      simp only [diagnoseRows,h,known,Option.some.injEq] at found
      subst reason
      exact ⟨mem,known,fun eq => neq (known.trans (congrArg some eq))⟩
  | none =>
    cases t : facts.rows.find? (fun row => decide (row ∉ rows)) with
    | none =>
      simp only [diagnoseRows,h,t] at found
      contradiction
    | some row =>
      rcases row with ⟨key,value⟩
      simp only [diagnoseRows,h,t,Option.some.injEq] at found
      subst reason
      exact ⟨(checked_facts_read_iff facts key value).2 (List.mem_of_find?_eq_some t),
        by simpa using List.find?_some t⟩

def diagnoseReportProjection {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A) :
    Option (SelectionMismatch K A) :=
  diagnoseRows facts (selectedRows approve reports)

def reportMismatchWitness {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A) :
    SelectionMismatch K A → Prop
  | .newKnown key value => supports approve reports key value ∧ facts.read key = none
  | .differentKnown key previous admitted =>
    supports approve reports key admitted ∧ facts.read key = some previous ∧ previous ≠ admitted
  | .unsupported key previous => facts.read key = some previous ∧ ¬ supports approve reports key previous

theorem diagnose_report_projection_none_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A) :
    diagnoseReportProjection approve reports facts = none ↔
      reportProjectionMatches approve reports facts = true :=
  diagnose_rows_none_iff facts (selectedRows approve reports)

theorem diagnose_report_projection_sound {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (facts : CheckedFacts K A)
    (reason : SelectionMismatch K A) (found : diagnoseReportProjection approve reports facts = some reason) :
    reportMismatchWitness approve reports facts reason := by
  have h := diagnose_rows_sound facts (selectedRows approve reports) reason found
  cases reason <;> simpa only [rowMismatchWitness,reportMismatchWitness,selected_rows_exact] using h

/-- Preserve the store and full key in a selection mismatch. A previous
known value is not a second newly admitted report; it may lack all current
support, even when the new projection is consistent. -/
inductive KnowledgeSelectionMismatch (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  | free (reason : SelectionMismatch V E)
  | domain (reason : SelectionMismatch (D × List E) (List E))
  | atom (reason : SelectionMismatch (Atom E R F) Bool)

section SelectionDiagnostics

variable {S : Type s} {I : Type i} {E : Type u} {V : Type v}
  {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

def ReportedKnowledge.diagnoseSelection (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts : FiniteKnowledge E V R F D) :
    Option (KnowledgeSelectionMismatch E V R F D) :=
  match diagnoseReportProjection approve reports.free facts.free with
  | some reason => some (.free reason)
  | none =>
    match diagnoseReportProjection approve reports.domains facts.domains with
    | some reason => some (.domain reason)
    | none =>
      match diagnoseReportProjection approve reports.atoms facts.atoms with
      | some reason => some (.atom reason)
      | none => none

theorem reported_diagnose_selection_none_iff (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts : FiniteKnowledge E V R F D) :
    reports.diagnoseSelection approve facts = none ↔ reports.selectionMatches approve facts = true := by
  simp only [ReportedKnowledge.selectionMatches,Bool.and_eq_true,← diagnose_report_projection_none_iff]
  cases hf : diagnoseReportProjection approve reports.free facts.free <;>
    cases hd : diagnoseReportProjection approve reports.domains facts.domains <;>
    cases ha : diagnoseReportProjection approve reports.atoms facts.atoms <;>
    simp [ReportedKnowledge.diagnoseSelection,hf,hd,ha]

theorem reported_diagnose_selection_sound (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (reason : KnowledgeSelectionMismatch E V R F D)
    (found : reports.diagnoseSelection approve facts = some reason) :
    match reason with
    | .free r => reportMismatchWitness approve reports.free facts.free r
    | .domain r => reportMismatchWitness approve reports.domains facts.domains r
    | .atom r => reportMismatchWitness approve reports.atoms facts.atoms r := by
  cases hf : diagnoseReportProjection approve reports.free facts.free with
  | some r =>
    simp [ReportedKnowledge.diagnoseSelection,hf] at found
    subst reason
    exact diagnose_report_projection_sound approve reports.free facts.free r hf
  | none =>
    cases hd : diagnoseReportProjection approve reports.domains facts.domains with
    | some r =>
      simp [ReportedKnowledge.diagnoseSelection,hf,hd] at found
      subst reason
      exact diagnose_report_projection_sound approve reports.domains facts.domains r hd
    | none =>
      cases ha : diagnoseReportProjection approve reports.atoms facts.atoms with
      | some r =>
        simp [ReportedKnowledge.diagnoseSelection,hf,hd,ha] at found
        subst reason
        exact diagnose_report_projection_sound approve reports.atoms facts.atoms r ha
      | none => simp [ReportedKnowledge.diagnoseSelection,hf,hd,ha] at found

theorem reported_diagnose_selection_no_equal_state (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (reason : KnowledgeSelectionMismatch E V R F D)
    (found : reports.diagnoseSelection approve facts = some reason) :
    ¬ ∃ result, reports.project approve = .ok result ∧ facts.state = result.state := by
  intro h
  have matched := (reported_selection_matches_iff reports approve facts).2 h
  have absent := (reported_diagnose_selection_none_iff reports approve facts).2 matched
  rw [found] at absent
  contradiction

end SelectionDiagnostics

private def diagnosticRevisionCheck (reports : TestReports) (old new : Nat → Nat → Bool) : Bool :=
  match reports.project old with
  | .error _ => true
  | .ok facts =>
    (reports.diagnoseSelection new facts).isNone == reports.selectionMatches new facts

#guard reportConfigs.all (fun a => reportConfigs.all (fun b =>
  let reports := (makeReports 0 0 a).append (makeReports 1 1 b)
  revisionPolicies.all (fun old => revisionPolicies.all (diagnosticRevisionCheck reports old))))

#guard reportConfigs.all (fun a => reportConfigs.all (fun b =>
  reportConfigs.all (fun c =>
    let reports := ((makeReports 0 0 a).append (makeReports 1 1 b)).append (makeReports 0 2 c)
    diagnosticRevisionCheck reports (fun _ event => event != 2) (fun _ event => event != 0))))

-- Old value 7 and newly accepted value 8 may disagree while the new
-- projection is accepted without conflict. Removing support is different.
#guard
  let reports : List (FactReport Nat Nat Nat Nat) :=
    [⟨0,0,0,some 7⟩,⟨1,1,0,some 8⟩,⟨1,1,1,some 3⟩]
  match projectReports (fun src _ => src == 0) reports,
      projectReports (fun src _ => src == 1) reports with
  | .ok old,.ok changed =>
    decide (diagnoseReportProjection (fun src _ => src == 1) reports old = some (.differentKnown 0 7 8)) &&
      changed.read 0 == some 8 &&
      decide (diagnoseReportProjection (fun _ _ => false) reports old = some (.unsupported 0 7)) &&
      decide (diagnoseReportProjection (fun src _ => src == 1) [⟨1,1,1,some 3⟩] old = some (.newKnown 1 3))
  | _,_ => false

-- Changed supporting event and changed row order, but same semantic facts:
-- no diagnosis is returned.
#guard
  let reports : List (FactReport Nat Nat Nat Nat) :=
    [⟨0,0,0,some 7⟩,⟨0,1,1,some 8⟩,⟨0,2,0,some 7⟩]
  match projectReports (fun _ event => event != 2) reports with
  | .ok facts => (diagnoseReportProjection (fun _ event => event != 0) reports facts).isNone
  | .error _ => false

-- Store-specific witness, including known false distinct from unknown.
#guard
  let reports := (makeReports 0 0 (none,none,some false)).append (makeReports 1 1 (none,none,some true))
  match reports.project (fun src _ => src == 0) with
  | .error _ => false
  | .ok facts =>
    match reports.diagnoseSelection (fun src _ => src == 1) facts with
    | some (.atom (.differentKnown k false true)) => decide (k = reportAtom)
    | _ => false


/-- Existence of a currently selected, known supporting report. Unlike
supportingReports this need not construct the list or visit its suffix
after a match. It is not a count or a source-identity assertion. -/
def hasReportSupport {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (key : K) (value : A) : Bool :=
  reports.any fun r => approve r.source r.event && r.key == key && r.value == some value

theorem has_report_support_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (key : K) (value : A) :
    hasReportSupport approve reports key value = true ↔ supports approve reports key value := by
  simp [hasReportSupport,supports,List.any_eq_true,and_assoc]

/-- Retain the old certified rows in their original order exactly when
their full known answer still has selected support. Never import new
answers here; a caller must establish the appropriate coverage. -/
def CheckedFacts.retainSupported {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (facts : CheckedFacts K A)
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) : CheckedFacts K A :=
  ⟨facts.rows.filter (fun row => hasReportSupport approve reports row.1 row.2),
    List.Pairwise.sublist List.filter_sublist facts.unique⟩

theorem retain_supported_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (facts : CheckedFacts K A)
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    (facts.retainSupported approve reports).read key = some value ↔
      facts.read key = some value ∧ supports approve reports key value := by
  rw [checked_facts_read_iff,checked_facts_read_iff facts]
  simp [CheckedFacts.retainSupported,has_report_support_iff]

/-- A narrower selection cannot introduce a report previously excluded.
Nothing here equates distinct source or event labels, or asserts truth. -/
def SelectionNarrows {S : Type s} {I : Type i} (prior revised : S → I → Bool) : Prop :=
  ∀ source event, revised source event = true → prior source event = true

theorem supports_narrow {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    {prior revised : S → I → Bool} (narrow : SelectionNarrows prior revised)
    (reports : List (FactReport S I K A)) (key : K) (value : A) :
    supports revised reports key value → supports prior reports key value := by
  rintro ⟨report,mem,accepted,keyEq,val⟩
  exact ⟨report,mem,narrow _ _ accepted,keyEq,val⟩

section NarrowSelection

variable {S : Type s} {I : Type i} {E : Type u} {V : Type v}
  {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

/-- Revise the semantic view after a certified narrowing of selection
over the same retained evidence. The proof of semantic equality under
the prior selection and the narrowing proof are erased at runtime.
The old row order is retained, not necessarily the new replay order.
An unknown report does not negate another surviving known support. -/
def ReportedKnowledge.restrictSelection (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (_matched : reports.selectionMatches prior facts = true)
    (_narrow : SelectionNarrows prior revised) : FiniteKnowledge E V R F D :=
  ⟨facts.free.retainSupported revised reports.free,
   facts.domains.retainSupported revised reports.domains,
   facts.atoms.retainSupported revised reports.atoms⟩

theorem reported_restrict_selection_matches (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (matched : reports.selectionMatches prior facts = true)
    (narrow : SelectionNarrows prior revised) :
    reports.selectionMatches revised (reports.restrictSelection prior revised facts matched narrow) = true := by
  have old := (reported_selection_matches_exact reports prior facts).1 matched
  apply (reported_selection_matches_exact reports revised _).2
  refine ⟨?_,?_,?_⟩
  · intro key value
    change (facts.free.retainSupported revised reports.free).read key = some value ↔ _
    rw [retain_supported_exact,show facts.free.read key = some value ↔ supports prior reports.free key value from old.1 key value]
    exact ⟨And.right,fun h => ⟨supports_narrow narrow _ _ _ h,h⟩⟩
  · intro key args value
    change (facts.domains.retainSupported revised reports.domains).read (key,args) = some value ↔ _
    rw [retain_supported_exact,show facts.domains.read (key,args) = some value ↔ supports prior reports.domains (key,args) value from old.2.1 key args value]
    exact ⟨And.right,fun h => ⟨supports_narrow narrow _ _ _ h,h⟩⟩
  · intro key value
    change (facts.atoms.retainSupported revised reports.atoms).read key = some value ↔ _
    rw [retain_supported_exact,show facts.atoms.read key = some value ↔ supports prior reports.atoms key value from old.2.2 key value]
    exact ⟨And.right,fun h => ⟨supports_narrow narrow _ _ _ h,h⟩⟩

/-- A fresh narrowed replay is accepted and has exactly the same state;
its physical row order need not match the retained table. -/
theorem reported_restrict_selection_replay (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (matched : reports.selectionMatches prior facts = true)
    (narrow : SelectionNarrows prior revised) :
    ∃ replay, reports.project revised = .ok replay ∧
      (reports.restrictSelection prior revised facts matched narrow).state = replay.state :=
  (reported_selection_matches_iff reports revised _).1
    (reported_restrict_selection_matches reports prior revised facts matched narrow)

/-- Narrowing may lose previously decisive information, but cannot
introduce a different known answer when using the same evidence. -/
theorem reported_restrict_selection_refines (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (matched : reports.selectionMatches prior facts = true)
    (narrow : SelectionNarrows prior revised) :
    let restricted := reports.restrictSelection prior revised facts matched narrow
    SemanticRefines restricted.state.free facts.state.free
      restricted.state.domains facts.state.domains restricted.state.model facts.state.model := by
  refine ⟨?_,?_,?_⟩
  · intro key value known
    exact ((retain_supported_exact facts.free revised reports.free key value).1 known).1
  · intro key args value known
    exact ((retain_supported_exact facts.domains revised reports.domains (key,args) value).1 known).1
  · intro key value known
    exact ((retain_supported_exact facts.atoms revised reports.atoms key value).1 known).1

end NarrowSelection

private def narrowingCheck (reports : TestReports) (prior mask : Nat → Nat → Bool) : Bool :=
  let revised := fun src event => prior src event && mask src event
  match oldOk : reports.project prior with
  | .error _ => true
  | .ok facts =>
    let restricted := reports.restrictSelection prior revised facts
      ((reported_selection_matches_iff reports prior facts).2 ⟨facts,oldOk,rfl⟩)
      (by intro src event h
          have both : prior src event = true ∧ mask src event = true := by
            simpa only [revised,Bool.and_eq_true] using h
          exact both.1)
    match reports.project revised with
    | .error _ => false
    | .ok fresh =>
      restricted.state.free () == fresh.state.free () &&
      restricted.state.domains () [] == fresh.state.domains () [] &&
      restricted.state.model reportAtom == fresh.state.model reportAtom &&
      reports.selectionMatches revised restricted &&
      restricted.free.rows.all (fun r => decide (r ∈ facts.free.rows)) &&
      restricted.domains.rows.all (fun r => decide (r ∈ facts.domains.rows)) &&
      restricted.atoms.rows.all (fun r => decide (r ∈ facts.atoms.rows))

private def narrowMasks : List (Nat → Nat → Bool) :=
  [fun _ _ => true,fun src _ => src == 0,fun _ event => event != 0,
   fun _ event => event != 1,fun _ event => event != 2,fun _ _ => false]

#guard reportConfigs.all fun a => reportConfigs.all fun b =>
  let reports := (makeReports 0 0 a).append (makeReports 1 1 b)
  revisionPolicies.all fun prior => narrowMasks.all (narrowingCheck reports prior)

#guard reportConfigs.all fun a => reportConfigs.all fun b => reportConfigs.all fun c =>
  let reports := ((makeReports 0 0 a).append (makeReports 1 1 b)).append (makeReports 0 2 c)
  narrowingCheck reports (fun _ _ => true) (fun _ e => e != 0)

-- The retained row order may differ from that of the fresh replay:
-- the surviving support for key 0 appears after key 1.
#guard
  let evidence : List (FactReport Nat Nat Nat Nat) :=
    [⟨0,0,0,some 7⟩,⟨0,1,1,some 8⟩,⟨0,2,0,some 7⟩,⟨0,3,1,none⟩]
  match projectReports (fun _ _ => true) evidence,
      projectReports (fun _ e => e != 0) evidence with
  | .ok old,.ok fresh =>
    let retained := old.retainSupported (fun _ e => e != 0) evidence
    retained.rows == old.rows && retained.rows != fresh.rows &&
      retained.read 0 == fresh.read 0 && retained.read 1 == fresh.read 1
  | _,_ => false

-- Last support withdrawal versus duplicate survival, known empty domain
-- and known false are preserved as values, not collapsed to unknown.
#guard narrowingCheck
  ((makeReports 0 0 (some 0,some [],some false)).append (makeReports 1 1 (none,some [],some false)))
  (fun _ _ => true) (fun _ e => e == 1)
#guard narrowingCheck (makeReports 0 0 (some 0,some [],some false))
  (fun _ _ => true) (fun _ _ => false)


/-- The selected row list carries exactly the same membership test as
the direct, potentially short-circuiting scan of the original evidence. -/
theorem has_report_support_selected_rows {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (approve : S → I → Bool)
    (reports : List (FactReport S I K A)) (key : K) (value : A) :
    hasReportSupport approve reports key value = decide ((key,value) ∈ selectedRows approve reports) := by
  cases h : hasReportSupport approve reports key value with
  | true =>
    have inside := (selected_rows_exact approve reports key value).2
      ((has_report_support_iff approve reports key value).1 h)
    simp [inside]
  | false =>
    have absent : (key,value) ∉ selectedRows approve reports := by
      intro inside
      have present := (has_report_support_iff approve reports key value).2
        ((selected_rows_exact approve reports key value).1 inside)
      simp [h] at present
    simp [absent]

/-- Alternative stable-order restriction: select the known report rows
once, then filter the old certified rows by membership. This avoids
repeated evaluation of the selection predicate on rejected reports.
Duplicates in selected rows do not affect retained membership. It does
allocate an intermediate list and may be slower for early support. -/
def CheckedFacts.retainSupportedMaterialized {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (facts : CheckedFacts K A)
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) : CheckedFacts K A :=
  let selected := selectedRows approve reports
  ⟨facts.rows.filter (fun row => decide (row ∈ selected)),
    List.Pairwise.sublist List.filter_sublist facts.unique⟩

theorem retain_supported_materialized_eq {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (facts : CheckedFacts K A)
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) :
    facts.retainSupportedMaterialized approve reports = facts.retainSupported approve reports := by
  have predicateEq :
      (fun row : K × A => hasReportSupport approve reports row.1 row.2) =
      (fun row : K × A => decide (row ∈ selectedRows approve reports)) := by
    funext row
    rcases row with ⟨key,value⟩
    exact has_report_support_selected_rows approve reports key value
  simp only [CheckedFacts.retainSupportedMaterialized,CheckedFacts.retainSupported,predicateEq]

section MaterializedRestriction

variable {S : Type s} {I : Type i} {E : Type u} {V : Type v}
  {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

/-- Use materialized selection for all three stores. The caller chooses
this path explicitly; no heuristic or change to restrictSelection or
project. Same proof requirements and exact old retained row order. -/
def ReportedKnowledge.restrictSelectionMaterialized
    (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (_matched : reports.selectionMatches prior facts = true)
    (_narrow : SelectionNarrows prior revised) : FiniteKnowledge E V R F D :=
  ⟨facts.free.retainSupportedMaterialized revised reports.free,
   facts.domains.retainSupportedMaterialized revised reports.domains,
   facts.atoms.retainSupportedMaterialized revised reports.atoms⟩

/-- Literal equality of the certified result, including row order.
This is stronger than equality of their semantic read functions. -/
theorem reported_restrict_selection_materialized_eq
    (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (matched : reports.selectionMatches prior facts = true)
    (narrow : SelectionNarrows prior revised) :
    reports.restrictSelectionMaterialized prior revised facts matched narrow =
      reports.restrictSelection prior revised facts matched narrow := by
  simp only [ReportedKnowledge.restrictSelectionMaterialized,ReportedKnowledge.restrictSelection,
    retain_supported_materialized_eq]

theorem reported_materialized_restriction_matches
    (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (matched : reports.selectionMatches prior facts = true)
    (narrow : SelectionNarrows prior revised) :
    reports.selectionMatches revised (reports.restrictSelectionMaterialized prior revised facts matched narrow) = true := by
  rw [reported_restrict_selection_materialized_eq]
  exact reported_restrict_selection_matches reports prior revised facts matched narrow

theorem reported_materialized_restriction_replay
    (reports : ReportedKnowledge S I E V R F D)
    (prior revised : S → I → Bool) (facts : FiniteKnowledge E V R F D)
    (matched : reports.selectionMatches prior facts = true)
    (narrow : SelectionNarrows prior revised) :
    ∃ replay, reports.project revised = .ok replay ∧
      (reports.restrictSelectionMaterialized prior revised facts matched narrow).state = replay.state := by
  rw [reported_restrict_selection_materialized_eq]
  exact reported_restrict_selection_replay reports prior revised facts matched narrow

end MaterializedRestriction

private def materializedRestrictionCheck (reports : TestReports) (prior mask : Nat → Nat → Bool) : Bool :=
  let revised := fun src event => prior src event && mask src event
  match oldOk : reports.project prior with
  | .error _ => true
  | .ok facts =>
    let matched := (reported_selection_matches_iff reports prior facts).2 ⟨facts,oldOk,rfl⟩
    have narrow : SelectionNarrows prior revised := by
      intro src event h
      have both : prior src event = true ∧ mask src event = true := by
        simpa only [revised,Bool.and_eq_true] using h
      exact both.1
    let direct := reports.restrictSelection prior revised facts matched narrow
    let materialized := reports.restrictSelectionMaterialized prior revised facts matched narrow
    direct.free.rows == materialized.free.rows &&
      direct.domains.rows == materialized.domains.rows &&
      decide (direct.atoms.rows = materialized.atoms.rows) &&
      reports.selectionMatches revised materialized

#guard reportConfigs.all fun a => reportConfigs.all fun b =>
  let reports := (makeReports 0 0 a).append (makeReports 1 1 b)
  revisionPolicies.all fun prior => narrowMasks.all (materializedRestrictionCheck reports prior)

#guard reportConfigs.all fun a => reportConfigs.all fun b => reportConfigs.all fun c =>
  let reports := ((makeReports 0 0 a).append (makeReports 1 1 b)).append (makeReports 0 2 c)
  materializedRestrictionCheck reports (fun _ _ => true) (fun _ e => e != 0)

-- Multi-key ordering, surviving duplicates, absence and mismatching
-- known reports. This local filter has no authority to import new facts,
-- even when called independently of the narrowed full-view operation.
#guard
  let evidence : List (FactReport Nat Nat Nat Nat) :=
    [⟨0,0,0,some 7⟩,⟨0,1,1,some 8⟩,⟨0,2,0,some 7⟩,⟨0,3,1,none⟩]
  match projectReports (fun _ _ => true) evidence,
      projectReports (fun _ e => e != 0) evidence with
  | .ok old,.ok fresh =>
    let retained := old.retainSupportedMaterialized (fun _ e => e != 0) evidence
    retained.rows == (old.retainSupported (fun _ e => e != 0) evidence).rows &&
      retained.rows == old.rows && retained.rows != fresh.rows &&
      (old.retainSupportedMaterialized (fun _ _ => false) evidence).rows.isEmpty &&
      (old.retainSupportedMaterialized (fun _ _ => true) [⟨0,4,0,some 9⟩,⟨0,5,2,some 3⟩]).rows.isEmpty
  | _,_ => false

#guard materializedRestrictionCheck
  ((makeReports 0 0 (some 0,some [],some false)).append (makeReports 1 1 (none,some [],some false)))
  (fun _ _ => true) (fun _ e => e == 1)
#guard materializedRestrictionCheck (makeReports 0 0 (some 0,some [],some false))
  (fun _ _ => true) (fun _ _ => false)


/-- Keep exactly those old certified rows which belong to the supplied
new selected row list, preserving their relative order. No assumption
about the origin or age of the old table is needed. -/
def CheckedFacts.retainRows {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (selected : List (K × A)) : CheckedFacts K A :=
  ⟨facts.rows.filter (fun row => decide (row ∈ selected)),
    List.Pairwise.sublist List.filter_sublist facts.unique⟩

/-- Revise an arbitrary certified table using only the currently
selected known rows. Drop all unsupported old answers first, then
ingest only rows not already retained. Refuse genuine incompatibility
without returning a partial state. A retained answer may cause an
earlier refusal than a fresh replay, so the first conflict key can
differ. The remaining old rows keep their order as a suffix. -/
def CheckedFacts.reviseRows {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (selected : List (K × A)) : Except K (CheckedFacts K A) :=
  let retained := facts.retainRows selected
  retained.ingest (selected.filter fun row => decide (row ∉ retained.rows))

private theorem revision_rows_union {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (selected : List (K × A)) (row : K × A) :
    row ∈ (facts.retainRows selected).rows ++
        selected.filter (fun x => decide (x ∉ (facts.retainRows selected).rows)) ↔ row ∈ selected := by
  simp only [CheckedFacts.retainRows,List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases old : row ∈ facts.rows <;> by_cases current : row ∈ selected <;> simp [old,current]

theorem revise_rows_exact {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts result : CheckedFacts K A) (selected : List (K × A))
    (accepted : facts.reviseRows selected = .ok result) (key : K) (value : A) :
    result.read key = some value ↔ (key,value) ∈ selected := by
  rw [checked_facts_read_iff]
  unfold CheckedFacts.reviseRows at accepted
  rw [ingest_fact_members _ _ _ accepted (key,value)]
  exact (by rw [← List.mem_append]; exact revision_rows_union facts selected (key,value))

theorem revise_rows_conflict {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (selected : List (K × A)) (key : K)
    (refused : facts.reviseRows selected = .error key) :
    ∃ a b, a ≠ b ∧ (key,a) ∈ selected ∧ (key,b) ∈ selected := by
  unfold CheckedFacts.reviseRows at refused
  obtain ⟨a,b,ne,ha,hb⟩ := ingest_fact_conflict _ _ _ refused
  exact ⟨a,b,ne,(revision_rows_union facts selected (key,a)).1 ha,
    (revision_rows_union facts selected (key,b)).1 hb⟩

theorem revise_rows_acceptance_iff {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts : CheckedFacts K A) (selected : List (K × A)) :
    (∃ result, facts.reviseRows selected = .ok result) ↔
      (∃ result, CheckedFacts.fromRecords selected = .ok result) := by
  rw [from_records_no_conflicts]
  constructor
  · rintro ⟨result,accepted⟩ key a b ha hb
    exact Option.some.inj (((revise_rows_exact facts result selected accepted key a).2 ha).symm.trans
      ((revise_rows_exact facts result selected accepted key b).2 hb))
  · intro consistent
    cases found : facts.reviseRows selected with
    | ok result => exact ⟨result,rfl⟩
    | error key =>
      obtain ⟨a,b,ne,ha,hb⟩ := revise_rows_conflict facts selected key found
      exact False.elim (ne (consistent key a b ha hb))

private theorem insert_keeps_suffix {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts result : CheckedFacts K A) (entry : K × A)
    (accepted : facts.insert entry = .ok result) :
    ∃ added : List (K × A), result.rows = added ++ facts.rows := by
  unfold CheckedFacts.insert at accepted
  split at accepted
  · cases accepted
    exact ⟨[entry],rfl⟩
  · split at accepted
    · cases accepted
      exact ⟨[],rfl⟩
    · contradiction

private theorem ingest_keeps_suffix {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts result : CheckedFacts K A) (rows : List (K × A))
    (accepted : facts.ingest rows = .ok result) :
    ∃ added : List (K × A), result.rows = added ++ facts.rows := by
  induction rows generalizing facts result with
  | nil =>
    simp [CheckedFacts.ingest] at accepted
    subst result
    exact ⟨[],rfl⟩
  | cons entry rest ih =>
    cases h : facts.insert entry with
    | error key => simp [CheckedFacts.ingest,h] at accepted
    | ok middle =>
      simp only [CheckedFacts.ingest,h] at accepted
      obtain ⟨pre₁,rows₁⟩ := insert_keeps_suffix facts middle entry h
      obtain ⟨pre₂,rows₂⟩ := ih middle result accepted
      exact ⟨pre₂ ++ pre₁,by rw [rows₂,rows₁,List.append_assoc]⟩

/-- The survivor rows remain the exact suffix of an accepted revision,
in the old order. New genuinely imported keys are prepended. -/
theorem revise_rows_keeps_retained_suffix {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (facts result : CheckedFacts K A) (selected : List (K × A))
    (accepted : facts.reviseRows selected = .ok result) :
    ∃ added : List (K × A), result.rows = added ++ (facts.retainRows selected).rows :=
  ingest_keeps_suffix _ _ _ accepted

section ArbitraryRevision

variable {S : Type s} {I : Type i} {E : Type u} {V : Type v}
  {R : Type w} {F : Type z} {D : Type d}
variable [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]

/-- Rebuild the semantic view after an arbitrary change of selected
evidence, while reusing supported old certified rows. No old policy,
accepted replay or narrowing assumption is required; all surviving
and newly imported answers must have current selected support.
Each store is handled in its usual order, but the first conflict key
inside a store need not equal the fresh-replay diagnostic. -/
def ReportedKnowledge.reviseSelection (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (previous : FiniteKnowledge E V R F D) :
    Except (KnowledgeConflict E V R F D) (FiniteKnowledge E V R F D) :=
  match previous.free.reviseRows (selectedRows approve reports.free) with
  | .error key => .error (.free key)
  | .ok free =>
    match previous.domains.reviseRows (selectedRows approve reports.domains) with
    | .error key => .error (.domain key)
    | .ok domains =>
      match previous.atoms.reviseRows (selectedRows approve reports.atoms) with
      | .error key => .error (.atom key)
      | .ok atoms => .ok ⟨free,domains,atoms⟩

theorem reported_revise_selection_matches (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (previous result : FiniteKnowledge E V R F D)
    (accepted : reports.reviseSelection approve previous = .ok result) :
    reports.selectionMatches approve result = true := by
  cases hf : previous.free.reviseRows (selectedRows approve reports.free) with
  | error key => simp [ReportedKnowledge.reviseSelection,hf] at accepted
  | ok free =>
    cases hd : previous.domains.reviseRows (selectedRows approve reports.domains) with
    | error key => simp [ReportedKnowledge.reviseSelection,hf,hd] at accepted
    | ok domains =>
      cases ha : previous.atoms.reviseRows (selectedRows approve reports.atoms) with
      | error key => simp [ReportedKnowledge.reviseSelection,hf,hd,ha] at accepted
      | ok atoms =>
        simp only [ReportedKnowledge.reviseSelection,hf,hd,ha,Except.ok.injEq] at accepted
        subst result
        apply (reported_selection_matches_exact reports approve _).2
        exact ⟨fun k v => (revise_rows_exact _ _ _ hf k v).trans (selected_rows_exact _ _ _ _),
          fun k args v => (revise_rows_exact _ _ _ hd (k,args) v).trans (selected_rows_exact _ _ _ _),
          fun k v => (revise_rows_exact _ _ _ ha k v).trans (selected_rows_exact _ _ _ _)⟩

theorem reported_revise_selection_conflict (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (previous : FiniteKnowledge E V R F D)
    (conflict : KnowledgeConflict E V R F D)
    (refused : reports.reviseSelection approve previous = .error conflict) :
    match conflict with
    | .free key => ∃ a b, a ≠ b ∧ supports approve reports.free key a ∧ supports approve reports.free key b
    | .domain key => ∃ a b, a ≠ b ∧ supports approve reports.domains key a ∧ supports approve reports.domains key b
    | .atom key => ∃ a b, a ≠ b ∧ supports approve reports.atoms key a ∧ supports approve reports.atoms key b := by
  cases hf : previous.free.reviseRows (selectedRows approve reports.free) with
  | error key =>
    simp [ReportedKnowledge.reviseSelection,hf] at refused
    subst conflict
    obtain ⟨a,b,ne,ha,hb⟩ := revise_rows_conflict _ _ _ hf
    exact ⟨a,b,ne,(selected_rows_exact _ _ _ _).1 ha,(selected_rows_exact _ _ _ _).1 hb⟩
  | ok free =>
    cases hd : previous.domains.reviseRows (selectedRows approve reports.domains) with
    | error key =>
      simp [ReportedKnowledge.reviseSelection,hf,hd] at refused
      subst conflict
      obtain ⟨a,b,ne,ha,hb⟩ := revise_rows_conflict _ _ _ hd
      exact ⟨a,b,ne,(selected_rows_exact _ _ _ _).1 ha,(selected_rows_exact _ _ _ _).1 hb⟩
    | ok domains =>
      cases ha : previous.atoms.reviseRows (selectedRows approve reports.atoms) with
      | error key =>
        simp [ReportedKnowledge.reviseSelection,hf,hd,ha] at refused
        subst conflict
        obtain ⟨a,b,ne,ma,mb⟩ := revise_rows_conflict _ _ _ ha
        exact ⟨a,b,ne,(selected_rows_exact _ _ _ _).1 ma,(selected_rows_exact _ _ _ _).1 mb⟩
      | ok atoms => simp [ReportedKnowledge.reviseSelection,hf,hd,ha] at refused

theorem reported_revise_selection_replay (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (previous result : FiniteKnowledge E V R F D)
    (accepted : reports.reviseSelection approve previous = .ok result) :
    ∃ replay, reports.project approve = .ok replay ∧ result.state = replay.state :=
  (reported_selection_matches_iff reports approve result).1
    (reported_revise_selection_matches reports approve previous result accepted)

theorem reported_revise_selection_acceptance_iff (reports : ReportedKnowledge S I E V R F D)
    (approve : S → I → Bool) (previous : FiniteKnowledge E V R F D) :
    (∃ result, reports.reviseSelection approve previous = .ok result) ↔
      (∃ replay, reports.project approve = .ok replay) := by
  constructor
  · rintro ⟨result,accepted⟩
    obtain ⟨replay,ok,_⟩ := reported_revise_selection_replay reports approve previous result accepted
    exact ⟨replay,ok⟩
  · rintro ⟨replay,ok⟩
    have known := reported_knowledge_exact reports approve replay ok
    cases h : reports.reviseSelection approve previous with
    | ok result => exact ⟨result,rfl⟩
    | error key =>
      have bad := reported_revise_selection_conflict reports approve previous key h
      cases key with
      | free k =>
        obtain ⟨a,b,ne,ha,hb⟩ := bad
        exact False.elim (ne (Option.some.inj (((known.1 k a).2 ha).symm.trans ((known.1 k b).2 hb))))
      | domain k =>
        obtain ⟨a,b,ne,ha,hb⟩ := bad
        exact False.elim (ne (Option.some.inj (((known.2.1 k.1 k.2 a).2 ha).symm.trans ((known.2.1 k.1 k.2 b).2 hb))))
      | atom k =>
        obtain ⟨a,b,ne,ha,hb⟩ := bad
        exact False.elim (ne (Option.some.inj (((known.2.2 k a).2 ha).symm.trans ((known.2.2 k b).2 hb))))

end ArbitraryRevision

private def arbitraryRevisionFrom (reports : TestReports) (revised : Nat → Nat → Bool)
    (facts : TestFinite) : Bool :=
  match reports.project revised,reports.reviseSelection revised facts with
  | .ok expected,.ok actual =>
    actual.state.free () == expected.state.free () &&
    actual.state.domains () [] == expected.state.domains () [] &&
    actual.state.model reportAtom == expected.state.model reportAtom &&
    reports.selectionMatches revised actual
  | .error _,.error _ => true
  | _,_ => false

private def arbitraryRevisionCheck (reports : TestReports) (prior revised : Nat → Nat → Bool) : Bool :=
  match reports.project prior with
  | .error _ => arbitraryRevisionFrom reports revised .empty
  | .ok facts => arbitraryRevisionFrom reports revised facts

#guard reportConfigs.all fun a => reportConfigs.all fun b =>
  let reports := (makeReports 0 0 a).append (makeReports 1 1 b)
  revisionPolicies.all fun prior => revisionPolicies.all (arbitraryRevisionCheck reports prior)

#guard reportConfigs.all fun a => reportConfigs.all fun b => reportConfigs.all fun c =>
  let reports := ((makeReports 0 0 a).append (makeReports 1 1 b)).append (makeReports 0 2 c)
  arbitraryRevisionCheck reports (fun _ event => event != 2) (fun _ event => event != 0)

-- Replacing an old unsupported answer is valid, not a conflict.
-- New keys prepend in first-import order, old surviving rows stay as suffix.
#guard
  match CheckedFacts.fromRecords ([(0,7),(1,8),(2,9)] : List (Nat × Nat)) with
  | .error _ => false
  | .ok old =>
    match old.reviseRows [(1,8),(0,10),(3,11),(1,8)] with
    | .error _ => false
    | .ok result => result.rows == [(3,11),(0,10),(1,8)] &&
      result.read 0 == some 10 && result.read 2 == none

-- Genuine same-store conflict order can differ from fresh replay.
#guard
  match CheckedFacts.fromRecords ([(0,7)] : List (Nat × Nat)) with
  | .error _ => false
  | .ok old =>
    let rows := [(0,8),(1,0),(1,1),(0,7)]
    match CheckedFacts.fromRecords rows,old.reviseRows rows with
    | .error 1,.error 0 => true
    | _,_ => false

#guard arbitraryRevisionCheck
  ((makeReports 0 0 (some 0,some [],some false)).append (makeReports 1 1 (some 1,some [0],some true)))
  (fun src _ => src == 0) (fun src _ => src == 1)
#guard arbitraryRevisionCheck
  ((makeReports 0 0 (some 0,some [],some false)).append (makeReports 1 1 (some 1,some [0],some true)))
  (fun src _ => src == 0) (fun _ _ => true)


private def rememberOrigin {P : Type _} [BEq P]
    (seen : List P) (origin : P) : List P :=
  if seen.any (origin == ·) then seen else origin :: seen

private theorem remember_origin_eq {P : Type _} [DecidableEq P] [BEq P] [LawfulBEq P]
    (seen : List P) (origin : P) :
    rememberOrigin seen origin = (if origin ∈ seen then seen else origin :: seen) := by
  have h : seen.any (origin == ·) = true ↔ origin ∈ seen := by
    constructor
    · intro yes
      obtain ⟨p,mem,eq⟩ := List.any_eq_true.mp yes
      exact (beq_iff_eq.mp eq).symm ▸ mem
    · intro mem
      exact List.any_eq_true.mpr ⟨origin,mem,by simp⟩
  simp [rememberOrigin,h]

private theorem mem_remember_origin {P : Type _} [DecidableEq P]
    (seen : List P) (origin p : P) :
    p ∈ rememberOrigin seen origin ↔ p ∈ seen ∨ p = origin := by
  rw [remember_origin_eq]
  split
  · rename_i h
    constructor
    · exact Or.inl
    · rintro (mem | rfl)
      · exact mem
      · exact h
  · simp [List.mem_cons,or_comm]

private theorem remember_origin_nodup {P : Type _} [DecidableEq P]
    (seen : List P) (origin : P) (unique : seen.Nodup) :
    (rememberOrigin seen origin).Nodup := by
  rw [remember_origin_eq]
  split
  · exact unique
  · rename_i h
    exact List.nodup_cons.mpr ⟨h,unique⟩

private def collectSupportingOrigins {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (key : K) (value : A)
    (seen : List (S × I)) : List (FactReport S I K A) → List (S × I)
  | [] => seen
  | report :: rest =>
    let next := if approve report.source report.event && report.key == key &&
        report.value == some value then rememberOrigin seen (report.source,report.event) else seen
    collectSupportingOrigins approve key value next rest

/-- Distinct (source,event) labels supporting this exact selected known fact,
in the order of first supporting occurrence. Repeated reports with the same
pair are not repeated labels. Neither source nor event labels are authenticated
here, and different pairs are not a count of independent sources or votes.
The original reports, including unknown and incompatible evidence, are unchanged.
This scan does not require the projection of all reports to succeed. -/
def supportingOrigins {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    List (S × I) :=
  (collectSupportingOrigins approve key value [] reports).reverse

private theorem collect_supporting_origins_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A)
    (seen : List (S × I)) :
    collectSupportingOrigins approve key value seen reports =
      (supportingReports approve reports key value).foldl
        (fun acc r => rememberOrigin acc (r.source,r.event)) seen := by
  induction reports generalizing seen with
  | nil => rfl
  | cons r rest ih =>
    by_cases h : (approve r.source r.event && r.key == key && r.value == some value) = true
    · simp [collectSupportingOrigins,supportingReports,h,List.foldl_cons,ih]
    · simp [collectSupportingOrigins,supportingReports,h,ih]

/-- Literal equality with an ordered scan of the filtered supporting reports. -/
theorem supporting_origins_ordered {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    supportingOrigins approve reports key value =
      ((supportingReports approve reports key value).foldl
        (fun (seen : List (S × I)) r =>
          if (r.source,r.event) ∈ seen then seen else (r.source,r.event)::seen) []).reverse := by
  simp only [supportingOrigins,collect_supporting_origins_exact,remember_origin_eq]


private theorem fold_erase_origin_pairs {P : Type _} [DecidableEq P] [BEq P] [LawfulBEq P]
    (pairs seen : List P) :
    (pairs.foldl rememberOrigin seen).reverse =
      List.eraseDupsBy.loop (· == ·) pairs seen := by
  induction pairs generalizing seen with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p ∈ seen
    · have eq : seen.any (p == ·) = true := by
        exact List.any_eq_true.mpr ⟨p,h,by simp⟩
      simp only [List.foldl_cons,remember_origin_eq,h,ite_true,List.eraseDupsBy.loop,eq]
      exact ih seen
    · have eq : seen.any (p == ·) = false := by
        apply List.any_eq_false.mpr
        intro a mem same
        exact h ((beq_iff_eq.mp same).symm ▸ mem)
      simp only [List.foldl_cons,remember_origin_eq,h,ite_false,List.eraseDupsBy.loop,eq]
      exact ih (p::seen)

/-- Identical to materializing supporting reports, projecting their labels,
and keeping the first occurrence of every pair. -/
theorem supporting_origins_erase_dups {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    supportingOrigins approve reports key value =
      ((supportingReports approve reports key value).map
        (fun r => (r.source,r.event))).eraseDups := by
  simp only [supportingOrigins,collect_supporting_origins_exact,List.eraseDups,List.eraseDupsBy]
  rw [← fold_erase_origin_pairs]
  simp only [List.foldl_map]

private theorem mem_fold_origins {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I]
    (reports : List (FactReport S I K A)) (seen : List (S × I)) (origin : S × I) :
    origin ∈ reports.foldl (fun acc r => rememberOrigin acc (r.source,r.event)) seen ↔
      origin ∈ seen ∨ ∃ r ∈ reports, origin = (r.source,r.event) := by
  induction reports generalizing seen with
  | nil => simp
  | cons r rest ih =>
    rw [List.foldl_cons,ih,mem_remember_origin]
    simp only [List.mem_cons]
    constructor
    · rintro ((already | head) | ⟨p,mem,eq⟩)
      · exact Or.inl already
      · exact Or.inr ⟨r,Or.inl rfl,head⟩
      · exact Or.inr ⟨p,Or.inr mem,eq⟩
    · rintro (already | ⟨p,mem,eq⟩)
      · exact Or.inl (Or.inl already)
      · rcases mem with rfl | mem
        · exact Or.inl (Or.inr eq)
        · exact Or.inr ⟨p,mem,eq⟩

private theorem fold_origins_nodup {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I]
    (reports : List (FactReport S I K A)) (seen : List (S × I)) (unique : seen.Nodup) :
    (reports.foldl (fun acc r => rememberOrigin acc (r.source,r.event)) seen).Nodup := by
  induction reports generalizing seen with
  | nil => exact unique
  | cons r rest ih =>
    exact ih _ (remember_origin_nodup seen (r.source,r.event) unique)

/-- A pair is returned exactly when an approved report with this pair
supports the requested whole key and known value. -/
theorem supporting_origins_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A)
    (origin : S × I) :
    origin ∈ supportingOrigins approve reports key value ↔
      ∃ r ∈ reports, approve r.source r.event = true ∧ r.key = key ∧
        r.value = some value ∧ origin = (r.source,r.event) := by
  simp only [supportingOrigins,List.mem_reverse,collect_supporting_origins_exact,mem_fold_origins,
    List.not_mem_nil,false_or,supporting_reports_exact]
  constructor
  · rintro ⟨r,⟨mem,approved,k,v⟩,eq⟩
    exact ⟨r,mem,approved,k,v,eq⟩
  · rintro ⟨r,mem,approved,k,v,eq⟩
    exact ⟨r,⟨mem,approved,k,v⟩,eq⟩

theorem supporting_origins_nodup {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    (supportingOrigins approve reports key value).Nodup := by
  simp only [supportingOrigins,collect_supporting_origins_exact,List.Nodup,List.pairwise_reverse]
  exact (fold_origins_nodup _ [] List.nodup_nil).imp (fun h eq => h eq.symm)

/-- Empty label support means exactly no selected supporting report. -/
theorem supporting_origins_nonempty_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (key : K) (value : A) :
    supportingOrigins approve reports key value ≠ [] ↔ supports approve reports key value := by
  constructor
  · intro nonempty
    cases h : supportingOrigins approve reports key value with
    | nil => exact False.elim (nonempty h)
    | cons origin rest =>
      have mem : origin ∈ supportingOrigins approve reports key value := by simp [h]
      obtain ⟨r,mem,approved,k,v,_⟩ := (supporting_origins_exact _ _ _ _ _).mp mem
      exact ⟨r,mem,approved,k,v⟩
  · rintro ⟨r,mem,approved,k,v⟩ empty
    have found := (supporting_origins_exact approve reports key value (r.source,r.event)).mpr
      ⟨r,mem,approved,k,v,rfl⟩
    rw [empty] at found
    exact List.not_mem_nil found

/-- For an accepted projection, at least one supporting label exists iff
the fact is known. Without acceptance the support list is evidence only. -/
theorem projected_fact_has_origin_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A)) (facts : CheckedFacts K A)
    (ok : projectReports approve reports = .ok facts) (key : K) (value : A) :
    facts.read key = some value ↔ supportingOrigins approve reports key value ≠ [] :=
  (project_reports_exact approve reports facts ok key value).trans
    (supporting_origins_nonempty_iff approve reports key value).symm

private def originReports : List (FactReport Nat Nat Nat Nat) :=
  [0,1].flatMap fun src => [0,1].flatMap fun event =>
    [none,some 0,some 1].map fun value => ⟨src,event,0,value⟩

private def originCheck (approve : Nat → Nat → Bool)
    (reports : List (FactReport Nat Nat Nat Nat)) (key value : Nat) : Bool :=
  let expected := ((supportingReports approve reports key value).map
    (fun r => (r.source,r.event))).eraseDups
  supportingOrigins approve reports key value == expected

#guard originReports.all (fun a => originReports.all (fun b => originReports.all (fun c =>
  [fun _ _ => true,fun src _ => src == 0,fun _ event => event == 1,fun _ _ => false].all
    (fun approve => [0,1].all (originCheck approve [a,b,c] 0)))))

-- Repeat the same pair; preserve distinct events from the same source, and
-- the same event label from another source. Unknown, wrong key and different
-- values are not supporting occurrences.
#guard
  let reports : List (FactReport Nat Nat Nat Nat) :=
    [⟨1,2,0,some 7⟩,⟨1,2,0,some 7⟩,⟨1,3,0,some 7⟩,
     ⟨2,2,0,some 7⟩,⟨3,2,1,some 7⟩,⟨3,4,0,none⟩,⟨4,6,0,some 8⟩]
  supportingOrigins (fun _ _ => true) reports 0 7 == [(1,2),(1,3),(2,2)] &&
  supportingOrigins (fun src _ => src != 1) reports 0 7 == [(2,2)] &&
  supportingOrigins (fun _ _ => true) reports 0 8 == [(4,6)] &&
  (supportingReports (fun _ _ => true) reports 0 7).length == 4 &&
  originCheck (fun _ _ => true) reports 1 7 &&
  originCheck (fun _ _ => true) reports 2 7

-- The same label can support incompatible values: neither list is proof
-- of acceptance or independence. Both selected values still refuse projection.
#guard
  let reports : List (FactReport Nat Nat Nat Nat) := [⟨1,2,0,some 7⟩,⟨1,2,0,some 8⟩]
  supportingOrigins (fun _ _ => true) reports 0 7 == [(1,2)] &&
  supportingOrigins (fun _ _ => true) reports 0 8 == [(1,2)] &&
  (match projectReports (fun _ _ => true) reports with
    | .error 0 => true
    | _ => false)


/-- Change in distinct labels supporting one exact known fact after changing
the selection policy over the SAME report list. Each bucket is ordered by
first supporting occurrence. Labels are not independent sources or votes. -/
structure OriginSelectionDelta (S : Type s) (I : Type i) where
  retained : List (S × I)
  withdrawn : List (S × I)
  admitted : List (S × I)
  deriving DecidableEq, Repr

private def collectOriginSelectionDelta {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (key : K) (value : A)
    (acc : OriginSelectionDelta S I) : List (FactReport S I K A) → OriginSelectionDelta S I
  | [] => acc
  | report :: rest =>
    let next :=
      if report.key == key && report.value == some value then
        let pair := (report.source,report.event)
        match before report.source report.event, after report.source report.event with
        | true,true => {acc with retained := rememberOrigin acc.retained pair}
        | true,false => {acc with withdrawn := rememberOrigin acc.withdrawn pair}
        | false,true => {acc with admitted := rememberOrigin acc.admitted pair}
        | false,false => acc
      else acc
    collectOriginSelectionDelta before after key value next rest

/-- Classify support in one scan, deduplicating only within each disjoint
policy class. No comparison across buckets is needed: a pair has fixed
before/after selection. A policy change can replace all support without
changing the known fact. Does not revise a projection, authenticate labels,
or compare different report histories. -/
def originSelectionDelta {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) : OriginSelectionDelta S I :=
  let acc := collectOriginSelectionDelta before after key value ⟨[],[],[]⟩ reports
  ⟨acc.retained.reverse,acc.withdrawn.reverse,acc.admitted.reverse⟩

private theorem collect_origin_selection_delta_exact
    {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) (acc : OriginSelectionDelta S I) :
    collectOriginSelectionDelta before after key value acc reports =
      ⟨collectSupportingOrigins (fun s i => before s i && after s i) key value acc.retained reports,
       collectSupportingOrigins (fun s i => before s i && !after s i) key value acc.withdrawn reports,
       collectSupportingOrigins (fun s i => !before s i && after s i) key value acc.admitted reports⟩ := by
  induction reports generalizing acc with
  | nil => cases acc; rfl
  | cons r rest ih =>
    cases b : before r.source r.event <;> cases a : after r.source r.event <;>
      cases k : (r.key == key) <;> cases v : (r.value == some value) <;>
      simp [collectOriginSelectionDelta,collectSupportingOrigins,b,a,k,v,ih]

/-- Exact literal output (including bucket order) of three independent
support scans under the intersection, withdrawal and admission policies. -/
theorem origin_selection_delta_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) :
    originSelectionDelta before after reports key value =
      ⟨supportingOrigins (fun s i => before s i && after s i) reports key value,
       supportingOrigins (fun s i => before s i && !after s i) reports key value,
       supportingOrigins (fun s i => !before s i && after s i) reports key value⟩ := by
  simp only [originSelectionDelta,collect_origin_selection_delta_exact,supportingOrigins]

/-- Selection depends only on the supplied pair, not on the report
occurrence. For one unchanged report history, pair membership factors
into raw support and the policy evaluated at that pair. -/
theorem supporting_origins_policy_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) (origin : S × I) :
    origin ∈ supportingOrigins approve reports key value ↔
      approve origin.1 origin.2 = true ∧
        origin ∈ supportingOrigins (fun _ _ => true) reports key value := by
  rw [supporting_origins_exact,supporting_origins_exact]
  constructor
  · rintro ⟨r,mem,accepted,k,v,rfl⟩
    exact ⟨accepted,r,mem,rfl,k,v,rfl⟩
  · rintro ⟨accepted,r,mem,_,k,v,eq⟩
    exact ⟨r,mem,by simpa [eq] using accepted,k,v,eq⟩

theorem origin_selection_retained_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) (origin : S × I) :
    origin ∈ (originSelectionDelta before after reports key value).retained ↔
      origin ∈ supportingOrigins before reports key value ∧
      origin ∈ supportingOrigins after reports key value := by
  rw [origin_selection_delta_exact]
  change origin ∈ supportingOrigins (fun s i => before s i && after s i) reports key value ↔ _
  rw [supporting_origins_policy_iff (fun s i => before s i && after s i),
    supporting_origins_policy_iff before,supporting_origins_policy_iff after]
  cases before origin.1 origin.2 <;> cases after origin.1 origin.2 <;> simp

theorem origin_selection_withdrawn_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) (origin : S × I) :
    origin ∈ (originSelectionDelta before after reports key value).withdrawn ↔
      origin ∈ supportingOrigins before reports key value ∧
      origin ∉ supportingOrigins after reports key value := by
  rw [origin_selection_delta_exact]
  change origin ∈ supportingOrigins (fun s i => before s i && !after s i) reports key value ↔ _
  rw [supporting_origins_policy_iff (fun s i => before s i && !after s i),
    supporting_origins_policy_iff before,supporting_origins_policy_iff after]
  cases before origin.1 origin.2 <;> cases after origin.1 origin.2 <;> simp

theorem origin_selection_admitted_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) (origin : S × I) :
    origin ∈ (originSelectionDelta before after reports key value).admitted ↔
      origin ∉ supportingOrigins before reports key value ∧
      origin ∈ supportingOrigins after reports key value := by
  rw [origin_selection_delta_exact]
  change origin ∈ supportingOrigins (fun s i => !before s i && after s i) reports key value ↔ _
  rw [supporting_origins_policy_iff (fun s i => !before s i && after s i),
    supporting_origins_policy_iff before,supporting_origins_policy_iff after]
  cases before origin.1 origin.2 <;> cases after origin.1 origin.2 <;> simp

/-- Every bucket has no duplicate labels. The membership theorems make
the three buckets pairwise disjoint; their concatenation is not an
assertion about the original interleaving of distinct pairs. -/
theorem origin_selection_delta_nodup {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) :
    (originSelectionDelta before after reports key value).retained.Nodup ∧
    (originSelectionDelta before after reports key value).withdrawn.Nodup ∧
    (originSelectionDelta before after reports key value).admitted.Nodup := by
  rw [origin_selection_delta_exact]
  exact ⟨supporting_origins_nodup _ _ _ _,supporting_origins_nodup _ _ _ _,
    supporting_origins_nodup _ _ _ _⟩

private theorem list_nonempty_member {P : Type _} (xs : List P) :
    xs ≠ [] ↔ ∃ p, p ∈ xs := by
  cases xs with
  | nil => simp
  | cons p rest =>
    constructor
    · intro _
      exact ⟨p,List.mem_cons_self⟩
    · intro _ h
      contradiction

/-- Support before the policy change exists iff some retained or withdrawn
pair exists. This does not require the prior projection to be accepted. -/
theorem origin_selection_old_support_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) :
    supports before reports key value ↔
      (originSelectionDelta before after reports key value).retained ≠ [] ∨
      (originSelectionDelta before after reports key value).withdrawn ≠ [] := by
  rw [← supporting_origins_nonempty_iff before]
  simp only [list_nonempty_member,origin_selection_retained_iff,origin_selection_withdrawn_iff]
  constructor
  · rintro ⟨p,mem⟩
    by_cases h : p ∈ supportingOrigins after reports key value
    · exact Or.inl ⟨p,mem,h⟩
    · exact Or.inr ⟨p,mem,h⟩
  · rintro (⟨p,mem,_⟩ | ⟨p,mem,_⟩)
    · exact ⟨p,mem⟩
    · exact ⟨p,mem⟩

/-- Even loss of all old labels need not remove a supported fact: a newly
admitted label may support it. Acceptance remains a separate condition. -/
theorem origin_selection_new_support_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (key : K) (value : A) :
    supports after reports key value ↔
      (originSelectionDelta before after reports key value).retained ≠ [] ∨
      (originSelectionDelta before after reports key value).admitted ≠ [] := by
  rw [← supporting_origins_nonempty_iff after]
  simp only [list_nonempty_member,origin_selection_retained_iff,origin_selection_admitted_iff]
  constructor
  · rintro ⟨p,mem⟩
    by_cases h : p ∈ supportingOrigins before reports key value
    · exact Or.inl ⟨p,h,mem⟩
    · exact Or.inr ⟨p,h,mem⟩
  · rintro (⟨p,_,mem⟩ | ⟨p,_,mem⟩)
    · exact ⟨p,mem⟩
    · exact ⟨p,mem⟩

theorem origin_selection_projected_new_known_iff
    {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (before after : S → I → Bool) (reports : List (FactReport S I K A))
    (facts : CheckedFacts K A) (accepted : projectReports after reports = .ok facts)
    (key : K) (value : A) :
    facts.read key = some value ↔
      (originSelectionDelta before after reports key value).retained ≠ [] ∨
      (originSelectionDelta before after reports key value).admitted ≠ [] :=
  (project_reports_exact after reports facts accepted key value).trans
    (origin_selection_new_support_iff before after reports key value)

private def deltaCheck (before after : Nat → Nat → Bool)
    (reports : List (FactReport Nat Nat Nat Nat)) (key value : Nat) : Bool :=
  let old := supportingOrigins before reports key value
  let new := supportingOrigins after reports key value
  let expected : OriginSelectionDelta Nat Nat :=
    ⟨old.filter (fun p => new.contains p),old.filter (fun p => !(new.contains p)),
      new.filter (fun p => !(old.contains p))⟩
  decide (originSelectionDelta before after reports key value = expected)

private def originDeltaPolicies : List (Nat → Nat → Bool) :=
  [fun _ _ => true,fun src _ => src == 0,fun _ event => event == 1,fun _ _ => false]

-- An independent reference partitions two separately collected ordered lists.
#guard originReports.all (fun a => originReports.all (fun b => originReports.all (fun c =>
  originDeltaPolicies.all fun before => originDeltaPolicies.all fun after =>
    [0,1].all (deltaCheck before after [a,b,c] 0))))

-- Replacing every supporting pair does not remove a known value.
#guard
  let reports : List (FactReport Nat Nat Nat Nat) :=
    [⟨0,3,0,some 7⟩,⟨1,4,0,some 7⟩,⟨1,4,0,some 7⟩]
  let before := fun src _ => src == 0
  let after := fun src _ => src == 1
  decide (originSelectionDelta before after reports 0 7 =
    (⟨[],[(0,3)],[(1,4)]⟩ : OriginSelectionDelta Nat Nat)) &&
  (match projectReports before reports,projectReports after reports with
    | .ok old,.ok new => old.read 0 == some 7 && new.read 0 == some 7
    | _,_ => false)

-- Withdrawal of the final supporting pair means unknown, not false.
#guard
  let reports : List (FactReport Nat Nat Nat Bool) :=
    [⟨0,3,0,some false⟩,⟨1,4,0,none⟩]
  let before := fun src _ => src == 0
  let after := fun src _ => src == 1
  decide (originSelectionDelta before after reports 0 false =
    (⟨[],[(0,3)],[]⟩ : OriginSelectionDelta Nat Nat)) &&
  (match projectReports after reports with
    | .ok facts => facts.read 0 == none
    | _ => false)

-- Retained support does not certify projection after admitting a conflicting value.
#guard
  let reports : List (FactReport Nat Nat Nat Nat) :=
    [⟨0,3,0,some 7⟩,⟨1,4,0,some 8⟩]
  let before := fun src _ => src == 0
  let after := fun _ _ => true
  decide (originSelectionDelta before after reports 0 7 =
    (⟨[(0,3)],[],[]⟩ : OriginSelectionDelta Nat Nat)) &&
  decide (originSelectionDelta before after reports 0 8 =
    (⟨[],[],[(1,4)]⟩ : OriginSelectionDelta Nat Nat)) &&
  (match projectReports after reports with
    | .error 0 => true
    | _ => false)

end Laiu.OriginQuantification.Dependent
