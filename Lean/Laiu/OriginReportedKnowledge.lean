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

end Laiu.OriginQuantification.Dependent
