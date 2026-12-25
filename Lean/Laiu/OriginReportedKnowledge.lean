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

end Laiu.OriginQuantification.Dependent
