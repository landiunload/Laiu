import Laiu.OriginReplayDiagnostic

/-! ORIGIN-26: stop local coverage traversal at the first missing record.
The successful evaluation remains the same pure eager interpreter. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- Successful coverage counts visited requests; failure carries its
zero-based position and full token. -/
abbrev CoverageScan (E : Type u) (D : Type d) := Except (MissingRequest E D) Nat

def CoverageScan.thenScan {E : Type u} {D : Type d}
    (first : CoverageScan E D) (rest : Unit → CoverageScan E D) : CoverageScan E D :=
  match first with
  | .error gap => .error gap
  | .ok count =>
    match rest () with
    | .error (i,token) => .error (count+i,token)
    | .ok n => .ok (count+n)

def scanTokens {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : List (RequestToken E D) → CoverageScan E D
  | [] => .ok 0
  | token :: rest =>
    match ResponseTable.lookup table token with
    | none => .error (0,token)
    | some _ => CoverageScan.thenScan (.ok 1) (fun _ => scanTokens table rest)

theorem scan_tokens_append {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (xs ys : List (RequestToken E D)) :
    scanTokens table (xs ++ ys) =
      CoverageScan.thenScan (scanTokens table xs) (fun _ => scanTokens table ys) := by
  induction xs with
  | nil => cases h : scanTokens table ys with
    | ok n => simp [scanTokens, CoverageScan.thenScan,h]
    | error gap => rcases gap with ⟨i,t⟩; simp [scanTokens,CoverageScan.thenScan,h]
  | cons token rest ih =>
    cases found : ResponseTable.lookup table token with
    | none => simp [scanTokens,found,CoverageScan.thenScan]
    | some answer =>
      simp only [List.cons_append,scanTokens,found,ih]
      cases a : scanTokens table rest with
      | error gap => rcases gap with ⟨i,t⟩; simp [CoverageScan.thenScan]
      | ok n =>
        cases b : scanTokens table ys with
        | error gap => rcases gap with ⟨i,t⟩; simp [CoverageScan.thenScan,Nat.add_assoc]
        | ok m => simp [CoverageScan.thenScan,Nat.add_assoc]

def scanMembers {A : Type v} {E : Type u} {D : Type d}
    (run : A → CoverageScan E D) : List A → CoverageScan E D
  | [] => .ok 0
  | x :: xs => CoverageScan.thenScan (run x) (fun _ => scanMembers run xs)

theorem scan_tokens_flatten {A : Type v} {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (table : ResponseTable E D)
    (members : List A) (f : A → List (RequestToken E D)) :
    scanTokens table (members.map f).flatten =
      scanMembers (fun x => scanTokens table (f x)) members := by
  induction members with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons,scan_tokens_append,scanMembers,ih]

/-- Exactly one lookup of a resolved request, reusing its recorded answer.
Unresolved arguments yield no attempted request. -/
def scanDomain {E : Type u} {V : Type v} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (domain : Domain E V D) (assignment : V → Option E)
    (run : List E → CoverageScan E D) : CoverageScan E D :=
  match domain with
  | .fixed members => run members
  | .request key params =>
    match resolveArgs assignment params with
    | none => .ok 0
    | some values =>
      match ResponseTable.lookup table (key,values) with
      | none => .error (0,(key,values))
      | some none => .ok 1
      | some (some members) => CoverageScan.thenScan (.ok 1) (fun _ => run members)

theorem scan_domain_exact {E : Type u} {V : Type v} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (domain : Domain E V D) (assignment : V → Option E)
    (traces : List E → List (RequestToken E D)) :
    scanDomain table domain assignment (fun members => scanTokens table (traces members)) =
      scanTokens table (domain.requestTrace assignment ++
        match domain.resolve assignment (ResponseTable.asDomains table) with
        | none => []
        | some members => traces members) := by
  cases domain with
  | fixed members => rfl
  | request key params =>
    cases args : resolveArgs assignment params with
    | none => simp [scanDomain,Domain.requestTrace,Domain.resolve,args,scanTokens]
    | some values =>
      cases found : ResponseTable.lookup table (key,values) with
      | none => simp [scanDomain,Domain.requestTrace,Domain.resolve,args,
                    ResponseTable.asDomains,found,scanTokens]
      | some answer =>
        cases answer <;> simp [scanDomain,Domain.requestTrace,Domain.resolve,args,
                    ResponseTable.asDomains,found,scanTokens,CoverageScan.thenScan]

def Formula.scanCoverage {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (table : ResponseTable E D) : CoverageScan E D :=
  match formula with
  | .claim _ => .ok 0
  | .negated body => body.scanCoverage bound free table
  | .andAlso l r | .orElse l r =>
    CoverageScan.thenScan (l.scanCoverage bound free table) (fun _ => r.scanCoverage bound free table)
  | .any domain body | .every domain body =>
    scanDomain table domain (environment bound free)
      (fun members => scanMembers (fun e => body.scanCoverage (Fin.cases e bound) free table) members)

theorem scan_coverage_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (table : ResponseTable E D) :
    formula.scanCoverage bound free table =
      scanTokens table (formula.lookupTrace bound free (ResponseTable.asDomains table)) := by
  induction formula with
  | claim c => rfl
  | negated body ih => exact ih bound
  | andAlso l r ihl ihr => simp [Formula.scanCoverage,Formula.lookupTrace,scan_tokens_append,ihl,ihr]
  | orElse l r ihl ihr => simp [Formula.scanCoverage,Formula.lookupTrace,scan_tokens_append,ihl,ihr]
  | any domain body ih =>
    simp only [Formula.scanCoverage,Formula.lookupTrace,ih]
    simp only [← scan_tokens_flatten]
    exact scan_domain_exact table domain (environment bound free) _
  | every domain body ih =>
    simp only [Formula.scanCoverage,Formula.lookupTrace,ih]
    simp only [← scan_tokens_flatten]
    exact scan_domain_exact table domain (environment bound free) _

def scanView {E : Type u} {D : Type d} : CoverageScan E D → Option (MissingRequest E D)
  | .error gap => some gap
  | .ok _ => none

theorem scan_tokens_missing {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D)) :
    scanView (scanTokens table tokens) = firstMissing table tokens := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    cases found : ResponseTable.lookup table token with
    | none => simp [scanTokens,firstMissing,found,scanView]
    | some answer =>
      cases scan : scanTokens table rest with
      | ok n => simp [scanTokens,firstMissing,found,scanView,scan,CoverageScan.thenScan,← ih]
      | error gap =>
        rcases gap with ⟨i,t⟩
        simp [scanTokens,firstMissing,found,scanView,scan,CoverageScan.thenScan,← ih,Nat.add_comm]

def diagnoseReplayStopped {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E) (model : Atom E R F → Option Bool) :
    ReplayDiagnostic E D :=
  match formula.scanCoverage bound free snapshot.rows with
  | .error gap => .error gap
  | .ok _ => .ok (formula.eval bound free (ResponseTable.asDomains snapshot.rows) model)

theorem stopped_diagnosis_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E) (model : Atom E R F → Option Bool) :
    diagnoseReplayStopped snapshot formula bound free model =
      diagnoseReplay snapshot formula bound free model := by
  have h := scan_tokens_missing snapshot.rows (formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows))
  rw [← scan_coverage_exact] at h
  cases result : formula.scanCoverage bound free snapshot.rows with
  | ok n => simp [result,scanView] at h; simp [diagnoseReplayStopped,diagnoseReplay,result,← h]
  | error gap => simp [result,scanView] at h; simp [diagnoseReplayStopped,diagnoseReplay,result,← h]

/-- A successful scan counts every request, not just distinct keys. -/
theorem scan_tokens_count {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D)) (n : Nat)
    (h : scanTokens table tokens = .ok n) : n = tokens.length := by
  induction tokens generalizing n with
  | nil => simpa [scanTokens] using h.symm
  | cons token rest ih =>
    cases found : ResponseTable.lookup table token with
    | none => simp [scanTokens,found] at h
    | some answer =>
      cases scan : scanTokens table rest with
      | error gap => simp [scanTokens,found,scan,CoverageScan.thenScan] at h
      | ok m =>
        have size := ih m scan
        have eq : 1 + m = n := by simpa [scanTokens,found,scan,CoverageScan.thenScan] using h
        simp only [List.length_cons]
        omega

def scanVisits {E : Type u} {D : Type d} : CoverageScan E D → Nat
  | .error (i,_) => i + 1
  | .ok n => n

theorem stopped_visits_le {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D)) :
    scanVisits (scanTokens table tokens) ≤ tokens.length := by
  cases result : scanTokens table tokens with
  | ok n => rw [scanVisits,scan_tokens_count table tokens n result]; exact Nat.le_refl _
  | error gap =>
    rcases gap with ⟨i,t⟩
    have h := scan_tokens_missing table tokens
    rw [result] at h
    obtain ⟨before,after,hs,size,_,_⟩ := first_missing_witness table tokens i t h.symm
    rw [scanVisits,hs,List.length_append,List.length_cons,size]
    omega

private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Token := RequestToken Bool Nat
private abbrev Table := ResponseTable Bool Nat
private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0,1⟩,[arg],0,rfl⟩,false⟩
private def leaf : Fm 1 := atom (.variable (.inl 0))
private def nested : Fm 1 :=
  .every (.request 1 [.variable (.inl 0)]) (atom (.variable (.inl 0)))
private def rootA : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity false,.entity true]
private def rootB : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity true,.entity false]
private def unbound : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.variable (.inr 1)]
private def forms : List (Fm 0) :=
  [.any rootA leaf, .every rootB leaf, .any rootA nested,
    .andAlso (.any rootA nested) (.every rootB leaf),
    .orElse (.every rootB leaf) (.negated (.any rootA nested)),
    .every (.fixed [false,true,false]) nested, .any unbound leaf]
private def keys : List Token := [(0,[false,true]),(0,[true,false]),(1,[false]),(1,[true])]
private def answers : List (Option (List Bool)) := [none,some [],some [false,true,false],some [true]]
private def entries : Table := keys.flatMap (fun t => answers.map (fun a => (t,a)))
private def tables : Nat → List Table
  | 0 => [[]]
  | n+1 => entries.flatMap (fun entry => (tables n).map (fun xs => entry::xs))
private def matrix := [0,1,2,3].flatMap tables
private def trace (f : Fm 0) (t : Table) :=
  f.lookupTrace Fin.elim0 (fun _ => none) (ResponseTable.asDomains t)
private def refLookup (table : Table) (token : Token) :=
  (table.find? (fun row => row.1 == token)).map Prod.snd
private def refScan (table : Table) (tokens : List Token) : CoverageScan Bool Nat :=
  match tokens.findIdx? (fun t => (refLookup table t).isNone) with
  | none => .ok tokens.length
  | some i => match tokens[i]? with
    | none => .ok tokens.length
    | some t => .error (i,t)
private def view (s : CoverageScan Bool Nat) : Nat × Option (Nat × Token) :=
  (scanVisits s, scanView s)
private def diagnoseView (s : ReplayDiagnostic Bool Nat) : Option (Nat × Token) × Option (Option Bool) :=
  match s with
  | .error t => (some t,none)
  | .ok value => (none,some value)
private def model (mode : Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  if mode then a.arguments.head? else none
private def checkForm (table : Table) (f : Fm 0) : Bool :=
  let tokens := trace f table
  let actual := f.scanCoverage Fin.elim0 (fun _ => none) table
  view actual == view (refScan table tokens) &&
  scanVisits actual ≤ tokens.length
private def check (table : Table) : Bool :=
  forms.all (fun f => checkForm table f && checkForm table f.optimizeNormal) &&
  match CheckedSnapshot.fromRaw table with
  | none => true
  | some snapshot =>
    forms.all (fun f => [false,true].all (fun mode =>
      diagnoseView (diagnoseReplayStopped snapshot f Fin.elim0 (fun _ => none) (model mode)) ==
      diagnoseView (diagnoseReplay snapshot f Fin.elim0 (fun _ => none) (model mode))))
example : matrix.length = 4369 := by native_decide
example : matrix.all check = true := by native_decide

/-- Missing, recorded unknown and recorded empty are distinct even when
the direct traversal does not inspect a dependent body. -/
theorem stopped_boundary :
    view ((Formula.any rootA nested).scanCoverage Fin.elim0 (fun _ => none) []) = (1,some (0,(0,[false,true]))) ∧
    view ((Formula.any rootA nested).scanCoverage Fin.elim0 (fun _ => none) [( (0,[false,true]),none)]) = (1,none) ∧
    view ((Formula.any rootA nested).scanCoverage Fin.elim0 (fun _ => none) [( (0,[false,true]),some [])]) = (1,none) := by
  exact ⟨rfl,rfl,rfl⟩

private def fixture (n : Nat) (reverse : Bool) : Fm 0 :=
  let l := Formula.any rootA nested
  let r := Formula.every (.fixed (List.replicate n false ++ [true])) nested
  if reverse then .andAlso r l else .andAlso l r
private def fixtureTable (answer : Option (List Bool)) : Table :=
  [((0,[false,true]),answer),((1,[false]),some [false,true]),((1,[true]),none)]
private def casesForCost : List (Fm 0 × Table) :=
  [1,4,16,64].flatMap (fun n => [false,true].flatMap (fun rev =>
    [none,some [],some [false,true,false]].flatMap (fun answer =>
      let table := fixtureTable answer
      [(fixture n rev,table),(fixture n rev,table.drop 1),(fixture n rev,table.take 2)])))
private def counts (f : Fm 0) (table : Table) : Nat × Nat :=
  let tokens := trace f table
  let scan := f.scanCoverage Fin.elim0 (fun _ => none) table
  let visited := scanVisits scan
  let evalCalls := if (scanView scan).isNone then tokens.length else 0
  (tokens.length + visited + evalCalls, visited + evalCalls)
private def totals := casesForCost.foldl (fun (old,new) (f,t) =>
  let (a,b) := counts f t
  (old+a,new+b)) (0,0)
example : totals = (3642,1920) := by native_decide
#eval totals
example : casesForCost.length = 72 := by decide
example : casesForCost.all (fun (f,t) => checkForm t f && (counts f t).2 ≤ (counts f t).1) = true := by native_decide

end Laiu.OriginQuantification.Dependent
