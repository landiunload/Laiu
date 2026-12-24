import Laiu.OriginSnapshotExtension

/-! ORIGIN-25: distinguish a missing recorded answer from a successful
unknown truth. A validated immutable snapshot allows precise diagnostics
without rechecking the consistency of all stored records. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- Zero-based position in the actual eager trace, plus full resolved token.
    A recorded unknown answer is present and therefore not an error. -/
abbrev MissingRequest (E : Type u) (D : Type d) := Nat × RequestToken E D

def firstMissing {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : List (RequestToken E D) → Option (MissingRequest E D)
  | [] => none
  | token :: rest =>
    if (ResponseTable.lookup table token).isNone then some (0,token)
    else (firstMissing table rest).map (fun missing => (missing.1 + 1, missing.2))

theorem first_missing_none_iff {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D)) :
    firstMissing table tokens = none ↔ ResponseTable.completeOn table tokens = true := by
  induction tokens with
  | nil => simp [firstMissing, ResponseTable.completeOn]
  | cons token rest ih =>
    cases found : ResponseTable.lookup table token with
    | none => simp [firstMissing, ResponseTable.completeOn, found]
    | some answer => simpa [firstMissing, ResponseTable.completeOn, found] using ih

theorem first_missing_witness {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D))
    (index : Nat) (token : RequestToken E D) (h : firstMissing table tokens = some (index,token)) :
    ∃ before after, tokens = before ++ token :: after ∧ before.length = index ∧
      ResponseTable.completeOn table before = true ∧ ResponseTable.lookup table token = none := by
  induction tokens generalizing index token with
  | nil => simp [firstMissing] at h
  | cons head rest ih =>
    cases found : ResponseTable.lookup table head with
    | none =>
      have eq : (0,head) = (index,token) := Option.some.inj (by simpa [firstMissing, found] using h)
      have hi := congrArg Prod.fst eq
      have ht := congrArg Prod.snd eq
      change 0 = index at hi
      change head = token at ht
      subst index
      subst token
      exact ⟨[],rest,rfl,rfl,rfl,found⟩
    | some answer =>
      cases next : firstMissing table rest with
      | none => simp [firstMissing, found, next] at h
      | some missing =>
        rcases missing with ⟨i,t⟩
        have eq : (i+1,t) = (index,token) := Option.some.inj (by simpa [firstMissing, found, next] using h)
        have hi := congrArg Prod.fst eq
        have ht := congrArg Prod.snd eq
        change i+1 = index at hi
        change t = token at ht
        subst index
        subst token
        obtain ⟨before,after,hs,sz,complete,absent⟩ := ih i t next
        refine ⟨head :: before,after,by simp [hs],by simp [sz],?_,absent⟩
        simpa [ResponseTable.completeOn, found] using complete

theorem first_missing_at_prefix {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (before after : List (RequestToken E D))
    (token : RequestToken E D) (complete : ResponseTable.completeOn table before = true)
    (absent : ResponseTable.lookup table token = none) :
    firstMissing table (before ++ token :: after) = some (before.length, token) := by
  induction before with
  | nil => simp [firstMissing, absent]
  | cons head rest ih =>
    cases found : ResponseTable.lookup table head with
    | none => simp [ResponseTable.completeOn, found] at complete
    | some answer =>
      have tail : ResponseTable.completeOn table rest = true := by
        simpa [ResponseTable.completeOn, found] using complete
      simp [firstMissing, found, ih tail]

abbrev ReplayDiagnostic (E : Type u) (D : Type d) := Except (MissingRequest E D) (Option Bool)

def diagnosticValue {E : Type u} {D : Type d} : ReplayDiagnostic E D → Option (Option Bool)
  | .error _ => none
  | .ok value => some value

/-- Precisely diagnose the current partial traversal. The type guarantees
    consistency already; the original atom model is still supplied. -/
def diagnoseReplay {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E) (model : Atom E R F → Option Bool) :
    ReplayDiagnostic E D :=
  let domains := ResponseTable.asDomains snapshot.rows
  match firstMissing snapshot.rows (formula.lookupTrace bound free domains) with
  | some missing => .error missing
  | none => .ok (formula.eval bound free domains model)

theorem diagnostic_replay_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E) (model : Atom E R F → Option Bool) :
    diagnosticValue (diagnoseReplay snapshot formula bound free model) =
      checkedReplay formula bound free snapshot.rows model := by
  let tokens := formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows)
  have equivalence := first_missing_none_iff snapshot.rows tokens
  cases h : firstMissing snapshot.rows tokens with
  | none =>
    have complete := equivalence.mp h
    dsimp [tokens] at h complete
    simp [diagnoseReplay, diagnosticValue, checkedReplay, snapshot.consistent, h, complete]
  | some missing =>
    have incomplete : ResponseTable.completeOn snapshot.rows tokens = false := by
      cases c : ResponseTable.completeOn snapshot.rows tokens
      · rfl
      · have contradiction := equivalence.mpr c
        rw [h] at contradiction
        contradiction
    dsimp [tokens] at h incomplete
    simp [diagnoseReplay, diagnosticValue, checkedReplay, snapshot.consistent, h, incomplete]

/-- Every reported failure gives the actual first missing token of the
    current projected traversal; no speculation about still-hidden bodies. -/
theorem diagnostic_missing_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E) (model : Atom E R F → Option Bool)
    (index : Nat) (token : RequestToken E D) :
    diagnoseReplay snapshot formula bound free model = .error (index,token) ↔
      ∃ before after, formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows) =
        before ++ token :: after ∧ before.length = index ∧
        ResponseTable.completeOn snapshot.rows before = true ∧
        ResponseTable.lookup snapshot.rows token = none := by
  constructor
  · intro h
    cases found : firstMissing snapshot.rows (formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows)) with
    | none => simp [diagnoseReplay, found] at h
    | some missing =>
      have errors : (Except.error missing : ReplayDiagnostic E D) = .error (index,token) := by
        simpa [diagnoseReplay, found] using h
      have eq := Except.error.inj errors
      rw [eq] at found
      exact first_missing_witness _ _ index token found
  · rintro ⟨before,after,hs,size,complete,absent⟩
    have found := first_missing_at_prefix snapshot.rows before after token complete absent
    simp [diagnoseReplay, hs, found, size]

theorem diagnostic_success_preserved {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (h : snapshot.extend observations = some updated)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (model : Atom E R F → Option Bool) (value : Option Bool)
    (accepted : diagnoseReplay snapshot formula bound free model = .ok value) :
    diagnoseReplay updated formula bound free model = .ok value := by
  have original := diagnostic_replay_exact snapshot formula bound free model
  rw [accepted] at original
  have next := snapshot_replay_preserved snapshot updated observations h formula bound free model value original.symm
  have equality := (diagnostic_replay_exact updated formula bound free model).trans next
  cases later : diagnoseReplay updated formula bound free model with
  | error missing => simp [later, diagnosticValue] at equality
  | ok actual =>
    simp [later, diagnosticValue] at equality
    rw [equality]

/-- Count comparisons of full keys in the shared short-circuit scan for
    coverage or the first missing record. No extra check after failure. -/
def coverageComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : List (RequestToken E D) → Nat
  | [] => 0
  | token :: rest =>
    ResponseTable.lookupComparisons table token +
      if (ResponseTable.lookup table token).isNone then 0 else coverageComparisons table rest

def consistencyComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) : Nat :=
  (snapshot.rows.map (fun entry => ResponseTable.lookupComparisons snapshot.rows entry.1)).sum

def diagnosticComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (tokens : List (RequestToken E D)) : Nat :=
  let traceCost := (tokens.map (ResponseTable.lookupComparisons snapshot.rows)).sum
  traceCost + coverageComparisons snapshot.rows tokens +
    if (firstMissing snapshot.rows tokens).isNone then traceCost else 0

def previousReplayComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (tokens : List (RequestToken E D)) : Nat :=
  let traceCost := (tokens.map (ResponseTable.lookupComparisons snapshot.rows)).sum
  consistencyComparisons snapshot + traceCost + coverageComparisons snapshot.rows tokens +
    if ResponseTable.completeOn snapshot.rows tokens then traceCost else 0

/-- Model of complete-key comparisons on the same eager traversal. The
    removed pass is exactly a recheck of all already validated records.
    No assumption about response comparison, allocation or elapsed time. -/
theorem diagnostic_comparison_saving {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (tokens : List (RequestToken E D)) :
    previousReplayComparisons snapshot tokens =
      diagnosticComparisons snapshot tokens + consistencyComparisons snapshot := by
  have same := first_missing_none_iff snapshot.rows tokens
  cases h : firstMissing snapshot.rows tokens with
  | none =>
    have complete := same.mp h
    simp only [previousReplayComparisons, diagnosticComparisons, complete, h, ite_true, Option.isNone_none]
    omega
  | some missing =>
    have incomplete : ResponseTable.completeOn snapshot.rows tokens = false := by
      cases c : ResponseTable.completeOn snapshot.rows tokens
      · rfl
      · have contradiction := same.mpr c
        rw [h] at contradiction
        contradiction
    simp only [previousReplayComparisons, diagnosticComparisons, incomplete, h, Bool.false_eq_true, ite_false, Option.isNone_some]
    omega


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Token := RequestToken Bool Nat
private abbrev Table := ResponseTable Bool Nat
private abbrev Snapshot := CheckedSnapshot Bool Nat
private abbrev Diagnostic := ReplayDiagnostic Bool Nat
private abbrev View := Option (Nat × Token) × Option (Option Bool)

private def view : Diagnostic → View
  | .error missing => (some missing, none)
  | .ok value => (none, some value)

private def t0 : Token := (0, [false,true])
private def t1 : Token := (0, [true,false])
private def t2 : Token := (1, [false])
private def t3 : Token := (1, [true])
private def keys := [t0,t1,t2,t3]
private def answers : List (Option (List Bool)) := [none, some [], some [false,true,false], some [true,false]]
private def entries : Table := keys.flatMap (fun key => answers.map (fun answer => (key,answer)))

private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0, 1⟩, [arg], 0, rfl⟩, false⟩
private def model (mode : Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  if mode then a.arguments.head? else none
private def rootA : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity false, .entity true]
private def rootB : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity true, .entity false]
private def body : Fm 1 := atom (.variable (.inl 0))
private def nested : Fm 1 := .every (.request 1 [.variable (.inl 0)]) (atom (.variable (.inl 0)))
private def form (tag : Nat) : Fm 0 :=
  match tag with
  | 0 => .any rootA body
  | 1 => .every rootB body
  | 2 => .any rootA nested
  | _ => separatePair false rootA rootA body (.negated body)

private def diagnose (snapshot : Snapshot) (formula : Fm 0) (mode : Bool) : Diagnostic :=
  diagnoseReplay snapshot formula Fin.elim0 (fun _ => none) (model mode)
private def run (formula : Fm 0) (table : Table) (mode : Bool) : Option (Option Bool) :=
  checkedReplay formula Fin.elim0 (fun _ => none) table (model mode)
private def trace (formula : Fm 0) (table : Table) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => none) (ResponseTable.asDomains table)

-- Independent reference: raw record finding (not lookup), pairwise
-- validity, direct fixture-specific traversal and partial truth tables.
private def refLookup (table : Table) (token : Token) : Option (Option (List Bool)) :=
  (table.find? (fun entry => entry.1 == token)).map Prod.snd
private def refConsistent (table : Table) : Bool :=
  table.all (fun a => table.all (fun b => a.1 != b.1 || a.2 == b.2))
private def refUnique (table : Table) : Table :=
  table.foldl (fun acc entry => if acc.any (fun old => old.1 == entry.1) then acc else acc ++ [entry]) []
private def refComparisons (table : Table) (token : Token) : Nat :=
  match (table.map Prod.fst).idxOf? token with
  | none => table.length
  | some i => i + 1
private def leaf (mode value : Bool) : Option Bool := if mode then some value else none
private def refQuant (ex : Bool) (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some ex) then some ex
  else if values.any (· == none) then none else some (!ex)

private def refTrace (table : Table) (tag : Nat) (optimized : Bool) : List Token :=
  if tag == 1 then [t1]
  else if tag == 2 then t0 :: (((refLookup table t0).getD none).getD []).map (fun x => (1,[x]))
  else if tag == 3 && !optimized then [t0,t0] else [t0]

private def refValue (table : Table) (tag : Nat) (mode : Bool) : Option Bool :=
  let token := if tag == 1 then t1 else t0
  let members := (refLookup table token).getD none
  if tag == 2 then
    members.bind (fun xs => refQuant true (xs.map (fun x =>
      ((refLookup table (1,[x])).getD none).bind (fun ys => refQuant false (ys.map (leaf mode))))))
  else if tag == 3 then
    let l := members.bind (fun xs => refQuant false (xs.map (leaf mode)))
    let r := members.bind (fun xs => refQuant false (xs.map (fun x => (leaf mode x).map (! ·))))
    refQuant false [l,r]
  else members.bind (fun xs => refQuant (tag == 0) (xs.map (leaf mode)))

private def refMissing (table : Table) (tokens : List Token) : Option (Nat × Token) :=
  match tokens.findIdx? (fun token => (refLookup table token).isNone) with
  | none => none
  | some i => tokens[i]?.map (fun token => (i,token))
private def refView (table : Table) (tag : Nat) (mode optimized : Bool) : View :=
  match refMissing table (refTrace table tag optimized) with
  | some missing => (some missing,none)
  | none => (none,some (refValue table tag mode))

private def refDiagCost (table : Table) (tokens : List Token) : Nat :=
  let visits := (tokens.map (refComparisons table)).sum
  let coveredPrefix := match refMissing table tokens with
    | none => tokens
    | some (i,_) => tokens.take (i+1)
  visits + (coveredPrefix.map (refComparisons table)).sum +
    if (refMissing table tokens).isNone then visits else 0
private def refOldCost (table : Table) (tokens : List Token) : Nat :=
  refDiagCost table tokens + (table.map (fun row => refComparisons table row.1)).sum

private def test (table : Table) : Bool :=
  match CheckedSnapshot.fromRaw table with
  | none => !refConsistent table
  | some snapshot =>
    let rows := refUnique table
    refConsistent table && snapshot.rows == rows &&
    [0,1,2,3].all (fun tag => [false,true].all (fun mode =>
      let orig := form tag
      let opt := orig.optimizeNormal
      let refOrig := refTrace rows tag false
      let refOpt := refTrace rows tag true
      trace orig rows == refOrig &&
      trace opt rows == refOpt &&
      view (diagnose snapshot orig mode) == refView rows tag mode false &&
      view (diagnose snapshot opt mode) == refView rows tag mode true &&
      diagnosticValue (diagnose snapshot orig mode) == run orig rows mode &&
      diagnosticValue (diagnose snapshot opt mode) == run opt rows mode &&
      diagnosticComparisons snapshot refOrig == refDiagCost rows refOrig &&
      previousReplayComparisons snapshot refOrig == refOldCost rows refOrig &&
      diagnosticComparisons snapshot refOpt == refDiagCost rows refOpt &&
      previousReplayComparisons snapshot refOpt == refOldCost rows refOpt))

private def tables : Nat → List Table
  | 0 => [[]]
  | n+1 => entries.flatMap (fun entry => (tables n).map (fun rest => entry :: rest))
private def matrix := [0,1,2,3].flatMap tables
example : matrix.length = 4369 := by native_decide
example : matrix.all test = true := by native_decide

private def longTable : Table := [(t0,some [false,true,false]),(t2,none),(t0,some [false,true,false]),
  (t1,some []),(t3,some [true,false]),(t2,none)]
example : test longTable = true := by decide
example : test (longTable ++ [(t2,some [])]) = true := by decide
example : test (longTable.filter (fun entry => entry.1 != t3)) = true := by decide

private def getSnapshot (table : Table) : Snapshot :=
  (CheckedSnapshot.fromRaw table).getD ⟨[],rfl,.nil⟩

theorem missing_vs_recorded_unknown_and_empty :
    view (diagnose (getSnapshot []) (form 2) true) = (some (0,t0),none) ∧
    view (diagnose (getSnapshot [(t0,none)]) (form 2) true) = (none,some none) ∧
    view (diagnose (getSnapshot [(t0,some [])]) (form 2) true) = (none,some (some false)) := by exact ⟨rfl,rfl,rfl⟩

/-- Only the root is visible when it has no record. Filling it can make
    further dependencies reachable; a recorded unknown does not. -/
theorem filling_gap_exposes_dependency :
    view (diagnose (getSnapshot []) (form 2) true) = (some (0,t0),none) ∧
    view (diagnose (getSnapshot [(t0,some [false,true])]) (form 2) true) = (some (1,t2),none) ∧
    view (diagnose (getSnapshot [(t0,some [false,true]),(t2,none)]) (form 2) true) =
      (some (2,t3),none) := by exact ⟨rfl,rfl,rfl⟩

private def fixtureFormula (repeats : Nat) (ex : Bool) : Fm 0 :=
  let domain : Domain Bool (Sum (Fin 1) Nat) Nat := .request 0 [.variable (.inl 0)]
  let l : Fm 2 := .any (.request 1 [.variable (.inl 0), .variable (.inl 1)]) (atom (.variable (.inl 0)))
  let r : Fm 2 := .any (.request 2 [.variable (.inl 1), .variable (.inl 0)]) (atom (.variable (.inl 0)))
  .every (.fixed (List.replicate repeats false ++ [true])) (separatePair ex domain domain l r)
private def fixtureResolver (answer : Option (List Bool)) : Domains Bool Nat := fun key args =>
  if key = 0 then answer else if key = 1 then some args else none
private def rawTrace (formula : Fm 0) (domains : Domains Bool Nat) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => none) domains

private def damage (table : Table) (kind : Nat) : Table :=
  match kind with
  | 0 => table
  | 1 => match table.head? with
    | none => table
    | some entry => table.filter (fun x => x.1 != entry.1)
  | _ => match table.getLast? with
    | none => table
    | some entry => table.filter (fun x => x.1 != entry.1)

private def benchmark (repeats : Nat) (ex : Bool) (answer : Option (List Bool)) (kind : Nat) :
    Nat × Nat × Nat × Nat × Bool :=
  let f := fixtureFormula repeats ex
  let src := fixtureResolver answer
  let table := refUnique (captureResponses (rawTrace f src) src)
  let changed := damage table kind
  let snapshot := getSnapshot changed
  let opt := f.optimizeNormal
  let tokens := trace opt snapshot.rows
  let old := previousReplayComparisons snapshot tokens
  let new := diagnosticComparisons snapshot tokens
  (changed.length, tokens.length, old, new,
    snapshot.rows == changed &&
    old == refOldCost changed tokens && new == refDiagCost changed tokens &&
    diagnosticValue (diagnose snapshot opt true) == run opt changed true)

private def samples :=
  [1,2,4,8].flatMap (fun repeats => [false,true].flatMap (fun ex =>
    answers.flatMap (fun answer => [0,1,2].map (benchmark repeats ex answer))))
example : samples.length = 96 := by native_decide
example : samples.all (fun r => r.2.2.2.2) = true := by native_decide
example : (samples.map Prod.fst).sum = 512 := by native_decide
example : (samples.map (fun r => r.2.1)).sum = 1296 := by native_decide
example : (samples.map (fun r => r.2.2.1)).sum = 13356 := by native_decide
example : (samples.map (fun r => r.2.2.2.1)).sum = 10956 := by native_decide

end Laiu.OriginQuantification.Dependent
