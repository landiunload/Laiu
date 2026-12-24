import Laiu.OriginResponseTable

/-! ORIGIN-22: compact a validated response table without changing its
first-record lookup semantics. Never publish a compacted conflicting table.
This is optional preparation for repeated checked replay, not an unconditional
speedup and not a change to the original evaluator. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

private def withoutKey {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (key : RequestToken E D) : ResponseTable E D :=
  table.filter (fun entry => decide (entry.1 ≠ key))

/-- Keep the earliest record for each complete token, in first occurrence
    order. Private because dropping conflicting later observations alone
    would be unsound. A checked constructor below exposes only valid results. -/
private def compactRecords {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D] :
    ResponseTable E D → ResponseTable E D
  | [] => []
  | entry :: rest => entry :: withoutKey (compactRecords rest) entry.1

def checkedCompact {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : Option (ResponseTable E D) :=
  if ResponseTable.consistent table then some (compactRecords table) else none

private theorem lookup_without_other {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (key token : RequestToken E D) (different : key ≠ token) :
    ResponseTable.lookup (withoutKey table key) token = ResponseTable.lookup table token := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨entryKey, answer⟩
    by_cases removed : entryKey = key
    · subst entryKey
      simp [withoutKey, ResponseTable.lookup, different] at *
      exact ih
    · simp [withoutKey] at ih
      simp [withoutKey, ResponseTable.lookup, removed, ih]

private theorem compact_lookup {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (token : RequestToken E D) :
    ResponseTable.lookup (compactRecords table) token = ResponseTable.lookup table token := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, answer⟩
    by_cases same : key = token
    · simp [compactRecords, ResponseTable.lookup, same]
    · simp [compactRecords, ResponseTable.lookup, same, lookup_without_other, ih]

private theorem compact_member {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (entry : RequestToken E D × Option (List E))
    (h : entry ∈ compactRecords table) : entry ∈ table := by
  induction table with
  | nil => exact h
  | cons head rest ih =>
    simp only [compactRecords, List.mem_cons] at h ⊢
    rcases h with same | mem
    · exact Or.inl same
    · exact Or.inr (ih (List.mem_filter.mp mem).1)

private theorem compact_unique {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) :
    (compactRecords table).Pairwise (fun a b => a.1 ≠ b.1) := by
  induction table with
  | nil => exact List.Pairwise.nil
  | cons entry rest ih =>
    simp only [compactRecords, List.pairwise_cons]
    constructor
    · intro other mem
      have different := (List.mem_filter.mp mem).2
      exact Ne.symm (of_decide_eq_true different)
    · exact ih.filter _

private theorem compact_length {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) :
    (compactRecords table).length ≤ table.length := by
  induction table with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    simp only [compactRecords, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) ih)

private theorem compact_consistent {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (h : ResponseTable.consistent table = true) :
    ResponseTable.consistent (compactRecords table) = true := by
  apply List.all_eq_true.mpr
  intro entry mem
  rw [compact_lookup]
  exact List.all_eq_true.mp h entry (compact_member table entry mem)

private theorem comparisons_without_other {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (key token : RequestToken E D) (different : key ≠ token) :
    ResponseTable.lookupComparisons (withoutKey table key) token ≤
      ResponseTable.lookupComparisons table token := by
  induction table with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨entryKey, answer⟩
    by_cases removed : entryKey = key
    · subst entryKey
      simp [withoutKey, ResponseTable.lookupComparisons, different] at *
      omega
    · by_cases same : entryKey = token
      · subst entryKey
        have distinct : token ≠ key := Ne.symm different
        simp [withoutKey, ResponseTable.lookupComparisons, distinct]
      · simp [withoutKey, ResponseTable.lookupComparisons, removed, same] at *
        omega

private theorem compact_comparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (token : RequestToken E D) :
    ResponseTable.lookupComparisons (compactRecords table) token ≤
      ResponseTable.lookupComparisons table token := by
  induction table with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨key, answer⟩
    by_cases same : key = token
    · simp [compactRecords, ResponseTable.lookupComparisons, same]
    · simp only [compactRecords, ResponseTable.lookupComparisons, same, ite_false]
      exact Nat.add_le_add_left (Nat.le_trans (comparisons_without_other _ key token same) ih) _

/-- Exact characterization of checked construction; a conflict cannot be
    discarded to manufacture a successful result. -/
theorem checked_compact_accepted {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) :
    (checkedCompact table).isSome = ResponseTable.consistent table := by
  cases h : ResponseTable.consistent table <;> simp [checkedCompact, h]

private theorem checked_compact_result {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table compact : ResponseTable E D) (h : checkedCompact table = some compact) :
    ResponseTable.consistent table = true ∧ compact = compactRecords table := by
  cases hc : ResponseTable.consistent table <;> simp [checkedCompact, hc] at h ⊢
  exact h.symm

/-- The exposed table has unique keys, identical lookup including absent
    records, no larger length, and no greater comparison count per lookup. -/
theorem checked_compact_properties {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table compact : ResponseTable E D) (h : checkedCompact table = some compact) :
    ResponseTable.consistent compact = true ∧
    compact.Pairwise (fun a b => a.1 ≠ b.1) ∧ compact.length ≤ table.length ∧
    (∀ token, ResponseTable.lookup compact token = ResponseTable.lookup table token) ∧
    (∀ token, ResponseTable.lookupComparisons compact token ≤ ResponseTable.lookupComparisons table token) := by
  obtain ⟨consistent, equal⟩ := checked_compact_result table compact h
  subst compact
  exact ⟨compact_consistent table consistent, compact_unique table, compact_length table,
    compact_lookup table, compact_comparisons table⟩

private theorem compact_unique_identity {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (unique : table.Pairwise (fun a b => a.1 ≠ b.1)) :
    compactRecords table = table := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    have pair := List.pairwise_cons.mp unique
    rw [compactRecords, ih pair.2]
    have unchanged : withoutKey rest entry.1 = rest := by
      apply List.filter_eq_self.mpr
      intro other mem
      simpa using Ne.symm (pair.1 other mem)
    rw [unchanged]

theorem checked_compact_idempotent {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table compact : ResponseTable E D) (h : checkedCompact table = some compact) :
    checkedCompact compact = some compact := by
  have p := checked_compact_properties table compact h
  simp [checkedCompact, p.1, compact_unique_identity compact p.2.1]

private theorem compact_complete {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D)) :
    ResponseTable.completeOn (compactRecords table) tokens = ResponseTable.completeOn table tokens := by
  simp [ResponseTable.completeOn, compact_lookup]

private theorem compact_domains {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) :
    ResponseTable.asDomains (compactRecords table) = ResponseTable.asDomains table := by
  funext key args
  simp [ResponseTable.asDomains, compact_lookup]

theorem checked_compact_replay {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table compact : ResponseTable E D) (model : Atom E R F → Option Bool)
    (h : checkedCompact table = some compact) :
    checkedReplay formula bound free compact model = checkedReplay formula bound free table model := by
  obtain ⟨consistent, equal⟩ := checked_compact_result table compact h
  subst compact
  simp [checkedReplay, compact_consistent table consistent, consistent, compact_domains, compact_complete]

/-- Validating before compaction preserves ordinary rejection as well as
    successful unknown and successful known outcomes, for every input table. -/
def compactReplay {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (model : Atom E R F → Option Bool) : Option (Option Bool) :=
  (checkedCompact table).bind (fun compact => checkedReplay formula bound free compact model)

theorem compact_replay_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (model : Atom E R F → Option Bool) :
    compactReplay formula bound free table model = checkedReplay formula bound free table model := by
  cases h : checkedCompact table with
  | none =>
    have invalid := checked_compact_accepted table
    simp [h] at invalid
    simp [compactReplay, h, checkedReplay, invalid]
  | some compact =>
    simpa [compactReplay, h] using checked_compact_replay formula bound free table compact model h

/-- Comparisons of full keys done by the filtering steps in the optional
    preparation. The consistency guard is a separate cost. -/
def compactPreparationComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D] :
    ResponseTable E D → Nat
  | [] => 0
  | _ :: rest => compactPreparationComparisons rest + (compactRecords rest).length


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Token := RequestToken Bool Nat
private abbrev Table := ResponseTable Bool Nat
private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0, 1⟩, [arg], 0, rfl⟩, false⟩

private def t0 : Token := (0, [false, true])
private def t1 : Token := (0, [true, false])
private def t2 : Token := (1, [false])
private def t3 : Token := (1, [true])
private def tMissing : Token := (2, [])
private def keys := [t0,t1,t2,t3]
private def queries := keys ++ [tMissing]
private def answers : List (Option (List Bool)) := [none, some [], some [false,true,false], some [true,false]]
private def entries : Table := keys.flatMap (fun key => answers.map (fun answer => (key, answer)))

private def refLookup (table : Table) (token : Token) : Option (Option (List Bool)) :=
  (table.find? (fun entry => entry.1 == token)).map Prod.snd
private def refConsistent (table : Table) : Bool :=
  table.all (fun a => table.all (fun b => a.1 != b.1 || a.2 == b.2))
private def refUnique (table : Table) : Table :=
  table.foldl (fun acc entry => if acc.any (fun old => old.1 == entry.1) then acc else acc ++ [entry]) []
private def refCompact (table : Table) : Option Table :=
  if refConsistent table then some (refUnique table) else none
private def refComparisons (table : Table) (token : Token) : Nat :=
  match (table.map Prod.fst).idxOf? token with
  | none => table.length
  | some i => i + 1

private def leaf (mode value : Bool) : Option Bool := if mode then some value else none
private def model (mode : Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  match a.arguments with
  | [x] => leaf mode x
  | _ => none
private def refQuant (ex : Bool) (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some ex) then some ex
  else if values.any (· == none) then none else some (!ex)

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

private def refReplay (table : Table) (tag : Nat) (mode : Bool) : Option (Option Bool) :=
  if !refConsistent table then none else
    let token := if tag == 1 then t1 else t0
    match refLookup table token with
    | none => none
    | some members =>
      if tag == 2 then
        match members with
        | none => some none
        | some xs =>
          let records := xs.map (fun x => refLookup table (1,[x]))
          if records.all Option.isSome then
            some (refQuant true (records.map (fun record =>
              (record.getD none).bind (fun ys => refQuant false (ys.map (leaf mode))))))
          else none
      else if tag == 3 then
        let l := members.bind (fun xs => refQuant false (xs.map (leaf mode)))
        let r := members.bind (fun xs => refQuant false (xs.map (fun x => (leaf mode x).map (! ·))))
        some (refQuant false [l,r])
      else some (members.bind (fun xs => refQuant (tag == 0) (xs.map (leaf mode))))

private def run (formula : Fm 0) (table : Table) (mode : Bool) : Option (Option Bool) :=
  checkedReplay formula Fin.elim0 (fun _ => none) table (model mode)
private def runCompact (formula : Fm 0) (table : Table) (mode : Bool) : Option (Option Bool) :=
  compactReplay formula Fin.elim0 (fun _ => none) table (model mode)

private def test (table : Table) : Bool :=
  checkedCompact table == refCompact table &&
  (match checkedCompact table with
   | none => !refConsistent table
   | some compact =>
     ResponseTable.consistent compact &&
     checkedCompact compact == some compact &&
     compact.length == (refUnique table).length &&
     queries.all (fun token =>
       ResponseTable.lookup compact token == refLookup table token &&
       ResponseTable.lookupComparisons compact token == refComparisons (refUnique table) token &&
       decide (ResponseTable.lookupComparisons compact token ≤ ResponseTable.lookupComparisons table token))) &&
  [0,1,2,3].all (fun tag => [false,true].all (fun mode =>
    let expected := refReplay table tag mode
    run (form tag) table mode == expected &&
    runCompact (form tag) table mode == expected &&
    runCompact (form tag).optimizeNormal table mode == expected))

private def tables : Nat → List Table
  | 0 => [[]]
  | n+1 => entries.flatMap (fun entry => (tables n).map (fun rest => entry :: rest))

private def matrix := [0,1,2,3].flatMap tables
example : matrix.length = 4369 := by native_decide
example : matrix.all test = true := by native_decide

-- Extra fixtures exercise ordered inputs, conflicts after many equal
-- repeats and a nested complete table that needs both bound parameters.
private def repeated : Table :=
  [(t0,some [false,true,false]),(t2,none),(t0,some [false,true,false]),(t1,some []),
    (t3,some [true,false]),(t2,none),(t1,some [])]
example : test repeated = true := by decide
example : test (repeated ++ [(t2,some [])]) = true := by decide
example : test (repeated ++ [(t0,some [true,false])]) = true := by decide
example : test (repeated.filter (fun entry => entry.1 != t3)) = true := by decide

private def fixtureFormula (repeats : Nat) (ex : Bool) : Fm 0 :=
  let domain : Domain Bool (Sum (Fin 1) Nat) Nat := .request 0 [.variable (.inl 0)]
  let l : Fm 2 := .any (.request 1 [.variable (.inl 0), .variable (.inl 1)]) (atom (.variable (.inl 0)))
  let r : Fm 2 := .any (.request 2 [.variable (.inl 1), .variable (.inl 0)]) (atom (.variable (.inl 0)))
  .every (.fixed (List.replicate repeats false ++ [true])) (separatePair ex domain domain l r)

private def fixtureResolver (answer : Option (List Bool)) : Domains Bool Nat := fun key args =>
  if key = 0 then answer else if key = 1 then some args else none

private def trace (formula : Fm 0) (domains : Domains Bool Nat) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => none) domains

-- Exact metric for the full valid eager replay path in units of complete
-- key comparisons: consistency (lookup per stored record), plus trace,
-- coverage and evaluation (one lookup per visited token in each traversal).
-- It ignores response-equality cost and list allocation; it is not wall time.
private def replayMetric (table : Table) (tokens : List Token) : Nat :=
  (table.map (fun entry => ResponseTable.lookupComparisons table entry.1)).sum +
    3 * (tokens.map (ResponseTable.lookupComparisons table)).sum

private def refReplayMetric (table : Table) (tokens : List Token) : Nat :=
  (table.map (fun entry => refComparisons table entry.1)).sum +
    3 * (tokens.map (refComparisons table)).sum

private def refPrep : Table → Nat
  | [] => 0
  | _ :: rest => (refUnique rest).length + refPrep rest

private def benchmark (repeats : Nat) (ex : Bool) (answer : Option (List Bool)) :
    Nat × Nat × Nat × Nat × Nat × Bool :=
  let f := fixtureFormula repeats ex
  let src := fixtureResolver answer
  let tokens := trace f src
  let optimized := trace f.optimizeNormal src
  let table := captureResponses tokens src
  let compact := (checkedCompact table).getD []
  let prep := compactPreparationComparisons table +
    (table.map (fun entry => ResponseTable.lookupComparisons table entry.1)).sum
  let before := replayMetric table optimized
  let after := replayMetric compact optimized
  (table.length, compact.length, before, after, prep,
    compact == refUnique table &&
    compactPreparationComparisons table == refPrep table &&
    before == refReplayMetric table optimized &&
    after == refReplayMetric (refUnique table) optimized &&
    run f table true == run f compact true &&
    run f.optimizeNormal table true == run f.optimizeNormal compact true)

private def samples :=
  [1,2,4,8].flatMap (fun repeats => [false,true].flatMap (fun ex => answers.map (benchmark repeats ex)))

example : samples.length = 32 := by native_decide
example : samples.all (fun r => r.2.2.2.2.2) = true := by native_decide
example : (samples.map Prod.fst).sum = 684 := by native_decide
example : (samples.map (fun r => r.2.1)).sum = 192 := by native_decide
example : (samples.map (fun r => r.2.2.1)).sum = 18484 := by native_decide
example : (samples.map (fun r => r.2.2.2.1)).sum = 6748 := by native_decide
example : (samples.map (fun r => r.2.2.2.2.1)).sum = 9612 := by native_decide

example : checkedCompact [(t0,none),(t1,some [])] = some [(t0,none),(t1,some [])] ∧
    compactPreparationComparisons [(t0,none),(t1,some [])] = 1 := by decide

theorem unchecked_drop_can_hide_conflict :
    checkedCompact [(t0, none),(t0,some [])] = none ∧
    compactRecords [(t0,none),(t0,some [])] = [(t0,none)] := by decide


/-! Safe structural characterization for the fused checked constructor.
The original private raw compactor remains inaccessible. -/
def headCompatible {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (entry : RequestToken E D × Option (List E)) (table : ResponseTable E D) : Bool :=
  match ResponseTable.lookup table entry.1 with
  | none => true
  | some answer => decide (answer = entry.2)

private theorem lookup_some_entry {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (key : RequestToken E D) (answer : Option (List E))
    (h : ResponseTable.lookup table key = some answer) : (key, answer) ∈ table := by
  induction table with
  | nil => simp [ResponseTable.lookup] at h
  | cons entry rest ih =>
    rcases entry with ⟨entryKey, value⟩
    by_cases same : entryKey = key
    · subst entryKey
      simp [ResponseTable.lookup] at h
      subst value
      simp
    · simp [ResponseTable.lookup, same] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem member_has_answer {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (entry : RequestToken E D × Option (List E))
    (h : entry ∈ table) : ∃ answer, ResponseTable.lookup table entry.1 = some answer := by
  induction table with
  | nil => simp at h
  | cons head rest ih =>
    by_cases same : head.1 = entry.1
    · rcases head with ⟨key,value⟩
      change key = entry.1 at same
      exact ⟨value, by simp [ResponseTable.lookup, same]⟩
    · have mem : entry ∈ rest := List.mem_cons.mp h |>.resolve_left (fun eq => same (congrArg Prod.fst eq.symm))
      obtain ⟨answer, found⟩ := ih mem
      exact ⟨answer, by rcases head with ⟨key,value⟩; simp [ResponseTable.lookup, same, found]⟩

private theorem consistent_pairs {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) :
    ResponseTable.consistent table = true ↔
      ∀ a ∈ table, ∀ b ∈ table, a.1 = b.1 → a.2 = b.2 := by
  constructor
  · intro h a ha b hb same
    have lookupA := of_decide_eq_true (List.all_eq_true.mp h a ha)
    have lookupB := of_decide_eq_true (List.all_eq_true.mp h b hb)
    rw [same] at lookupA
    exact Option.some.inj (lookupA.symm.trans lookupB)
  · intro h
    apply List.all_eq_true.mpr
    intro entry mem
    obtain ⟨value, found⟩ := member_has_answer table entry mem
    have eq := h (entry.1,value) (lookup_some_entry table entry.1 value found) entry mem rfl
    change value = entry.2 at eq
    simp [found, eq]

private theorem consistent_cons_iff {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (entry : RequestToken E D × Option (List E)) (rest : ResponseTable E D) :
    ResponseTable.consistent (entry :: rest) = true ↔
      ResponseTable.consistent rest = true ∧ headCompatible entry rest = true := by
  constructor
  · intro h
    have pairs := (consistent_pairs (entry :: rest)).mp h
    constructor
    · apply (consistent_pairs rest).mpr
      intro a ha b hb same
      exact pairs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) same
    · unfold headCompatible
      cases found : ResponseTable.lookup rest entry.1 with
      | none => rfl
      | some value =>
        have eq := pairs (entry.1,value) (List.mem_cons_of_mem _ (lookup_some_entry rest entry.1 value found))
          entry (List.mem_cons_self) rfl
        change value = entry.2 at eq
        simp [eq]
  · rintro ⟨tail, compatible⟩
    have sameTail (a : RequestToken E D × Option (List E)) (mem : a ∈ rest)
        (same : a.1 = entry.1) : a.2 = entry.2 := by
      have found := of_decide_eq_true (List.all_eq_true.mp tail a mem)
      rw [same] at found
      simpa [headCompatible, found] using compatible
    apply (consistent_pairs (entry :: rest)).mpr
    intro a ha b hb same
    rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
    · rw [ea, eb]
    · subst a
      exact (sameTail b mb same.symm).symm
    · subst b
      exact sameTail a ma same
    · exact (consistent_pairs rest).mp tail a ma b mb same

/-- Decompose the checked constructor without exposing its unsafe raw
    intermediate. Used by the next checked implementation, with exact
    leftmost order and exact contradiction rejection. -/
theorem checked_compact_cons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (entry : RequestToken E D × Option (List E)) (rest : ResponseTable E D) :
    checkedCompact (entry :: rest) =
      (checkedCompact rest).bind (fun compact =>
        if headCompatible entry compact then
          some (entry :: compact.filter (fun other => decide (other.1 ≠ entry.1)))
        else none) := by
  have equivalence := consistent_cons_iff entry rest
  have boolEq : ResponseTable.consistent (entry :: rest) =
      (ResponseTable.consistent rest && headCompatible entry rest) := by
    cases a : ResponseTable.consistent (entry :: rest) <;>
      cases b : ResponseTable.consistent rest <;>
      cases c : headCompatible entry rest <;> simp_all
  have compatible : headCompatible entry (compactRecords rest) = headCompatible entry rest := by
    simp [headCompatible, compact_lookup]
  cases h : ResponseTable.consistent rest <;>
    cases hc : headCompatible entry rest <;>
    simp [checkedCompact, boolEq, h, hc, compatible, compactRecords, withoutKey]

theorem compact_preparation_step_ge {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (entry : RequestToken E D × Option (List E)) (rest : ResponseTable E D) :
    compactPreparationComparisons rest ≤ compactPreparationComparisons (entry :: rest) := by
  simp [compactPreparationComparisons]

theorem compact_preparation_step_size {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (entry : RequestToken E D × Option (List E)) (rest compact : ResponseTable E D)
    (h : checkedCompact rest = some compact) :
    compactPreparationComparisons (entry :: rest) =
      compactPreparationComparisons rest + compact.length := by
  rw [(checked_compact_result rest compact h).2]
  rfl


/-! ORIGIN-24 support: the checked first-occurrence constructor commutes
with appending observations. Keep the unvalidated raw operation private. -/
theorem checked_compact_of_unique {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (consistent : ResponseTable.consistent table = true)
    (unique : table.Pairwise (fun a b => a.1 ≠ b.1)) :
    checkedCompact table = some table := by
  simp [checkedCompact, consistent, compact_unique_identity table unique]

private theorem compact_snoc_raw {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (entry : RequestToken E D × Option (List E)) :
    compactRecords (table ++ [entry]) =
      if (ResponseTable.lookup table entry.1).isNone then compactRecords table ++ [entry]
      else compactRecords table := by
  induction table with
  | nil => simp [compactRecords, withoutKey, ResponseTable.lookup]
  | cons head rest ih =>
    rcases head with ⟨key,answer⟩
    by_cases same : key = entry.1
    · subst key
      cases found : ResponseTable.lookup rest entry.1 <;>
        simp [compactRecords, ResponseTable.lookup, found, ih, withoutKey, List.filter_append]
    · have diff : entry.1 ≠ key := Ne.symm same
      cases found : ResponseTable.lookup rest entry.1 <;>
        simp [compactRecords, ResponseTable.lookup, same, diff, found, ih, withoutKey, List.filter_append]

private theorem consistent_snoc_iff {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (entry : RequestToken E D × Option (List E)) :
    ResponseTable.consistent (table ++ [entry]) = true ↔
      ResponseTable.consistent table = true ∧ headCompatible entry table = true := by
  rw [← consistent_cons_iff entry table]
  rw [consistent_pairs, consistent_pairs]
  constructor
  · intro h a ha b hb same
    apply h a _ b _ same
    · simpa [List.mem_append, List.mem_cons, or_comm] using ha
    · simpa [List.mem_append, List.mem_cons, or_comm] using hb
  · intro h a ha b hb same
    apply h a _ b _ same
    · simpa [List.mem_append, List.mem_cons, or_comm] using ha
    · simpa [List.mem_append, List.mem_cons, or_comm] using hb

/-- Adding an observation checks only the matching answer in the old
    accepted result. A previous refusal remains a refusal. -/
theorem checked_compact_snoc {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (entry : RequestToken E D × Option (List E)) :
    checkedCompact (table ++ [entry]) =
      (checkedCompact table).bind (fun compact =>
        match ResponseTable.lookup compact entry.1 with
        | none => some (compact ++ [entry])
        | some answer => if answer = entry.2 then some compact else none) := by
  have equivalence := consistent_snoc_iff table entry
  have boolEq : ResponseTable.consistent (table ++ [entry]) =
      (ResponseTable.consistent table && headCompatible entry table) := by
    cases a : ResponseTable.consistent (table ++ [entry]) <;>
      cases b : ResponseTable.consistent table <;>
      cases c : headCompatible entry table <;> simp_all
  cases h : ResponseTable.consistent table <;>
    cases looked : ResponseTable.lookup table entry.1 <;>
    simp [checkedCompact, boolEq, h, headCompatible, looked, compact_snoc_raw, compact_lookup]

theorem checked_compact_append_congr {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (first second observations : ResponseTable E D)
    (same : checkedCompact first = checkedCompact second) :
    checkedCompact (first ++ observations) = checkedCompact (second ++ observations) := by
  induction observations generalizing first second with
  | nil => simpa using same
  | cons entry rest ih =>
    have next : checkedCompact (first ++ [entry]) = checkedCompact (second ++ [entry]) := by
      rw [checked_compact_snoc, checked_compact_snoc, same]
    simpa [List.append_assoc] using ih (first ++ [entry]) (second ++ [entry]) next

theorem checked_compact_append_rejected {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table observations : ResponseTable E D) (rejected : checkedCompact table = none) :
    checkedCompact (table ++ observations) = none := by
  induction observations generalizing table with
  | nil => simpa using rejected
  | cons entry rest ih =>
    have next : checkedCompact (table ++ [entry]) = none := by rw [checked_compact_snoc, rejected]; rfl
    simpa [List.append_assoc] using ih (table ++ [entry]) next

end Laiu.OriginQuantification.Dependent
