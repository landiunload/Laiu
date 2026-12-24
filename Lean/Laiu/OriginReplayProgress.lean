import Laiu.OriginStoppedReplay

/-! ORIGIN-27: accepted snapshot extensions cannot move a first missing
record earlier. If that token is still absent the exact diagnostic stays;
if it is supplied, all subsequent failures must occur later. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

def RetainsRecords {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (old new : ResponseTable E D) : Prop :=
  ∀ token answer, ResponseTable.lookup old token = some answer →
    ResponseTable.lookup new token = some answer

/-- This relation concerns actual positions, not the complete unvisited
suffix. A successful old coverage count is preserved exactly. -/
def ScanProgress {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (new : ResponseTable E D) (before after : CoverageScan E D) : Prop :=
  match before with
  | .ok n => after = .ok n
  | .error (i,token) =>
    if (ResponseTable.lookup new token).isNone then after = .error (i,token)
    else match after with
      | .error (j,_) => i < j
      | .ok n => i < n

theorem scan_progress_join {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (new : ResponseTable E D) (a b : CoverageScan E D)
    (tailA tailB : Unit → CoverageScan E D)
    (h : ScanProgress new a b) (ht : ScanProgress new (tailA ()) (tailB ())) :
    ScanProgress new (CoverageScan.thenScan a tailA) (CoverageScan.thenScan b tailB) := by
  cases a with
  | ok n =>
    have same : b = .ok n := h
    subst b
    cases t : tailA () with
    | ok m =>
      have sameTail : tailB () = .ok m := by simpa [t,ScanProgress] using ht
      simp [CoverageScan.thenScan,t,sameTail,ScanProgress]
    | error gap =>
      rcases gap with ⟨i,key⟩
      cases found : ResponseTable.lookup new key with
      | none =>
        have sameTail : tailB () = .error (i,key) := by simpa [t,ScanProgress,found] using ht
        simp [CoverageScan.thenScan,t,sameTail,ScanProgress,found]
      | some answer =>
        cases next : tailB () with
        | ok m =>
          have hn : i < m := by simpa [t,next,ScanProgress,found] using ht
          simp [CoverageScan.thenScan,t,next,ScanProgress,found,hn]
        | error gap =>
          rcases gap with ⟨j,other⟩
          have hn : i < j := by simpa [t,next,ScanProgress,found] using ht
          simp [CoverageScan.thenScan,t,next,ScanProgress,found,hn]
  | error gap =>
    rcases gap with ⟨i,key⟩
    cases found : ResponseTable.lookup new key with
    | none =>
      have same : b = .error (i,key) := by simpa [ScanProgress,found] using h
      subst b
      simp [CoverageScan.thenScan,ScanProgress,found]
    | some answer =>
      cases b with
      | error gap =>
        rcases gap with ⟨j,other⟩
        simpa [CoverageScan.thenScan] using h
      | ok n =>
        have earlier : i < n := by simpa [ScanProgress,found] using h
        cases next : tailB () with
        | ok m => simp [CoverageScan.thenScan,next,ScanProgress,found]; omega
        | error gap =>
          rcases gap with ⟨j,other⟩
          simp [CoverageScan.thenScan,next,ScanProgress,found]; omega

theorem scan_progress_members {A : Type v} {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (new : ResponseTable E D)
    (a b : A → CoverageScan E D) (members : List A)
    (h : ∀ x, ScanProgress new (a x) (b x)) :
    ScanProgress new (scanMembers a members) (scanMembers b members) := by
  induction members with
  | nil => rfl
  | cons x xs ih =>
    exact scan_progress_join new (a x) (b x) _ _ (h x) ih

theorem scan_progress_domain {E : Type u} {V : Type v} {D : Type d}
    [DecidableEq E] [DecidableEq D] (old new : ResponseTable E D) (retain : RetainsRecords old new)
    (domain : Domain E V D) (assignment : V → Option E)
    (a b : List E → CoverageScan E D) (h : ∀ xs, ScanProgress new (a xs) (b xs)) :
    ScanProgress new (scanDomain old domain assignment a) (scanDomain new domain assignment b) := by
  cases domain with
  | fixed members => exact h members
  | request key params =>
    cases args : resolveArgs assignment params with
    | none => simp [scanDomain,args,ScanProgress]
    | some values =>
      cases first : ResponseTable.lookup old (key,values) with
      | none =>
        cases next : ResponseTable.lookup new (key,values) with
        | none => simp [scanDomain,args,first,next,ScanProgress]
        | some answer =>
          cases answer with
          | none => simp [scanDomain,args,first,next,ScanProgress]
          | some members =>
            cases r : b members with
            | ok n => simp [scanDomain,args,first,next,ScanProgress,CoverageScan.thenScan,r]; omega
            | error gap =>
              rcases gap with ⟨i,t⟩
              simp [scanDomain,args,first,next,ScanProgress,CoverageScan.thenScan,r]; omega
      | some answer =>
        have next := retain (key,values) answer first
        cases answer with
        | none => simp [scanDomain,args,first,next,ScanProgress]
        | some members =>
          simp only [scanDomain,args,first,next]
          exact scan_progress_join new (.ok 1) (.ok 1) _ _ rfl (h members)

theorem scan_coverage_progress {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (old new : ResponseTable E D) (retain : RetainsRecords old new)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E) :
    ScanProgress new (formula.scanCoverage bound free old) (formula.scanCoverage bound free new) := by
  induction formula with
  | claim c => rfl
  | negated body ih => exact ih bound
  | andAlso l r ihl ihr =>
    exact scan_progress_join new _ _ _ _ (ihl bound) (ihr bound)
  | orElse l r ihl ihr =>
    exact scan_progress_join new _ _ _ _ (ihl bound) (ihr bound)
  | any domain body ih =>
    simp only [Formula.scanCoverage]
    apply scan_progress_domain old new retain
    intro members
    exact scan_progress_members new _ _ members (fun e => ih (Fin.cases e bound))
  | every domain body ih =>
    simp only [Formula.scanCoverage]
    apply scan_progress_domain old new retain
    intro members
    exact scan_progress_members new _ _ members (fun e => ih (Fin.cases e bound))

theorem snapshot_scan_progress {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (accepted : snapshot.extend observations = some updated)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E) :
    ScanProgress updated.rows
      (formula.scanCoverage bound free snapshot.rows) (formula.scanCoverage bound free updated.rows) :=
  scan_coverage_progress snapshot.rows updated.rows
    (snapshot_extend_existing snapshot updated observations accepted) formula bound free

theorem unfilled_gap_stable {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (accepted : snapshot.extend observations = some updated)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (i : Nat) (token : RequestToken E D)
    (gap : formula.scanCoverage bound free snapshot.rows = .error (i,token))
    (absent : ResponseTable.lookup updated.rows token = none) :
    formula.scanCoverage bound free updated.rows = .error (i,token) := by
  have h := snapshot_scan_progress snapshot updated observations accepted formula bound free
  simpa [gap,ScanProgress,absent] using h

/-- Even a recorded unknown or recorded empty answer fills a missing
record. If another gap appears, it must be strictly later. -/
theorem filled_gap_advances {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (accepted : snapshot.extend observations = some updated)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (i : Nat) (token : RequestToken E D) (answer : Option (List E))
    (gap : formula.scanCoverage bound free snapshot.rows = .error (i,token))
    (filled : ResponseTable.lookup updated.rows token = some answer) :
    match formula.scanCoverage bound free updated.rows with
    | .error (j,_) => i < j
    | .ok n => i < n := by
  have h := snapshot_scan_progress snapshot updated observations accepted formula bound free
  simpa [gap,ScanProgress,filled] using h

theorem successful_count_stable {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (accepted : snapshot.extend observations = some updated)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (count : Nat) (complete : formula.scanCoverage bound free snapshot.rows = .ok count) :
    formula.scanCoverage bound free updated.rows = .ok count := by
  have h := snapshot_scan_progress snapshot updated observations accepted formula bound free
  simpa [complete,ScanProgress] using h

/-- The actual ordered tokens reached by the old stopped scan, including
the first missing token if one occurs. This is a proof projection, not an
extra pass in the diagnostic implementation. -/
def reachedTokens {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : List (RequestToken E D) → List (RequestToken E D)
  | [] => []
  | token :: rest =>
    token :: if (ResponseTable.lookup table token).isNone then [] else reachedTokens table rest

theorem reached_tokens_append {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (xs ys : List (RequestToken E D)) :
    reachedTokens table (xs ++ ys) =
      if ResponseTable.completeOn table xs then xs ++ reachedTokens table ys
      else reachedTokens table xs := by
  induction xs with
  | nil => simp [ResponseTable.completeOn]
  | cons token rest ih =>
    cases found : ResponseTable.lookup table token with
    | none => simp [reachedTokens,ResponseTable.completeOn,found]
    | some answer =>
      have h : ResponseTable.completeOn table (token :: rest) = ResponseTable.completeOn table rest := by
        simp [ResponseTable.completeOn,found]
      rw [List.cons_append,h]
      simp only [reachedTokens,found,Option.isNone_some,Bool.false_eq_true,ite_false,ih]
      cases ResponseTable.completeOn table rest <;> rfl

theorem reached_tokens_take {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (xs : List (RequestToken E D)) :
    reachedTokens table xs = xs.take (scanVisits (scanTokens table xs)) := by
  induction xs with
  | nil => rfl
  | cons token rest ih =>
    cases found : ResponseTable.lookup table token with
    | none => simp [reachedTokens,scanTokens,found,scanVisits]
    | some answer =>
      cases scan : scanTokens table rest with
      | ok n =>
        simp [reachedTokens,scanTokens,found,CoverageScan.thenScan,scan,scanVisits,ih,Nat.add_comm]
      | error gap =>
        rcases gap with ⟨i,t⟩
        simp [reachedTokens,scanTokens,found,CoverageScan.thenScan,scan,scanVisits,ih,Nat.add_comm]
        rw [List.take_cons (by omega)]
        rw [show 1 + (i + 1) - 1 = i + 1 by omega]

/-- Every old reached token is an exact ordered prefix of the new full
trace; if the old trace was complete the full traces are equal. -/
def TraceProgress {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (old : ResponseTable E D) (xs ys : List (RequestToken E D)) : Prop :=
  reachedTokens old xs <+: ys ∧
    (ResponseTable.completeOn old xs = true → ys = xs)

theorem trace_progress_same {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (old : ResponseTable E D) (xs : List (RequestToken E D)) :
    TraceProgress old xs xs := by
  refine ⟨?_,fun _ => rfl⟩
  rw [reached_tokens_take]
  exact List.take_prefix _ _

theorem trace_progress_append {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (old : ResponseTable E D) (a b x y : List (RequestToken E D))
    (h : TraceProgress old a b) (ht : TraceProgress old x y) :
    TraceProgress old (a ++ x) (b ++ y) := by
  constructor
  · rw [reached_tokens_append]
    cases complete : ResponseTable.completeOn old a with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact List.prefix_append_of_prefix h.1
    | true =>
      simp only [ite_true,h.2 complete,List.prefix_append_right_inj]
      exact ht.1
  · intro complete
    have parts : ResponseTable.completeOn old a = true ∧ ResponseTable.completeOn old x = true := by
      simpa [ResponseTable.completeOn,List.all_append] using complete
    rw [h.2 parts.1,ht.2 parts.2]

theorem trace_progress_members {A : Type v} {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (old : ResponseTable E D)
    (a b : A → List (RequestToken E D)) (members : List A)
    (h : ∀ x, TraceProgress old (a x) (b x)) :
    TraceProgress old (members.map a).flatten (members.map b).flatten := by
  induction members with
  | nil => exact trace_progress_same old []
  | cons x xs ih =>
    simpa [List.flatten_cons] using trace_progress_append old (a x) (b x) _ _ (h x) ih

private def domainTrace {E : Type u} {V : Type v} {D : Type d}
    [DecidableEq E] [DecidableEq D] (table : ResponseTable E D)
    (domain : Domain E V D) (assignment : V → Option E)
    (run : List E → List (RequestToken E D)) : List (RequestToken E D) :=
  domain.requestTrace assignment ++
    match domain.resolve assignment (ResponseTable.asDomains table) with
    | none => []
    | some members => run members

private theorem trace_progress_domain {E : Type u} {V : Type v} {D : Type d}
    [DecidableEq E] [DecidableEq D] (old new : ResponseTable E D) (retain : RetainsRecords old new)
    (domain : Domain E V D) (assignment : V → Option E)
    (a b : List E → List (RequestToken E D))
    (h : ∀ xs, TraceProgress old (a xs) (b xs)) :
    TraceProgress old (domainTrace old domain assignment a) (domainTrace new domain assignment b) := by
  cases domain with
  | fixed members => exact h members
  | request key params =>
    cases args : resolveArgs assignment params with
    | none =>
      simpa [domainTrace,Domain.requestTrace,Domain.resolve,args] using
        (trace_progress_same old [])
    | some values =>
      cases found : ResponseTable.lookup old (key,values) with
      | none =>
        cases next : ResponseTable.lookup new (key,values) with
        | none =>
          simpa [domainTrace,Domain.requestTrace,Domain.resolve,args,ResponseTable.asDomains,found,next] using
            (trace_progress_same old [(key,values)])
        | some answer =>
          cases answer with
          | none =>
            simpa [domainTrace,Domain.requestTrace,Domain.resolve,args,ResponseTable.asDomains,found,next] using
              (trace_progress_same old [(key,values)])
          | some members =>
            simp [domainTrace,Domain.requestTrace,Domain.resolve,args,ResponseTable.asDomains,found,next,
              TraceProgress,reachedTokens,ResponseTable.completeOn]
      | some answer =>
        have next := retain (key,values) answer found
        cases answer with
        | none =>
          simpa [domainTrace,Domain.requestTrace,Domain.resolve,args,ResponseTable.asDomains,found,next] using
            (trace_progress_same old [(key,values)])
        | some members =>
          simpa [domainTrace,Domain.requestTrace,Domain.resolve,args,ResponseTable.asDomains,found,next] using
            trace_progress_append old [(key,values)] [(key,values)] _ _
              (trace_progress_same old [(key,values)]) (h members)

theorem formula_trace_progress {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (old new : ResponseTable E D) (retain : RetainsRecords old new)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E) :
    TraceProgress old (formula.lookupTrace bound free (ResponseTable.asDomains old))
      (formula.lookupTrace bound free (ResponseTable.asDomains new)) := by
  induction formula with
  | claim c => exact trace_progress_same old []
  | negated body ih => exact ih bound
  | andAlso l r ihl ihr =>
    exact trace_progress_append old _ _ _ _ (ihl bound) (ihr bound)
  | orElse l r ihl ihr =>
    exact trace_progress_append old _ _ _ _ (ihl bound) (ihr bound)
  | any domain body ih =>
    exact trace_progress_domain old new retain domain (environment bound free) _ _
      (fun members => trace_progress_members old _ _ members (fun e => ih (Fin.cases e bound)))
  | every domain body ih =>
    exact trace_progress_domain old new retain domain (environment bound free) _ _
      (fun members => trace_progress_members old _ _ members (fun e => ih (Fin.cases e bound)))

theorem progress_visits_le {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (new : ResponseTable E D) (a b : CoverageScan E D) (h : ScanProgress new a b) :
    scanVisits a ≤ scanVisits b := by
  cases a with
  | ok n =>
    have same : b = .ok n := h
    subst b
    exact Nat.le_refl _
  | error gap =>
    rcases gap with ⟨i,t⟩
    cases found : ResponseTable.lookup new t with
    | none =>
      have same : b = .error (i,t) := by simpa [ScanProgress,found] using h
      subst b
      exact Nat.le_refl _
    | some answer =>
      cases b with
      | ok n =>
        have advance : i < n := by simpa [ScanProgress,found] using h
        simp [scanVisits]; omega
      | error gap =>
        rcases gap with ⟨j,key⟩
        have advance : i < j := by simpa [ScanProgress,found] using h
        simp [scanVisits]; omega

/-- The old *stopped* trace, including the first failed lookup, is a prefix
of the new stopped trace, not just of the new full trace. -/
theorem stopped_trace_prefix {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (old new : ResponseTable E D) (retain : RetainsRecords old new)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E) :
    reachedTokens old (formula.lookupTrace bound free (ResponseTable.asDomains old)) <+:
      reachedTokens new (formula.lookupTrace bound free (ResponseTable.asDomains new)) := by
  let xs := formula.lookupTrace bound free (ResponseTable.asDomains old)
  let ys := formula.lookupTrace bound free (ResponseTable.asDomains new)
  have h : reachedTokens old xs <+: ys := (formula_trace_progress old new retain formula bound free).1
  have hn := progress_visits_le new _ _ (scan_coverage_progress old new retain formula bound free)
  rw [scan_coverage_exact,scan_coverage_exact] at hn
  change scanVisits (scanTokens old xs) ≤ scanVisits (scanTokens new ys) at hn
  change reachedTokens old xs <+: reachedTokens new ys
  rw [reached_tokens_take] at h
  rw [reached_tokens_take,reached_tokens_take]
  rcases h with ⟨tail,hs⟩
  have sz : (xs.take (scanVisits (scanTokens old xs))).length = scanVisits (scanTokens old xs) := by
    simp [List.length_take, Nat.min_eq_left (stopped_visits_le old xs)]
  have original : ys.take (scanVisits (scanTokens old xs)) = xs.take (scanVisits (scanTokens old xs)) := by
    rw [← hs,List.take_append_of_le_length (Nat.le_of_eq sz.symm),List.take_of_length_le (Nat.le_of_eq sz)]
  rw [← original]
  have subset : (ys.take (scanVisits (scanTokens new ys))).take
      (scanVisits (scanTokens old xs)) = ys.take (scanVisits (scanTokens old xs)) := by
    rw [List.take_take,Nat.min_eq_left hn]
  rw [← subset]
  exact List.take_prefix _ _

theorem snapshot_stopped_trace_prefix {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (accepted : snapshot.extend observations = some updated)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E) :
    reachedTokens snapshot.rows (formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows)) <+:
      reachedTokens updated.rows (formula.lookupTrace bound free (ResponseTable.asDomains updated.rows)) :=
  stopped_trace_prefix snapshot.rows updated.rows
    (snapshot_extend_existing snapshot updated observations accepted) formula bound free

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
private def t0 : Token := (0,[false,true])
private def t1 : Token := (0,[true,false])
private def t2 : Token := (1,[false])
private def t3 : Token := (1,[true])
private def keys : List Token := [t0,t1,t2,t3]
private def answers : List (Option (List Bool)) := [none,some [],some [false,true,false]]
private def entries : Table := keys.flatMap (fun t => answers.map (fun a => (t,a)))
private def tables : Nat → List Table
  | 0 => [[]]
  | n+1 => entries.flatMap (fun entry => (tables n).map (fun xs => entry::xs))
private def matrix := [0,1,2].flatMap tables
private def pairs := matrix.flatMap (fun a => matrix.map (fun b => (a,b)))
private def trace (f : Fm 0) (t : Table) :=
  f.lookupTrace Fin.elim0 (fun _ => none) (ResponseTable.asDomains t)
private def scan (f : Fm 0) (t : Table) :=
  f.scanCoverage Fin.elim0 (fun _ => none) t
private def refLookup (table : Table) (token : Token) :=
  (table.find? (fun row => row.1 == token)).map Prod.snd
private def refValid (table : Table) : Bool :=
  table.all (fun a => table.all (fun b => a.1 != b.1 || a.2 == b.2))
private def refTrace (table : Table) (tag : Nat) : List Token :=
  let dependent := t0 :: (((refLookup table t0).getD none).getD []).map (fun x => (1,[x]))
  match tag with
  | 0 => [t0]
  | 1 => [t1]
  | 2 => dependent
  | 3 => dependent ++ [t1]
  | 4 => t1 :: dependent
  | 5 => [t2,t3,t2]
  | _ => []
private def refGap (table : Table) (tokens : List Token) : Option (Nat × Token) :=
  match tokens.findIdx? (fun token => (refLookup table token).isNone) with
  | none => none
  | some i => tokens[i]?.map (fun t => (i,t))
private def refReached (table : Table) (tokens : List Token) : List Token :=
  match refGap table tokens with
  | none => tokens
  | some (i,_) => tokens.take (i+1)
private def refProgress (new : Table) (a b : List Token) (old : Table) : Bool :=
  match refGap old a with
  | none => a == b && (refGap new b).isNone
  | some (i,t) =>
    if (refLookup new t).isNone then refGap new b == some (i,t)
    else match refGap new b with
      | none => i < b.length
      | some (j,_) => i < j
private def checkForm (old new : Table) (f : Fm 0) (tag : Nat) : Bool :=
  let a := refTrace old tag
  let b := refTrace new tag
  let ra := refReached old a
  let rb := refReached new b
  trace f old == a && trace f new == b &&
  reachedTokens old a == ra && reachedTokens new b == rb &&
  scanView (scan f old) == refGap old a && scanView (scan f new) == refGap new b &&
  scanVisits (scan f old) == ra.length && scanVisits (scan f new) == rb.length &&
  rb.take ra.length == ra && refProgress new a b old
private def checkPair (old extra : Table) : Bool :=
  match CheckedSnapshot.fromRaw old with
  | none => !refValid old
  | some a =>
    match a.extend extra with
    | none => !refValid (old ++ extra)
    | some b =>
      refValid (old ++ extra) &&
      keys.all (fun t => refLookup (old ++ extra) t == ResponseTable.lookup b.rows t) &&
      (forms.zipIdx).all (fun (f,i) => checkForm a.rows b.rows f i)
example : pairs.length = 24649 := by native_decide
example : pairs.all (fun (old,extra) => checkPair old extra) = true := by native_decide

private def counts (old extra : Table) : Nat × Nat × Nat × Nat × Nat :=
  match CheckedSnapshot.fromRaw old with
  | none => (0,1,0,0,0)
  | some a =>
    match a.extend extra with
    | none => (0,1,0,0,0)
    | some b =>
      let classifications := forms.map (fun f =>
        match scan f a.rows with
        | .ok _ => (1,0,0)
        | .error (_,t) =>
          if (ResponseTable.lookup b.rows t).isNone then (0,1,0) else (0,0,1))
      (1,0,(classifications.map (·.1)).sum,(classifications.map (·.2.1)).sum,
        (classifications.map (·.2.2)).sum)
private def totals := pairs.foldl (fun (a,b,c,d,e) (old,extra) =>
  let (f,g,h,i,j) := counts old extra
  (a+f,b+g,c+h,d+i,e+j)) (0,0,0,0,0)
example : totals = (8953,15696,21787,17748,23136) := by native_decide
#eval totals

private def longOld : Table := [(t0,some [false,true,false]),(t2,some [true]),(t2,some [true])]
example : checkPair longOld [(t3,none),(t1,some [])] = true := by decide
example : checkPair longOld [(t2,some [])] = true := by decide

/-- Adding a missing root can insert new requests *before* an old unvisited
suffix. Only the reached prefix is promised, not the old full trace. -/
theorem later_suffix_not_preserved :
    trace (.andAlso (.any rootA nested) (.every rootB leaf)) [] = [t0,t1] ∧
    trace (.andAlso (.any rootA nested) (.every rootB leaf)) [(t0,some [false,true])] =
      [t0,t2,t3,t1] ∧
    reachedTokens [] [t0,t1] = [t0] := by exact ⟨rfl,rfl,rfl⟩

end Laiu.OriginQuantification.Dependent
