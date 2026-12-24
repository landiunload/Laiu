import Laiu.OriginQuantification
import Laiu.Quantifiers

/-! ORIGIN-07: conditional lowering of two positive quantified participants.
Individual participation and participation witnessed by some eligible group
are different source predicates. Neither a domain nor a group witness is
inferred from a surface expression. No change to human syntax. -/
namespace Laiu.OriginParticipantBridge

open OriginSemantics OriginBinding OriginQuantification
universe u v

inductive AgentMode where
  | individual
  | eligibleGroup
  deriving BEq, DecidableEq, Repr

structure Key where
  agentNoun : String
  mode : AgentMode
  predicate : Voice.Predicate
  deriving DecidableEq

abbrev Closed (E : Type u) (F : Type v) := Formula E Empty Key F 0

def agentMode : Quantifiers.Quantity → AgentMode
  | .participation .each => .individual
  | _ => .eligibleGroup

def positiveAgent (q : Quantifiers.Quantity) : Bool := q != .none
def positivePatient (q : Quantifiers.Quantity) : Bool :=
  q == .some || q == .participation .all

private def existential (q : Quantifiers.Quantity) := q == .some

/-- This predicate carries the group denotation of existing Quantifiers.
    A group witness need not be a singleton, and the witness may vary
    with the actor and patient. -/
def participates {E : Type u} (world : Quantifiers.Situation E)
    (key : Key) (actor patient : E) : Prop :=
  match key.mode with
  | .individual => world.action key.predicate (· = actor) patient
  | .eligibleGroup =>
      ∃ group, (∀ member, group member → world.domain key.agentNoun member) ∧
        group actor ∧ world.action key.predicate group patient

def atomModel {E : Type u} {F : Type v}
    (test : F → Key → E → E → Option Bool) (atom : Atom E Key F) : Option Bool :=
  match atom.arguments with
  | [actor, patient] => test atom.scope atom.relation.key actor patient
  | _ => none

private def wrap {E : Type u} {F : Type v} {n : Nat}
    (q : Quantifiers.Quantity) (domain : List E)
    (body : Formula E Empty Key F (n + 1)) : Formula E Empty Key F n :=
  if existential q then .any domain body else .every domain body

private def body {E : Type u} {F : Type v} (scope : F) (key : Key)
    (passive : Bool) : Formula E Empty Key F 2 :=
  .claim ⟨⟨⟨key, 2⟩,
    [.variable (.inl (if passive then 0 else 1)),
     .variable (.inl (if passive then 1 else 0))], scope, rfl⟩, false⟩

private def build {E : Type u} {F : Type v}
    (scope : F) (actorNoun : String) (predicate : Voice.Predicate)
    (a p : Quantifiers.Quantity) (actors patients : List E) (passive : Bool) : Closed E F :=
  let atom := body scope ⟨actorNoun, agentMode a, predicate⟩ passive
  if passive then wrap p patients (wrap a actors atom)
  else wrap a actors (wrap p patients atom)

/-- Explicit complete finite domains are required for both arguments.
    Negative and collective clauses are not in this fragment; refusing
    them does not mean they are false. -/
def lower? {E : Type u} {F : Type v} (scope : F)
    (domains : String → Option (List E)) (clause : Quantifiers.Clause) :
    Option (Closed E F) :=
  match clause.agent, clause.patient with
  | .quantified a actor false, .quantified p patient false =>
    if clause.jointly || clause.predicate.negative || !(positiveAgent a) || !(positivePatient p)
    then none
    else match domains actor, domains patient with
      | some actors, some patients =>
        some (build scope actor clause.predicate a p actors patients clause.passive)
      | _, _ => none
  | _, _ => none

def evaluate {E : Type u} {F : Type v} (formula : Closed E F)
    (test : F → Key → E → E → Option Bool) : Option Bool :=
  formula.eval Fin.elim0 Empty.elim (atomModel test)

private def fold (q : Quantifiers.Quantity) (values : List (Option Bool)) :=
  if existential q then someTruth values else allTruth values

private def quantBool {E : Type u} (q : Quantifiers.Quantity) (domain : List E)
    (test : E → Bool) : Bool :=
  if existential q then domain.any test else domain.all test

private theorem fold_total {E : Type u} (q : Quantifiers.Quantity) (domain : List E)
    (test : E → Bool) :
    fold q (domain.map (fun x => some (test x))) = some (quantBool q domain test) := by
  unfold fold quantBool
  split
  · have known : none ∉ domain.map (fun x => some (test x)) := by simp
    rw [someTruth]
    by_cases h : domain.any test = true
    · have h' : some true ∈ domain.map (fun x => some (test x)) := by
        obtain ⟨x, hx, value⟩ := List.any_eq_true.mp h
        exact List.mem_map.mpr ⟨x, hx, by simp [value]⟩
      simp [h, h']
    · have h' : some true ∉ domain.map (fun x => some (test x)) := by
        intro found
        obtain ⟨x, hx, value⟩ := List.mem_map.mp found
        exact h (List.any_eq_true.mpr ⟨x, hx, Option.some.inj value⟩)
      simp [h, h', known]
  · have known : none ∉ domain.map (fun x => some (test x)) := by simp
    rw [allTruth]
    by_cases h : domain.all test = true
    · have h' : some false ∉ domain.map (fun x => some (test x)) := by
        intro found
        obtain ⟨x, hx, value⟩ := List.mem_map.mp found
        have good := List.all_eq_true.mp h x hx
        rw [Option.some.inj value] at good
        contradiction
      simp [h, h', known]
    · have h' : some false ∈ domain.map (fun x => some (test x)) := by
        classical
        apply Classical.byContradiction
        intro absent
        apply h
        apply List.all_eq_true.mpr
        intro x hx
        cases value : test x with
        | true => rfl
        | false => exact False.elim (absent (List.mem_map.mpr ⟨x, hx, by simp [value]⟩))
      simp [h, h']

private theorem cases_one {E : Type u} (zero : E) (succ : Fin 1 → E) :
    Fin.cases zero succ (1 : Fin 2) = succ 0 := by
  exact Fin.cases_succ (0 : Fin 1)

private theorem evaluate_build {E : Type u} {F : Type v} (scope : F)
    (actorNoun : String) (predicate : Voice.Predicate)
    (a p : Quantifiers.Quantity) (actors patients : List E) (passive : Bool)
    (test : F → Key → E → E → Option Bool) :
    evaluate (build scope actorNoun predicate a p actors patients passive) test =
      let relation := test scope ⟨actorNoun, agentMode a, predicate⟩
      if passive then fold p (patients.map (fun patient =>
        fold a (actors.map (fun actor => relation actor patient))))
      else fold a (actors.map (fun actor => fold p (patients.map (relation actor)))) := by
  cases passive <;> cases a <;> cases p <;>
    simp [evaluate, build, wrap, fold, body, Formula.eval, environment,
      OpenClaim.ground, resolveArgs, Argument.resolve, Claim.truth, atomModel, existential,
      cases_one]

private theorem total_build {E : Type u} {F : Type v} (scope : F)
    (actorNoun : String) (predicate : Voice.Predicate)
    (a p : Quantifiers.Quantity) (actors patients : List E) (passive : Bool)
    (test : F → Key → E → E → Bool) :
    evaluate (build scope actorNoun predicate a p actors patients passive)
      (fun frame key actor patient => some (test frame key actor patient)) =
      some (let relation := test scope ⟨actorNoun, agentMode a, predicate⟩
      if passive then quantBool p patients (fun patient =>
        quantBool a actors (fun actor => relation actor patient))
      else quantBool a actors (fun actor => quantBool p patients (relation actor))) := by
  rw [evaluate_build]
  cases passive
  · simp only [Bool.false_eq_true, ite_false]
    rw [show (actors.map (fun actor => fold p (patients.map fun patient =>
        some (test scope ⟨actorNoun, agentMode a, predicate⟩ actor patient)))) =
      actors.map (fun actor => some (quantBool p patients (test scope ⟨actorNoun, agentMode a, predicate⟩ actor))) from
      List.map_congr_left (fun actor _ => fold_total p patients _)]
    exact fold_total a actors _
  · simp only [ite_true]
    rw [show (patients.map (fun patient => fold a (actors.map fun actor =>
        some (test scope ⟨actorNoun, agentMode a, predicate⟩ actor patient)))) =
      patients.map (fun patient => some (quantBool a actors (fun actor =>
        test scope ⟨actorNoun, agentMode a, predicate⟩ actor patient))) from
      List.map_congr_left (fun patient _ => fold_total a actors _)]
    exact fold_total p patients _

private def bind {E : Type u} (q : Quantifiers.Quantity) (dom : E → Prop)
    (test : E → Prop) : Prop :=
  if existential q then ∃ x, dom x ∧ test x else ∀ x, dom x → test x

private theorem quantBool_true {E : Type u} (q : Quantifiers.Quantity) (domain : List E)
    (dom : E → Prop) (test : E → Bool) (statement : E → Prop)
    (complete : ∀ x, x ∈ domain ↔ dom x)
    (agrees : ∀ x, test x = true ↔ statement x) :
    quantBool q domain test = true ↔ bind q dom statement := by
  unfold quantBool bind
  split <;> simp [List.any_eq_true, List.all_eq_true, complete, agrees]

private theorem source_shape {E : Type u}
    (world : Quantifiers.Situation E) (actor patient : String)
    (a p : Quantifiers.Quantity) (predicate : Voice.Predicate) (passive : Bool)
    (aAllowed : positiveAgent a = true) (pAllowed : positivePatient p = true)
    (positive : predicate.negative = false) :
    (Quantifiers.Clause.mk passive (.quantified a actor false)
      (.quantified p patient false) predicate false).holds world ↔
    let relation := participates world ⟨actor, agentMode a, predicate⟩
    if passive then bind p (world.domain patient) (fun item =>
      bind a (world.domain actor) (fun person => relation person item))
    else bind a (world.domain actor) (fun person =>
      bind p (world.domain patient) (relation person)) := by
  rcases predicate with ⟨verb, neg, phase, time, result, spatial⟩
  cases neg
  · cases a with
    | none => simp [positiveAgent] at aAllowed
    | some => cases p <;> cases passive <;>
        first | rfl | simp [positivePatient] at pAllowed
    | participation mode => cases mode <;> cases p <;> cases passive <;>
        first | rfl | simp [positivePatient] at pAllowed
  · contradiction

/-- Explicit complete source domains and a total decision of the exact
    source participation predicate are required. No equivalence to a
    singleton event is assumed for group participation. -/
theorem lowering_preserves {E : Type u} {F : Type v} (world : Quantifiers.Situation E)
    (scope : F) (domains : String → Option (List E)) (actor patient : String)
    (a p : Quantifiers.Quantity) (predicate : Voice.Predicate) (passive : Bool)
    (actors patients : List E) (test : F → Key → E → E → Bool)
    (aAllowed : positiveAgent a = true) (pAllowed : positivePatient p = true)
    (positive : predicate.negative = false)
    (haveActors : domains actor = some actors) (havePatients : domains patient = some patients)
    (completeActors : ∀ x, x ∈ actors ↔ world.domain actor x)
    (completePatients : ∀ y, y ∈ patients ↔ world.domain patient y)
    (agrees : ∀ x y, test scope ⟨actor, agentMode a, predicate⟩ x y = true ↔
      participates world ⟨actor, agentMode a, predicate⟩ x y) :
    (lower? scope domains ⟨passive, .quantified a actor false,
      .quantified p patient false, predicate, false⟩).bind (fun f =>
        evaluate f (fun frame key x y => some (test frame key x y))) = some true ↔
    (Quantifiers.Clause.mk passive (.quantified a actor false)
      (.quantified p patient false) predicate false).holds world := by
  rw [source_shape world actor patient a p predicate passive aAllowed pAllowed positive]
  simp [lower?, aAllowed, pAllowed, positive, haveActors, havePatients]
  rw [total_build]
  cases passive
  · simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
    exact quantBool_true a actors _ _ _ completeActors (fun x =>
      quantBool_true p patients _ _ _ completePatients (agrees x))
  · simp only [ite_true, Option.some.injEq]
    exact quantBool_true p patients _ _ _ completePatients (fun y =>
      quantBool_true a actors _ _ _ completeActors (fun x => agrees x y))

private def predicate : Voice.Predicate := ⟨.see, false, .neutral, .implicit, false, none⟩
private def clause (a p : Quantifiers.Quantity) (passive : Bool) : Quantifiers.Clause :=
  ⟨passive, .quantified a "ир" false, .quantified p "со" false, predicate, false⟩
private def agentQuantities : List Quantifiers.Quantity := [.some, .participation .all, .participation .each]
private def patientQuantities : List Quantifiers.Quantity := [.some, .participation .all]
private def domains : List (List Bool) :=
  [[], [false], [true], [false, true], [true, false], [true, true]]
private def supplied (actors patients : List Bool) (noun : String) : Option (List Bool) :=
  if noun == "ир" then some actors else if noun == "со" then some patients else none
private def options : List (Option Bool) := [none, some false, some true]
private def tables : List (Bool → Bool → Option Bool) :=
  options.flatMap (fun x => options.flatMap (fun y =>
    options.flatMap (fun z => options.map (fun w => fun a p => match a, p with
      | false, false => x | false, true => y | true, false => z | true, true => w))))

private def refSome (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some true) then some true
  else if values.all (· == some false) then some false else none
private def refEvery (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some false) then some false
  else if values.all (· == some true) then some true else none
private def refBind (q : Quantifiers.Quantity) :=
  match q with
  | .some => refSome
  | _ => refEvery

private def test (mode : AgentMode) (table : Bool → Bool → Option Bool)
    (scope : Nat) (key : Key) (x y : Bool) : Option Bool :=
  if scope == 7 && key.agentNoun == "ир" && key.predicate == predicate &&
    key.mode == mode then table x y else none

private def casePasses (read : Quantifiers.Clause) (a p : Quantifiers.Quantity)
    (passive : Bool) (actors patients : List Bool) (table : Bool → Bool → Option Bool) : Bool :=
  match lower? 7 (supplied actors patients) read with
  | none => false
  | some formula =>
    evaluate formula (test (agentMode a) table) ==
      (if passive then refBind p (patients.map fun patient =>
        refBind a (actors.map fun actor => table actor patient))
      else refBind a (actors.map fun actor => refBind p (patients.map (table actor))))

private def parserCases (a p : Quantifiers.Quantity) (passive : Bool) : List Bool :=
  let sentence := clause a p passive
  match Quantifiers.parse (sentence.render true) with
  | none => [false]
  | some read =>
    if read != sentence then [false] else
      domains.flatMap (fun actors => domains.flatMap (fun patients =>
        tables.map (fun table => casePasses read a p passive actors patients table)))

private def matrix : List Bool :=
  agentQuantities.flatMap (fun a => patientQuantities.flatMap (fun p =>
    [false, true].flatMap (parserCases a p)))

example : matrix.length = 34992 ∧ matrix.all id = true := by native_decide

private def run (source : Quantifiers.Clause) (actors patients : List Bool)
    (model : Nat → Key → Bool → Bool → Option Bool) :=
  (lower? 7 (supplied actors patients) source).bind (fun f => evaluate f model)

private def groupOnly : Quantifiers.Situation Bool :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ => false,
   fun _ group _ => group true ∧ group false⟩

/-- An eligible subgroup can act when neither individual can act alone.
    The two participation modes must therefore not be identified. -/
theorem group_participation_countermodel :
    (clause (.participation .all) .some false).holds groupOnly ∧
    ¬ (clause (.participation .each) .some false).holds groupOnly := by
  constructor
  · intro person _
    exact ⟨false, trivial, fun _ => True, fun _ _ => trivial, trivial, trivial, trivial⟩
  · intro all
    obtain ⟨_, _, hasTrue, _⟩ := all false trivial
    cases hasTrue

private def groupTest (_ : Nat) (key : Key) (_ _ : Bool) : Option Bool :=
  some (key.mode == .eligibleGroup)

example : run (clause (.participation .all) .some false)
      [false,true] [false,true] groupTest = some true ∧
    run (clause (.participation .each) .some false)
      [false,true] [false,true] groupTest = some false := by decide
example : (lower? 7 (fun _ => (none : Option (List Bool)))
    (clause .some .some false)).isNone := by decide
example : (lower? 7 (fun x => if x == "ир" then some [true] else none)
    (clause .some .some false)).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    (clause .none .some false)).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    (clause .some (.participation .each) false)).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    {clause .some .some false with predicate.negative := true}).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    {clause (.participation .all) .some false with jointly := true}).isNone := by decide
example : run (clause (.participation .all) .some false)
    [] [] groupTest = some true ∧
    run (clause (.participation .all) .some true)
    [] [] groupTest = some false := by decide


/-! ORIGIN-08: explicit polarity for two quantified participants.
This extends the experimental fragment without changing the positive bridge.
The two quantifiers are normalized in written order; negation is pushed
through each binder before reaching the positive participation relation. -/
private def deny (negative : Bool) (statement : Prop) : Prop :=
  if negative then ¬ statement else statement

private def sourceBind {E : Type u} (q : Quantifiers.Quantity) (dom : E → Prop)
    (test : E → Prop) : Prop :=
  match q with
  | .some => ∃ x, dom x ∧ test x
  | .none => ¬ ∃ x, dom x ∧ test x
  | .participation _ => ∀ x, dom x → test x

private def plan (q : Quantifiers.Quantity) (negative : Bool) : Quantifiers.Quantity × Bool :=
  if (q == .some || q == .none) != (negative != (q == .none)) then
    (.some, negative != (q == .none))
  else (.participation .all, negative != (q == .none))

private theorem plan_shape {E : Type u} (q : Quantifiers.Quantity) (negative : Bool)
    (dom : E → Prop) (statement : E → Prop) :
    bind (plan q negative).1 dom (fun x => deny (plan q negative).2 (statement x)) ↔
      deny negative (sourceBind q dom statement) := by
  classical
  cases q <;> cases negative <;>
    simp [plan, bind, sourceBind, deny, existential]

private theorem deny_xor (a b : Bool) (p : Prop) :
    deny (a != b) p ↔ deny a (deny b p) := by
  classical
  cases a <;> cases b <;> simp [deny]

private theorem planned_true {E : Type u} (q : Quantifiers.Quantity) (negative : Bool)
    (domain : List E) (dom : E → Prop) (test : E → Bool) (statement : E → Prop)
    (complete : ∀ x, x ∈ domain ↔ dom x)
    (agrees : ∀ x, test x = true ↔ deny (plan q negative).2 (statement x)) :
    quantBool (plan q negative).1 domain test = true ↔
      deny negative (sourceBind q dom statement) :=
  (quantBool_true _ _ _ _ _ complete agrees).trans (plan_shape _ _ _ _)

private def polarizedBody {E : Type u} {F : Type v} (scope : F) (key : Key)
    (passive negative : Bool) : Formula E Empty Key F 2 :=
  .claim ⟨⟨⟨key, 2⟩,
    [.variable (.inl (if passive then 0 else 1)),
     .variable (.inl (if passive then 1 else 0))], scope, rfl⟩, negative⟩

private def rawPolarized {E : Type u} {F : Type v} (scope : F) (key : Key)
    (outer inner : Quantifiers.Quantity) (actors patients : List E)
    (passive negative : Bool) : Closed E F :=
  let atom := polarizedBody scope key passive negative
  if passive then wrap outer patients (wrap inner actors atom)
  else wrap outer actors (wrap inner patients atom)

private def polarized {E : Type u} {F : Type v} (scope : F) (actor : String)
    (predicate : Voice.Predicate) (a p : Quantifiers.Quantity) (actors patients : List E)
    (passive aNegative pNegative : Bool) : Closed E F :=
  let key : Key := ⟨actor, agentMode a, {predicate with negative := false}⟩
  let outer := plan (if passive then p else a) (if passive then pNegative else aNegative)
  let inner := plan (if passive then a else p)
    ((outer.2 != predicate.negative) != (if passive then aNegative else pNegative))
  rawPolarized scope key outer.1 inner.1 actors patients passive inner.2

private def allowedPatient (q : Quantifiers.Quantity) : Bool :=
  q != .participation .each

/-- Two explicitly complete domains; argument and predicate polarity stay
    in written scope. Unsupported/missing input still returns none. -/
def lowerPolarity? {E : Type u} {F : Type v} (scope : F)
    (domains : String → Option (List E)) (clause : Quantifiers.Clause) :
    Option (Closed E F) :=
  match clause.agent, clause.patient with
  | .quantified a actor an, .quantified p patient pn =>
    if clause.jointly || !(allowedPatient p) then none else
      match domains actor, domains patient with
      | some actors, some patients =>
        some (polarized scope actor clause.predicate a p actors patients clause.passive an pn)
      | _, _ => none
  | _, _ => none

private theorem raw_eval {E : Type u} {F : Type v} (scope : F) (key : Key)
    (outer inner : Quantifiers.Quantity) (actors patients : List E)
    (passive negative : Bool) (test : F → Key → E → E → Option Bool) :
    evaluate (rawPolarized scope key outer inner actors patients passive negative) test =
      let relation := fun a p => (test scope key a p).map (fun known => if negative then !known else known)
      if passive then fold outer (patients.map (fun p =>
        fold inner (actors.map (fun a => relation a p))))
      else fold outer (actors.map (fun a => fold inner (patients.map (relation a)))) := by
  cases passive <;> cases outer <;> cases inner <;>
    simp [evaluate, rawPolarized, wrap, fold, polarizedBody, Formula.eval, environment,
      OpenClaim.ground, resolveArgs, Argument.resolve, Claim.truth, atomModel, existential, cases_one]

private theorem raw_total {E : Type u} {F : Type v} (scope : F) (key : Key)
    (outer inner : Quantifiers.Quantity) (actors patients : List E)
    (passive negative : Bool) (test : F → Key → E → E → Bool) :
    evaluate (rawPolarized scope key outer inner actors patients passive negative)
      (fun frame key x y => some (test frame key x y)) =
      some (let relation := fun a p => if negative then !(test scope key a p) else test scope key a p
      if passive then quantBool outer patients (fun p =>
        quantBool inner actors (fun a => relation a p))
      else quantBool outer actors (fun a => quantBool inner patients (relation a))) := by
  rw [raw_eval]
  cases passive
  · simp only [Bool.false_eq_true, ite_false, Option.map_some]
    rw [show (actors.map (fun a => fold inner (patients.map fun p =>
        some (if negative then !(test scope key a p) else test scope key a p)))) =
      actors.map (fun a => some (quantBool inner patients
        (fun p => if negative then !(test scope key a p) else test scope key a p))) from
      List.map_congr_left (fun a _ => fold_total inner patients _)]
    exact fold_total outer actors _
  · simp only [ite_true, Option.map_some]
    rw [show (patients.map (fun p => fold inner (actors.map fun a =>
        some (if negative then !(test scope key a p) else test scope key a p)))) =
      patients.map (fun p => some (quantBool inner actors
        (fun a => if negative then !(test scope key a p) else test scope key a p))) from
      List.map_congr_left (fun p _ => fold_total inner actors _)]
    exact fold_total outer patients _

private theorem source_shape_polarity {E : Type u}
    (world : Quantifiers.Situation E) (actor patient : String)
    (a p : Quantifiers.Quantity) (predicate : Voice.Predicate) (passive an pn : Bool) :
    (Quantifiers.Clause.mk passive (.quantified a actor an)
      (.quantified p patient pn) predicate false).holds world ↔
    let relation := participates world ⟨actor, agentMode a, {predicate with negative := false}⟩
    if passive then deny pn (sourceBind p (world.domain patient) (fun item =>
      deny predicate.negative (deny an
        (sourceBind a (world.domain actor) (fun person => relation person item)))))
    else deny an (sourceBind a (world.domain actor) (fun person =>
      deny predicate.negative (deny pn
        (sourceBind p (world.domain patient) (relation person))))) := by
  cases passive <;> cases a with
  | some => cases p <;> rfl
  | none => cases p <;> rfl
  | participation mode => cases mode <;> cases p <;> rfl

private theorem toggled_true (negative value : Bool) (statement : Prop)
    (agrees : value = true ↔ statement) :
    (if negative then !value else value) = true ↔ deny negative statement := by
  cases negative <;> cases value <;> simp_all [deny]

private theorem scope_preserves {X : Type u} {Y : Type v}
    (outer inner : Quantifiers.Quantity) (outerNegative predicateNegative innerNegative : Bool)
    (outerDomain : List X) (innerDomain : List Y) (outerMembers : X → Prop)
    (innerMembers : Y → Prop) (test : X → Y → Bool) (statement : X → Y → Prop)
    (outerComplete : ∀ x, x ∈ outerDomain ↔ outerMembers x)
    (innerComplete : ∀ y, y ∈ innerDomain ↔ innerMembers y)
    (agrees : ∀ x y, test x y = true ↔ statement x y) :
    let op := plan outer outerNegative
    let ip := plan inner ((op.2 != predicateNegative) != innerNegative)
    quantBool op.1 outerDomain (fun x => quantBool ip.1 innerDomain
      (fun y => if ip.2 then !(test x y) else test x y)) = true ↔
      deny outerNegative (sourceBind outer outerMembers (fun x =>
        deny predicateNegative (deny innerNegative (sourceBind inner innerMembers (statement x))))) := by
  dsimp
  apply planned_true _ _ _ _ _ _ outerComplete
  intro x
  apply Iff.trans (planned_true inner _ _ _ _ _ innerComplete
    (fun y => toggled_true _ _ _ (agrees x y)))
  exact (deny_xor _ _ _).trans (deny_xor _ _ _)

/-- Under both explicit domain-completeness assumptions and a total decision of
    the exact positive source participation predicate, scope and negation are preserved.
    Argument order, group witness semantics, and context remain independent. -/
theorem lowering_polarity_preserves {E : Type u} {F : Type v}
    (world : Quantifiers.Situation E) (scope : F) (domains : String → Option (List E))
    (actor patient : String) (a p : Quantifiers.Quantity) (predicate : Voice.Predicate)
    (passive an pn : Bool) (actors patients : List E) (test : F → Key → E → E → Bool)
    (pAllowed : allowedPatient p = true)
    (haveActors : domains actor = some actors) (havePatients : domains patient = some patients)
    (completeActors : ∀ x, x ∈ actors ↔ world.domain actor x)
    (completePatients : ∀ y, y ∈ patients ↔ world.domain patient y)
    (agrees : ∀ x y, test scope ⟨actor, agentMode a, {predicate with negative := false}⟩ x y = true ↔
      participates world ⟨actor, agentMode a, {predicate with negative := false}⟩ x y) :
    (lowerPolarity? scope domains ⟨passive, .quantified a actor an,
      .quantified p patient pn, predicate, false⟩).bind (fun f =>
        evaluate f (fun frame key x y => some (test frame key x y))) = some true ↔
    (Quantifiers.Clause.mk passive (.quantified a actor an)
      (.quantified p patient pn) predicate false).holds world := by
  rw [source_shape_polarity]
  simp [lowerPolarity?, pAllowed, haveActors, havePatients, polarized]
  rw [raw_total]
  cases passive
  · simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
    simpa only [Bool.bne_assoc] using scope_preserves a p an predicate.negative pn actors patients _ _ _ _
      completeActors completePatients agrees
  · simp only [ite_true, Option.some.injEq]
    simpa only [Bool.bne_assoc] using scope_preserves p a pn predicate.negative an patients actors _ _ _ _
      completePatients completeActors (fun y x => agrees x y)


/-- The compact none form is the denial of some, not an empty or
    missing domain. Equality here is structural, before interpretation. -/
theorem none_agent_duality {E : Type u} {F : Type v} (scope : F)
    (domains : String → Option (List E)) (actor patient : String)
    (p : Quantifiers.Quantity) (predicate : Voice.Predicate) (passive an pn : Bool) :
    lowerPolarity? scope domains ⟨passive, .quantified .none actor an,
      .quantified p patient pn, predicate, false⟩ =
    lowerPolarity? scope domains ⟨passive, .quantified .some actor (!an),
      .quantified p patient pn, predicate, false⟩ := by
  rcases predicate with ⟨verb, negative, phase, time, result, spatial⟩
  cases passive <;> cases an <;> cases pn <;> cases negative <;> cases p <;>
    first | rfl | rename_i mode; cases mode <;> rfl

theorem none_patient_duality {E : Type u} {F : Type v} (scope : F)
    (domains : String → Option (List E)) (actor patient : String)
    (a : Quantifiers.Quantity) (predicate : Voice.Predicate) (passive an pn : Bool) :
    lowerPolarity? scope domains ⟨passive, .quantified a actor an,
      .quantified .none patient pn, predicate, false⟩ =
    lowerPolarity? scope domains ⟨passive, .quantified a actor an,
      .quantified .some patient (!pn), predicate, false⟩ := by
  rcases predicate with ⟨verb, negative, phase, time, result, spatial⟩
  cases passive <;> cases an <;> cases pn <;> cases negative <;> cases a <;>
    first | rfl | rename_i mode; cases mode <;> rfl

private def polarClause (a p : Quantifiers.Quantity) (passive an pn neg : Bool) : Quantifiers.Clause :=
  ⟨passive, .quantified a "ир" an, .quantified p "со" pn, {predicate with negative := neg}, false⟩

private def refNeg (negative : Bool) (value : Option Bool) : Option Bool :=
  if negative then value.map (fun known => !known) else value

private def refPolarBind (q : Quantifiers.Quantity) (negative : Bool)
    (values : List (Option Bool)) : Option Bool :=
  refNeg negative (match q with
    | .some => refSome values
    | .none => refNeg true (refSome values)
    | .participation _ => refEvery values)

private def referencePolarity (a p : Quantifiers.Quantity) (passive an pn neg : Bool)
    (actors patients : List Bool) (table : Bool → Bool → Option Bool) : Option Bool :=
  if passive then refPolarBind p pn (patients.map (fun patient =>
    refNeg neg (refPolarBind a an (actors.map fun actor => table actor patient))))
  else refPolarBind a an (actors.map (fun actor =>
    refNeg neg (refPolarBind p pn (patients.map (table actor)))))

private def polarityCase (read : Quantifiers.Clause) (a p : Quantifiers.Quantity)
    (passive an pn neg : Bool) (actors patients : List Bool)
    (table : Bool → Bool → Option Bool) : Bool :=
  match lowerPolarity? 7 (supplied actors patients) read with
  | none => false
  | some formula => evaluate formula (test (agentMode a) table) ==
      referencePolarity a p passive an pn neg actors patients table

private def polarityDomains : List (List Bool) := [[], [false], [true], [false, true]]
private def allAgentQuantities : List Quantifiers.Quantity := .none :: agentQuantities
private def allPatientQuantities : List Quantifiers.Quantity := .none :: patientQuantities

private def polarityParserCases (a p : Quantifiers.Quantity) (passive an pn neg : Bool) : List Bool :=
  let sentence := polarClause a p passive an pn neg
  match Quantifiers.parse (sentence.render true) with
  | none => [false]
  | some read =>
    if read != sentence then [false] else
      polarityDomains.flatMap (fun actors => polarityDomains.flatMap (fun patients =>
        tables.map (fun table => polarityCase read a p passive an pn neg actors patients table)))

private def polarityMatrix : List Bool :=
  allAgentQuantities.flatMap (fun a => allPatientQuantities.flatMap (fun p =>
    [false, true].flatMap (fun passive => [false, true].flatMap (fun an =>
    [false, true].flatMap (fun pn => [false, true].flatMap (polarityParserCases a p passive an pn))))))

example : polarityMatrix.length = 248832 ∧ polarityMatrix.all id = true := by native_decide

private def runPolarity (source : Quantifiers.Clause) (actors patients : List Bool)
    (model : Nat → Key → Bool → Bool → Option Bool) : Option Bool :=
  (lowerPolarity? 7 (supplied actors patients) source).bind (fun f => evaluate f model)

-- Outer and internal denial differ on the same explicit empty enumeration.
example : runPolarity (polarClause .some .some false true false false) [] [true] groupTest = some true ∧
    runPolarity (polarClause .some .some false false false true) [] [true] groupTest = some false := by decide
example : runPolarity (polarClause .none .some false false false false) [] [true] groupTest = some true := by decide
example : runPolarity (polarClause .none .some false false false false) [false] [true]
    (fun _ _ _ _ => none) = none := by decide
example : runPolarity (polarClause .some .none false false false false) [false] [] groupTest = some true ∧
    runPolarity (polarClause .some .none true false false false) [false] [] groupTest = some true := by decide
example : runPolarity (polarClause (.participation .all) .some false true false false)
    [false,true] [false,true] groupTest = some false ∧
    runPolarity (polarClause (.participation .each) .some false true false false)
    [false,true] [false,true] groupTest = some true := by decide
example : (lowerPolarity? 7 (fun _ => (none : Option (List Bool)))
    (polarClause .none .none false true false true)).isNone := by decide
example : (lowerPolarity? 7 (supplied [false] [true])
    (polarClause .none (.participation .each) false true false true)).isNone := by decide
example : (lowerPolarity? 7 (supplied [false] [true])
    {polarClause (.participation .all) .none false true false true with jointly := true}).isNone := by decide


/-! ORIGIN-09: the complete agent group is not an eligible subgroup.
The collective relation carries the whole explicitly supplied group as a
single semantic argument. No group identity or domain is inferred. -/
namespace Joint

structure GroupKey (E : Type u) where
  agentNoun : String
  members : List E
  predicate : Voice.Predicate
  deriving DecidableEq

abbrev ClosedGroup (E : Type u) (F : Type v) := Formula E Empty (GroupKey E) F 0

def atomModel {E : Type u} {F : Type v}
    (test : F → GroupKey E → E → Option Bool) (atom : Atom E (GroupKey E) F) : Option Bool :=
  match atom.arguments with
  | [patient] => test atom.scope atom.relation.key patient
  | _ => none

def evaluate {E : Type u} {F : Type v} (formula : ClosedGroup E F)
    (test : F → GroupKey E → E → Option Bool) : Option Bool :=
  formula.eval Fin.elim0 Empty.elim (atomModel test)

private def outerPolarity (passive an pn neg : Bool) : Bool :=
  if passive then pn else (an != neg) != pn

private def atomPolarity (passive an neg inverted : Bool) : Bool :=
  if passive then (inverted != neg) != an else inverted

private def raw {E : Type u} {F : Type v} (scope : F) (key : GroupKey E)
    (q : Quantifiers.Quantity) (patients : List E) (negative : Bool) : ClosedGroup E F :=
  let atom : Formula E Empty (GroupKey E) F 1 :=
    .claim ⟨⟨⟨key, 1⟩, [.variable (.inl 0)], scope, rfl⟩, negative⟩
  if existential q then .any patients atom else .every patients atom

private def build {E : Type u} {F : Type v} (scope : F) (actor : String)
    (predicate : Voice.Predicate) (q : Quantifiers.Quantity) (actors patients : List E)
    (passive an pn : Bool) : ClosedGroup E F :=
  let key : GroupKey E := ⟨actor, actors, {predicate with negative := false}⟩
  let chosen := plan q (outerPolarity passive an pn predicate.negative)
  raw scope key chosen.1 patients (atomPolarity passive an predicate.negative chosen.2)

/-- The existing parser admits jointly only with an all-participation
    agent. This fragment requires both complete finite domain enumerations;
    missing is different from empty. Named arguments remain outside it. -/
def lower? {E : Type u} {F : Type v} (scope : F)
    (domains : String → Option (List E)) (clause : Quantifiers.Clause) :
    Option (ClosedGroup E F) :=
  match clause.agent, clause.patient with
  | .quantified (.participation .all) actor an, .quantified q patient pn =>
    if !clause.jointly || !(allowedPatient q) then none else
      match domains actor, domains patient with
      | some actors, some patients =>
        some (build scope actor clause.predicate q actors patients clause.passive an pn)
      | _, _ => none
  | _, _ => none

private theorem raw_eval {E : Type u} {F : Type v} (scope : F) (key : GroupKey E)
    (q : Quantifiers.Quantity) (patients : List E) (negative : Bool)
    (test : F → GroupKey E → E → Option Bool) :
    evaluate (raw scope key q patients negative) test =
      fold q (patients.map (fun x =>
        (test scope key x).map (fun known => if negative then !known else known))) := by
  cases q <;> simp [evaluate, raw, existential, fold, Formula.eval, environment,
    OpenClaim.ground, resolveArgs, Argument.resolve, Claim.truth, atomModel]

private theorem raw_total {E : Type u} {F : Type v} (scope : F) (key : GroupKey E)
    (q : Quantifiers.Quantity) (patients : List E) (negative : Bool)
    (test : F → GroupKey E → E → Bool) :
    evaluate (raw scope key q patients negative)
      (fun frame key x => some (test frame key x)) =
      some (quantBool q patients (fun x => if negative then !(test scope key x) else test scope key x)) := by
  rw [raw_eval]
  exact fold_total q patients _

private theorem source_shape {E : Type u} (world : Quantifiers.Situation E)
    (actor patient : String) (predicate : Voice.Predicate) (q : Quantifiers.Quantity)
    (passive an pn : Bool) :
    (Quantifiers.Clause.mk passive (.quantified (.participation .all) actor an)
      (.quantified q patient pn) predicate true).holds world ↔
    let event := world.action {predicate with negative := false} (world.domain actor)
    if passive then deny pn (sourceBind q (world.domain patient) (fun x =>
      deny predicate.negative (deny an (event x))))
    else deny an (deny predicate.negative (deny pn
      (sourceBind q (world.domain patient) event))) := by
  cases passive <;> cases q <;> rfl

private theorem scoped_truth {E : Type u} (q : Quantifiers.Quantity)
    (passive an pn neg : Bool) (domain : List E) (members : E → Prop)
    (test : E → Bool) (statement : E → Prop)
    (complete : ∀ x, x ∈ domain ↔ members x)
    (agrees : ∀ x, test x = true ↔ statement x) :
    let chosen := plan q (outerPolarity passive an pn neg)
    quantBool chosen.1 domain (fun x =>
      if atomPolarity passive an neg chosen.2 then !(test x) else test x) = true ↔
    if passive then deny pn (sourceBind q members (fun x => deny neg (deny an (statement x))))
    else deny an (deny neg (deny pn (sourceBind q members statement))) := by
  cases passive
  · simp only [outerPolarity, atomPolarity, Bool.false_eq_true, ite_false]
    exact (planned_true _ _ _ _ _ _ complete
      (fun x => toggled_true _ _ _ (agrees x))).trans
      ((deny_xor _ _ _).trans (deny_xor _ _ _))
  · simp only [outerPolarity, atomPolarity, ite_true]
    apply planned_true _ _ _ _ _ _ complete
    intro x
    exact (toggled_true _ _ _ (agrees x)).trans
      ((deny_xor _ _ _).trans (deny_xor _ _ _))

/-- The two complete enumeration assumptions are explicit. The model
    decides action on the full group represented by its members, not an
    action by a singleton or an existentially chosen subgroup. -/
theorem lowering_preserves {E : Type u} {F : Type v}
    (world : Quantifiers.Situation E) (scope : F) (domains : String → Option (List E))
    (actor patient : String) (predicate : Voice.Predicate) (q : Quantifiers.Quantity)
    (passive an pn : Bool) (actors patients : List E) (test : F → GroupKey E → E → Bool)
    (pAllowed : allowedPatient q = true)
    (haveActors : domains actor = some actors) (havePatients : domains patient = some patients)
    (completeActors : ∀ x, x ∈ actors ↔ world.domain actor x)
    (completePatients : ∀ x, x ∈ patients ↔ world.domain patient x)
    (agrees : ∀ x, test scope ⟨actor, actors, {predicate with negative := false}⟩ x = true ↔
      world.action {predicate with negative := false} (fun member => member ∈ actors) x) :
    (lower? scope domains ⟨passive, .quantified (.participation .all) actor an,
      .quantified q patient pn, predicate, true⟩).bind (fun f =>
        evaluate f (fun frame key x => some (test frame key x))) = some true ↔
    (Quantifiers.Clause.mk passive (.quantified (.participation .all) actor an)
      (.quantified q patient pn) predicate true).holds world := by
  have groupEq : (fun x => x ∈ actors) = world.domain actor :=
    funext (fun x => propext (completeActors x))
  rw [source_shape]
  simp [lower?, pAllowed, haveActors, havePatients, build]
  rw [raw_total]
  simp only [Option.some.injEq]
  exact scoped_truth _ _ _ _ _ _ _ _ _ completePatients
    (fun x => by rw [← groupEq]; exact agrees x)

-- Full-group action can witness each eligible membership, but not vice versa.
/-- The full source domain is itself eligible as a witness for any of its
    members. This implication does not identify the two relations. -/
theorem full_group_yields_eligible {E : Type u} (world : Quantifiers.Situation E)
    (actor : String) (predicate : Voice.Predicate) (person item : E)
    (member : world.domain actor person)
    (whole : world.action predicate (world.domain actor) item) :
    participates world ⟨actor, .eligibleGroup, predicate⟩ person item :=
  ⟨world.domain actor, fun _ h => h, member, whole⟩

private def singletonOnly : Quantifiers.Situation Bool :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ => false,
   fun _ group _ => ¬ (group true ∧ group false)⟩

/-- Each member can participate via a singleton witness, even though
    the full group cannot perform the same action. Actual source clauses
    distinguish the distributed and jointly marked forms. -/
theorem full_group_countermodel :
    (clause (.participation .all) .some false).holds singletonOnly ∧
      ¬ ({clause (.participation .all) .some false with jointly := true}).holds singletonOnly := by
  change (∀ person : Bool, True → ∃ item : Bool, True ∧
    ∃ group : Bool → Prop, (∀ member, group member → True) ∧ group person ∧
      ¬ (group true ∧ group false)) ∧ ¬ (∃ item : Bool, True ∧ ¬ (True ∧ True))
  constructor
  · intro person _
    refine ⟨false, trivial, (· = person), fun _ _ => trivial, rfl, ?_⟩
    rintro ⟨one, zero⟩
    cases person <;> contradiction
  · rintro ⟨_, _, h⟩
    exact h ⟨trivial, trivial⟩

private def jointClause (q : Quantifiers.Quantity) (passive an pn neg : Bool) : Quantifiers.Clause :=
  {polarClause (.participation .all) q passive an pn neg with jointly := true}

private def jointTables : List (Bool → Option Bool) :=
  options.flatMap (fun x => options.map (fun y => fun item => if item then y else x))

private def jointTest (actors : List Bool) (table : Bool → Option Bool)
    (scope : Nat) (key : GroupKey Bool) (patient : Bool) : Option Bool :=
  if scope == 7 && key.agentNoun == "ир" && key.predicate == predicate &&
    key.members == actors then table patient else none

private def jointReference (q : Quantifiers.Quantity) (passive an pn neg : Bool)
    (patients : List Bool) (table : Bool → Option Bool) : Option Bool :=
  if passive then refPolarBind q pn (patients.map (fun x => refNeg neg (refNeg an (table x))))
  else refNeg an (refNeg neg (refPolarBind q pn (patients.map table)))

private def jointCase (read : Quantifiers.Clause) (q : Quantifiers.Quantity)
    (passive an pn neg : Bool) (actors patients : List Bool) (table : Bool → Option Bool) : Bool :=
  match lower? 7 (supplied actors patients) read with
  | none => false
  | some formula => evaluate formula (jointTest actors table) ==
      jointReference q passive an pn neg patients table

private def jointParserCases (q : Quantifiers.Quantity) (passive an pn neg : Bool) : List Bool :=
  let sentence := jointClause q passive an pn neg
  match Quantifiers.parse (sentence.render true) with
  | none => [false]
  | some read =>
    if read != sentence then [false] else
      domains.flatMap (fun actors => domains.flatMap (fun patients =>
        jointTables.map (fun table => jointCase read q passive an pn neg actors patients table)))

private def jointMatrix : List Bool :=
  allPatientQuantities.flatMap (fun q =>
    [false, true].flatMap (fun passive => [false, true].flatMap (fun an =>
    [false, true].flatMap (fun pn => [false, true].flatMap (jointParserCases q passive an pn)))))

example : jointMatrix.length = 15552 ∧ jointMatrix.all id = true := by native_decide

private def runJoint (source : Quantifiers.Clause) (actors patients : List Bool)
    (test : Nat → GroupKey Bool → Bool → Option Bool) : Option Bool :=
  (lower? 7 (supplied actors patients) source).bind (fun f => evaluate f test)

-- Empty agent group is a real group argument, not a vacuous universal.
example : runJoint (jointClause .some false false false false) [] [true]
    (fun _ _ _ => some false) = some false := by decide
example : runJoint (jointClause .some false false false false) [] [true]
    (fun _ _ _ => some true) = some true := by decide
-- Explicit members remain in the key: the model can distinguish group from singleton.
example : runJoint (jointClause .some false false false false) [false,true] [true]
    (fun _ key _ => some (key.members.length == 2)) = some true ∧
    runJoint (jointClause .some false false false false) [false] [true]
    (fun _ key _ => some (key.members.length == 2)) = some false := by decide
example : runJoint (jointClause .some false true false false) [false] []
    (fun _ _ _ => none) = some true ∧
    runJoint (jointClause .some true true false false) [false] []
    (fun _ _ _ => none) = some false := by decide
example : runJoint (jointClause .none false true false false) [false] [true]
    (fun _ _ _ => none) = none := by decide
example : (lower? 7 (fun x => if x == "со" then some [true] else none)
    (jointClause .some false false false false)).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    {jointClause .some false false false false with jointly := false}).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    {jointClause .some false false false false with agent := .quantified .some "ир" false}).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    (jointClause (.participation .each) false false false false)).isNone := by decide
example : (lower? 7 (supplied [false] [true])
    {jointClause .some false false false false with patient := .named "со"}).isNone := by decide

end Joint

end Laiu.OriginParticipantBridge
