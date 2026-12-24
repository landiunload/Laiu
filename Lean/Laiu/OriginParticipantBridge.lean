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

end Laiu.OriginParticipantBridge
