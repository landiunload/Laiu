import Laiu.OriginQuantification
import Laiu.Quantifiers

/-! ORIGIN-06: conditional lowering of a named agent and a quantified
    patient. An explicit domain is required; no group is flattened into
    a single member, and no new human expression is admitted. -/
namespace Laiu.OriginQuantifierBridge

open OriginSemantics OriginBinding OriginQuantification
universe u v

abbrev Key := String × Voice.Predicate
abbrev Closed (E : Type u) (F : Type v) := Formula E Empty Key F 0

/-- The named agent denotes exactly the group supplied by the source
    situation. Its identity and all non-polarity predicate fields stay
    in the relation key, and the evaluation context remains explicit. -/
def atomModel {E : Type u} {F : Type v}
    (test : F → String → Voice.Predicate → E → Option Bool)
    (atom : Atom E Key F) : Option Bool :=
  match atom.arguments with
  | [item] => test atom.scope atom.relation.key.1 atom.relation.key.2 item
  | _ => none

private def plan (q : Quantifiers.Quantity) (outerNegative : Bool) : Bool × Bool :=
  match q with
  | .some => (!outerNegative, outerNegative)
  | .none => (outerNegative, !outerNegative)
  | .participation _ => (outerNegative, outerNegative)

private def build {E : Type u} {F : Type v}
    (scope : F) (agent : String) (predicate : Voice.Predicate) (q : Quantifiers.Quantity)
    (domain : List E) (patientNegative passive : Bool) : Closed E F :=
  let outerNegative := patientNegative != (!passive && predicate.negative)
  let (existential, inverted) := plan q outerNegative
  let negative := inverted != (passive && predicate.negative)
  let body : Formula E Empty Key F 1 := .claim
    ⟨⟨⟨(agent, {predicate with negative := false}), 1⟩,
      [.variable (.inl 0)], scope, rfl⟩, negative⟩
  if existential then .any domain body else .every domain body

/-- Missing, unsupported or collective source input is not a false claim.
    A present enumeration is an assertion of completeness by the caller,
    not a domain inferred by the bridge. -/
def lower? {E : Type u} {F : Type v}
    (scope : F) (domains : String → Option (List E))
    (clause : Quantifiers.Clause) : Option (Closed E F) :=
  match clause.agent, clause.patient with
  | .named agent, .quantified q noun negative =>
    if clause.jointly || q == .participation .each then none else
      (domains noun).map (fun domain =>
        build scope agent clause.predicate q domain negative clause.passive)
  | _, _ => none

def evaluate {E : Type u} {F : Type v}
    (formula : Closed E F) (test : F → String → Voice.Predicate → E → Option Bool) : Option Bool :=
  formula.eval Fin.elim0 Empty.elim (atomModel test)

private theorem some_total {E : Type u} (domain : List E) (test : E → Bool) :
    someTruth (domain.map (fun x => some (test x))) = some true ↔
      ∃ x ∈ domain, test x = true := by
  rw [some_true_iff]
  simp

private theorem all_total {E : Type u} (domain : List E) (test : E → Bool) :
    allTruth (domain.map (fun x => some (test x))) = some true ↔
      ∀ x ∈ domain, test x = true := by
  classical
  have known : none ∉ domain.map (fun x => some (test x)) := by simp
  by_cases counter : some false ∈ domain.map (fun x => some (test x))
  · simp [allTruth, counter]
    obtain ⟨x, hx, value⟩ := List.mem_map.mp counter
    exact ⟨x, hx, Option.some.inj value⟩
  · simp [allTruth, known, counter]
    intro x hx
    cases value : test x with
    | true => rfl
    | false =>
      exact False.elim (counter (List.mem_map.mpr ⟨x, hx, by simp [value]⟩))

private theorem evaluate_build {E : Type u} {F : Type v}
    (scope : F) (agent : String) (predicate : Voice.Predicate) (q : Quantifiers.Quantity)
    (domain : List E) (patientNegative passive : Bool)
    (test : F → String → Voice.Predicate → E → Option Bool) :
    evaluate (build scope agent predicate q domain patientNegative passive) test =
      let (existential, inverted) := plan q (patientNegative != (!passive && predicate.negative))
      let values := domain.map (fun item =>
        (test scope agent {predicate with negative := false} item).map
          (fun value => if inverted != (passive && predicate.negative) then !value else value))
      if existential then someTruth values else allTruth values := by
  rcases predicate with ⟨verb, negative, phase, time, result, spatial⟩
  cases q <;> cases patientNegative <;> cases passive <;> cases negative <;> rfl

private def deny (negative : Bool) (p : Prop) : Prop := if negative then ¬p else p

private def bind {E : Type u} (q : Quantifiers.Quantity) (domain : E → Prop)
    (p : E → Prop) : Prop :=
  match q with
  | .some => ∃ item, domain item ∧ p item
  | .none => ¬ ∃ item, domain item ∧ p item
  | .participation _ => ∀ item, domain item → p item

private theorem source_shape {E : Type u} (world : Quantifiers.Situation E)
    (agent noun : String) (q : Quantifiers.Quantity) (predicate : Voice.Predicate)
    (patientNegative passive : Bool) :
    (Quantifiers.Clause.mk passive (.named agent) (.quantified q noun patientNegative)
      predicate false).holds world ↔
    if passive then deny patientNegative (bind q (world.domain noun)
      (fun item => deny predicate.negative
        (world.action {predicate with negative := false} (world.namedAgents agent) item)))
    else deny predicate.negative (deny patientNegative (bind q (world.domain noun)
      (world.action {predicate with negative := false} (world.namedAgents agent)))) := by
  cases passive <;> cases q <;> rfl

/-- Sound only against a complete domain and a separately provided total
    Boolean decision of the source action, for this covered clause. -/
theorem named_patient_preserves {E : Type u} {F : Type v}
    (world : Quantifiers.Situation E) (scope : F)
    (agent noun : String) (q : Quantifiers.Quantity) (predicate : Voice.Predicate)
    (patientNegative passive : Bool) (domain : List E)
    (test : F → String → Voice.Predicate → E → Bool)
    (complete : ∀ item, item ∈ domain ↔ world.domain noun item)
    (agrees : ∀ item, test scope agent {predicate with negative := false} item = true ↔
      world.action {predicate with negative := false} (world.namedAgents agent) item) :
    evaluate (build scope agent predicate q domain patientNegative passive)
      (fun frame name pred item => some (test frame name pred item)) = some true ↔
      (Quantifiers.Clause.mk passive (.named agent) (.quantified q noun patientNegative)
        predicate false).holds world := by
  classical
  have negAgrees (item : E) : test scope agent {predicate with negative := false} item = false ↔
      ¬ world.action {predicate with negative := false} (world.namedAgents agent) item := by
    rw [← agrees item]
    cases test scope agent {predicate with negative := false} item <;> simp
  rw [evaluate_build, source_shape]
  rcases predicate with ⟨verb, negative, time, aspect, flag, spatial⟩
  cases q <;> cases patientNegative <;> cases passive <;> cases negative <;>
    simp [plan, deny, bind, some_total, all_total, complete, agrees, negAgrees]

theorem missing_domain_refused {E : Type u} {F : Type v}
    (scope : F) (domains : String → Option (List E))
    (agent noun : String) (q : Quantifiers.Quantity) (predicate : Voice.Predicate)
    (patientNegative passive : Bool) (missing : domains noun = none) :
    lower? scope domains ⟨passive, .named agent, .quantified q noun patientNegative,
      predicate, false⟩ = none := by
  unfold lower?
  split <;> simp_all

/-- The actual public lowering preserves the source meaning under the two
    explicit correspondences. No result is claimed for a missing domain. -/
theorem lowering_preserves {E : Type u} {F : Type v}
    (world : Quantifiers.Situation E) (scope : F)
    (domains : String → Option (List E)) (agent noun : String)
    (q : Quantifiers.Quantity) (predicate : Voice.Predicate)
    (patientNegative passive : Bool) (domain : List E)
    (test : F → String → Voice.Predicate → E → Bool)
    (allowed : q ≠ .participation .each)
    (present : domains noun = some domain)
    (complete : ∀ item, item ∈ domain ↔ world.domain noun item)
    (agrees : ∀ item, test scope agent {predicate with negative := false} item = true ↔
      world.action {predicate with negative := false} (world.namedAgents agent) item) :
    (lower? scope domains ⟨passive, .named agent, .quantified q noun patientNegative,
      predicate, false⟩).bind (fun f => evaluate f
      (fun frame name pred item => some (test frame name pred item))) = some true ↔
      (Quantifiers.Clause.mk passive (.named agent) (.quantified q noun patientNegative)
        predicate false).holds world := by
  simpa [lower?, present, allowed] using
    (named_patient_preserves world scope agent noun q predicate patientNegative passive
      domain test complete agrees)

private def predicate (negative : Bool) : Voice.Predicate :=
  ⟨.see, negative, .neutral, .implicit, false, none⟩

private def clause (q : Quantifiers.Quantity) (patientNegative verbNegative passive : Bool) :
    Quantifiers.Clause :=
  ⟨passive, .named "и", .quantified q "ир" patientNegative, predicate verbNegative, false⟩

private def quantities : List Quantifiers.Quantity := [.some, .none, .participation .all]
private def booleans := [false, true]
private def domains : List (List Bool) :=
  [[], [false], [true], [false, true], [true, false], [true, true]]
private def options : List (Option Bool) := [none, some false, some true]
private def partialTables : List (Bool → Option Bool) :=
  options.flatMap (fun x => options.map (fun y => fun item => if item then y else x))
private def supplied (domain : List Bool) (name : String) : Option (List Bool) :=
  if name == "ир" then some domain else none

private def testModel (table : Bool → Option Bool) (scope : Nat) (agent : String)
    (action : Voice.Predicate) (item : Bool) : Option Bool :=
  if scope == 7 && agent == "и" && action == predicate false then table item else none

-- Independent scoped reference, not the normalized quantifier plan.
private def negate (negative : Bool) (x : Option Bool) : Option Bool :=
  x.map (fun b => if negative then !b else b)
private def existsValue (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some true) then some true
  else if values.all (· == some false) then some false else none
private def everyValue (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some false) then some false
  else if values.all (· == some true) then some true else none
private def reference (q : Quantifiers.Quantity) (values : List (Option Bool)) : Option Bool :=
  match q with
  | .some => existsValue values
  | .none => negate true (existsValue values)
  | .participation _ => everyValue values

private def expected (q : Quantifiers.Quantity) (patientNegative verbNegative passive : Bool)
    (domain : List Bool) (table : Bool → Option Bool) : Option Bool :=
  let values := domain.map table
  if passive then negate patientNegative (reference q (values.map (negate verbNegative)))
  else negate verbNegative (negate patientNegative (reference q values))

private def casePasses (q : Quantifiers.Quantity) (patientNegative verbNegative passive : Bool)
    (domain : List Bool) (table : Bool → Option Bool) : Bool :=
  let source := clause q patientNegative verbNegative passive
  match Quantifiers.parse (source.render true) with
  | some read =>
    read == source &&
      (match lower? 7 (supplied domain) read with
      | none => false
      | some formula =>
        evaluate formula (testModel table) ==
          expected q patientNegative verbNegative passive domain table)
  | none => false

private def matrix : List Bool :=
  quantities.flatMap (fun q => booleans.flatMap (fun p => booleans.flatMap (fun v =>
    booleans.flatMap (fun passive => domains.flatMap (fun domain =>
      partialTables.map (fun table => casePasses q p v passive domain table))))))

example : matrix.length = 1296 ∧ matrix.all id = true := by native_decide

private def run (source : Quantifiers.Clause) (domain : List Bool) :=
  (lower? 7 (supplied domain) source).bind
    (fun f => evaluate f (testModel some))

example : run (clause .some false true false) [false, true] = some false ∧
    run (clause .some false true true) [false, true] = some true := by decide
example : (lower? 7 (fun _ => (none : Option (List Bool)))
    (clause .some false false false)).isNone := by decide
example : run (clause .some false false false) [] = some false ∧
    run (clause (.participation .all) false false false) [] = some true := by decide
example : (lower? 7 (supplied [true])
    (clause (.participation .each) false false false)).isNone := by decide
example : (lower? 7 (supplied [true])
    {clause .some false false false with agent := .quantified .some "ир" false}).isNone := by decide
example : (lower? 7 (supplied [true])
    {clause .some false false false with jointly := true}).isNone := by decide

end Laiu.OriginQuantifierBridge
