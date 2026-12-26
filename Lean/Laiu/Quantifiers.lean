import Laiu.Particles
import Laiu.Pronouns
import Laiu.Voice

namespace Laiu.Quantifiers

inductive Quantity where
  | participation (mode : Particles.Participation)
  | some | none
  deriving DecidableEq, Repr

def Quantity.word : Quantity → String
  | .participation mode => mode.word
  | .some => "иам"
  | .none => "нэ"

def readQuantity (word : String) : Option Quantity :=
  match word with
  | "иам" => some .some
  | "нэ" => some .none
  | _ => (Particles.readParticipation [word]).map .participation

theorem read_quantity_word (quantity : Quantity) : readQuantity quantity.word = some quantity := by
  cases quantity with
  | participation mode => cases mode <;> rfl
  | some | none => rfl

inductive Argument where
  | named (word : String)
  | quantified (quantity : Quantity) (noun : String) (negative : Bool)
  deriving DecidableEq, Repr

def Argument.words : Argument → List String
  | .named word => [word]
  | .quantified quantity noun negative => (if negative then ["ли"] else []) ++ [quantity.word, noun]

def Argument.compact : Argument → Argument
  | .quantified .some noun true => .quantified .none noun false
  | .quantified .none noun true => .quantified .some noun false
  | argument => argument

private def Argument.oppositeExistence : Argument → Option Argument
  | .quantified .some noun false => some (.quantified .none noun false)
  | .quantified .none noun false => some (.quantified .some noun false)
  | _ => none

theorem compact_argument_no_longer (argument : Argument) :
    argument.compact.words.length ≤ argument.words.length := by
  cases argument with
  | named => exact Nat.le_refl _
  | quantified quantity noun negative =>
    cases quantity <;> cases negative <;> simp [Argument.compact, Argument.words, List.length]

structure ArgumentRead where
  argument : Argument
  surface : List String
  tail : List String

private def readAfterNegations (count : Nat) : List String → Option ArgumentRead
  | [] => none
  | first :: rest => do
    match readQuantity first with
    | some quantity =>
      let noun :: tail := rest | none
      if (Morphology.readNounForm noun).any (·.number == .singular) then
        some ⟨.quantified quantity noun (count % 2 != 0), List.replicate count "ли" ++ [first, noun], tail⟩
      else none
    | none =>
      let word := Pronouns.normalizeWord first
      if count == 0 && Voice.isParticipant word then some ⟨.named word, [first], rest⟩ else none

/-- Read a participant and keep its written prefix, including any repeated negation. -/
def readArgument (words : List String) : Option ArgumentRead :=
  let scanned := Syntax.takeNegationCount words
  readAfterNegations scanned.1 scanned.2

private theorem readAfterNegations_prefix (count : Nat) (words : List String) {reading : ArgumentRead}
    (accepted : readAfterNegations count words = some reading) :
    reading.surface ++ reading.tail = List.replicate count "ли" ++ words := by
  cases words with
  | nil => contradiction
  | cons first rest =>
    cases quantity : readQuantity first with
    | none =>
      simp [readAfterNegations, quantity] at accepted
      obtain ⟨⟨rfl, _⟩, rfl⟩ := accepted
      rfl
    | some quantity =>
      cases rest with
      | nil => simp [readAfterNegations, quantity] at accepted
      | cons noun tail =>
        simp [readAfterNegations, quantity] at accepted
        obtain ⟨_, rfl⟩ := accepted
        simp [List.append_assoc]

theorem read_argument_rejoins {words : List String} {reading : ArgumentRead}
    (accepted : readArgument words = some reading) : reading.surface ++ reading.tail = words := by
  exact (readAfterNegations_prefix _ _ accepted).trans (Syntax.takeNegationCount_rejoin words)

/-- Replacing following tokens leaves the already recognized participant intact. -/
theorem read_argument_with_tail {words : List String} {reading : ArgumentRead}
    (accepted : readArgument words = some reading) (tail : List String) :
    readArgument (reading.surface ++ tail) = some { reading with tail } := by
  have last := Syntax.takeNegationCount_boundary words
  unfold readArgument at accepted
  cases scanned : Syntax.takeNegationCount words with
  | mk count body =>
    rw [scanned] at accepted last
    cases body with
    | nil => contradiction
    | cons first rest =>
      have boundary : first ≠ "ли" := by simpa using last
      have scan (suffix : List String) :
          Syntax.takeNegationCount (List.replicate count "ли" ++ first :: suffix) = (count, first :: suffix) :=
        Syntax.takeNegationCount_replicate count _ (by simpa using boundary)
      cases quantity : readQuantity first with
      | none =>
        simp [readAfterNegations, quantity] at accepted
        obtain ⟨⟨rfl, valid⟩, rfl⟩ := accepted
        simp [readArgument, readAfterNegations, Syntax.takeNegationCount, boundary, quantity, valid]
      | some amount =>
        cases rest with
        | nil => simp [readAfterNegations, quantity] at accepted
        | cons noun rest =>
          simp [readAfterNegations, quantity] at accepted
          obtain ⟨valid, rfl⟩ := accepted
          simp [readArgument, List.append_assoc, scan, readAfterNegations, quantity, valid]

structure Clause where
  passive : Bool
  agent : Argument
  patient : Argument
  predicate : Voice.Predicate
  jointly : Bool
  deriving DecidableEq, Repr

def Clause.render (clause : Clause) (markPatient : Bool := false) : List String :=
  let predicate := Voice.predicateWords clause.predicate clause.passive
  let core := if clause.passive then clause.patient.words ++ predicate ++ [Voice.agentMarker] ++ clause.agent.words
    else clause.agent.words ++ predicate ++ (if markPatient then [Voice.patientMarker] else []) ++ clause.patient.words
  core ++ Syntax.spatialWords clause.predicate.spatial ++ (if clause.jointly then ["наау"] else [])

def Clause.compactArguments (clause : Clause) : Clause :=
  { clause with agent := if clause.jointly then clause.agent else clause.agent.compact
                patient := clause.patient.compact }

private def Clause.movePredicateNegation (clause : Clause) : Option Clause := do
  if !clause.predicate.negative then none else
    let predicate := { clause.predicate with negative := false }
    if clause.passive then
      if clause.jointly then none else
        let agent ← clause.agent.oppositeExistence
        return { clause with agent, predicate }
    else
      let patient ← clause.patient.oppositeExistence
      return { clause with patient, predicate }

def Clause.needsQuantifiedPatientMarker (clause : Clause) : Bool :=
  !clause.passive && clause.patient.words.head? == some "иам" &&
    (Voice.predicateWords clause.predicate false).getLast?.any (Phonology.hasSameVowelBoundary · "иам")

def Clause.markPatientForSpeech (clause : Clause) : Bool :=
  !clause.passive && ((match clause.patient with
    | .named word => Voice.needsMarkerBefore clause.predicate word
    | .quantified .. => clause.needsQuantifiedPatientMarker) ||
    Voice.junctionCount (clause.render true) < Voice.junctionCount clause.render)

private def Clause.speechForm (clause : Clause) (markPatient : Bool := false) : Clause × Bool :=
  let base := clause.compactArguments
  let marked := markPatient || base.markPatientForSpeech
  match base.movePredicateNegation with
  | none => (base, marked)
  | some shorter =>
    let shorterMarked := markPatient || shorter.markPatientForSpeech
    let candidate := shorter.render shorterMarked
    let baseline := base.render marked
    if candidate.length ≤ baseline.length && Voice.junctionCount candidate ≤ Voice.junctionCount baseline &&
        (Phonology.unwantedResemblance candidate).isNone then (shorter, shorterMarked) else (base, marked)

def Clause.renderForSpeech (clause : Clause) (markPatient : Bool := false) : List String :=
  let choice := clause.speechForm markPatient
  choice.1.render choice.2

private def commutingArguments (jointly : Bool) : Argument → Argument → Bool
  | .named _, _ | _, .named _ => true
  | .quantified _ _ false, .quantified _ _ _ => jointly
  | _, _ => false

private def commutingQuantifiers : Argument → Argument → Bool
  | .quantified .some _ false, .quantified .some _ false => true
  | .quantified (.participation _) _ false, .quantified (.participation _) _ false => true
  | _, _ => false

def Clause.voiceMayChange (clause : Clause) : Bool := !clause.predicate.negative &&
  (commutingArguments clause.jointly clause.agent clause.patient ||
    (!clause.jointly && commutingQuantifiers clause.agent clause.patient))

/-- Choose between voices when the context lets either participant come first. -/
def Clause.compactVoice (clause : Clause) : Clause × Bool :=
  let chosen := clause.speechForm
  let base := chosen.1
  let marked := chosen.2
  let baseline := base.render marked
  -- The change of voice can remove a junction that blocks moving ли on its own.
  let alternateBase := clause.compactArguments.movePredicateNegation.getD base
  let other := { alternateBase with passive := !alternateBase.passive }
  let otherMarked := other.markPatientForSpeech
  let candidate := other.render otherMarked
  let first := Voice.junctionCount baseline
  let second := Voice.junctionCount candidate
  if alternateBase.voiceMayChange && (Phonology.unwantedResemblance candidate).isNone &&
      (second < first || (second == first && candidate.length < baseline.length))
    then (other, otherMarked) else (base, marked)

def Clause.renderPreferredVoice (clause : Clause) : List String :=
  let (chosen, marked) := clause.compactVoice
  chosen.render marked

def parseAfterArgument (first : ArgumentRead) : Option Clause := do
  let (passive, predicate, rest) ← Voice.readPredicate first.tail
  let (marked, rest) := Syntax.takeFlag (if passive then Voice.agentMarker else Voice.patientMarker) rest
  if passive && !marked then none else
    let second ← readArgument rest
    let agent := if passive then second.argument else first.argument
    let patient := if passive then first.argument else second.argument
    let tail := second.tail
    let jointly := tail.getLast? == some "наау"
    let spatial ← Syntax.readSpatial (if jointly then tail.dropLast else tail)
    if let .quantified (.participation .each) _ _ := patient then none else
      if jointly && !(match agent with | .quantified (.participation .all) _ _ => true | _ => false) then none else
        return ⟨passive, agent, patient, { predicate with spatial := spatial }, jointly⟩

/-- A two-place predicate with noun or pronoun arguments, optionally bound by quantifiers. -/
def parse (words : List String) : Option Clause := do
  parseAfterArgument (← readArgument words)

structure Situation (α : Type _) where
  domain : String → Logic.Group α
  namedAgents : String → Logic.Group α
  namedPatient : String → α
  action : Voice.Predicate → Logic.Group α → α → Prop

private def deny (negative : Bool) (statement : Prop) : Prop := if negative then ¬ statement else statement

private def Quantity.bind {α : Type _} (quantity : Quantity) (members : Logic.Group α) (test : α → Prop) : Prop :=
  match quantity with
  | .participation _ => ∀ person, members person → test person
  | .some => ∃ person, members person ∧ test person
  | .none => ¬ ∃ person, members person ∧ test person

private def withinGroup {α : Type _} (members : Logic.Group α) (event : Logic.Group α → α → Prop)
    (person item : α) : Prop :=
  ∃ group, (∀ member, group member → members member) ∧ group person ∧ event group item

private def bindAgent {α : Type _} (world : Situation α) (event : Logic.Group α → α → Prop)
    (argument : Argument) (jointly : Bool) (scope : (α → Prop) → Prop) : Prop :=
  match argument with
  | .named word => scope (event (world.namedAgents word))
  | .quantified quantity noun negative =>
    let members := world.domain noun
    deny negative (if jointly then scope (event members) else
      quantity.bind members fun person =>
        scope (match quantity with
          | .participation .each => event (· = person)
          | _ => withinGroup members event person))

private def bindPatient {α : Type _} (world : Situation α) (argument : Argument) (scope : α → Prop) : Prop :=
  match argument with
  | .named word => scope (world.namedPatient word)
  | .quantified quantity noun negative => deny negative (quantity.bind (world.domain noun) scope)

/-- Each argument takes scope over the rest of the clause in the written order. -/
def Clause.holds {α : Type _} (world : Situation α) (clause : Clause) : Prop :=
  let event := world.action { clause.predicate with negative := false }
  let agent := bindAgent world event clause.agent clause.jointly
  let patient := bindPatient world clause.patient
  let negative := clause.predicate.negative
  if clause.passive then patient (fun item => deny negative (agent (· item)))
  else agent (fun participates => deny negative (patient participates))

/-- Deny the outermost operator in the written order. A named argument is
    transparent, so the predicate carries the denial when that argument comes first. -/
def Clause.complement (clause : Clause) : Clause :=
  if clause.passive then
    match clause.patient with
    | .named _ => { clause with predicate.negative := !clause.predicate.negative }
    | .quantified quantity noun negative => { clause with patient := .quantified quantity noun !negative }
  else
    match clause.agent with
    | .named _ => { clause with predicate.negative := !clause.predicate.negative }
    | .quantified quantity noun negative => { clause with agent := .quantified quantity noun !negative }

theorem complement_denies_clause {α : Type _} (world : Situation α) (clause : Clause) :
    clause.complement.holds world ↔ ¬ clause.holds world := by
  classical
  rcases clause with ⟨passive, agent, patient, predicate, jointly⟩
  cases passive with
  | false =>
    cases agent with
    | named word =>
      cases polarity : predicate.negative <;> simp [Clause.complement, Clause.holds, bindAgent, deny, polarity]
    | quantified quantity noun negative =>
      cases negative <;> simp [Clause.complement, Clause.holds, bindAgent, deny]
  | true =>
    cases patient with
    | named word =>
      cases polarity : predicate.negative <;> simp [Clause.complement, Clause.holds, bindPatient, deny, polarity]
    | quantified quantity noun negative =>
      cases negative <;> simp [Clause.complement, Clause.holds, bindPatient, deny]

theorem complement_twice (clause : Clause) : clause.complement.complement = clause := by
  rcases clause with ⟨passive, agent, patient, predicate, jointly⟩
  cases passive <;> cases agent <;> cases patient <;> cases predicate <;> simp [Clause.complement]

/-- The four object readings used by the learner's explanation. -/
inductive Coverage where
  | all | notAll | some | none
  deriving DecidableEq, Repr

def Coverage.word : Coverage → String
  | .all => "all"
  | .notAll => "notAll"
  | .some => "some"
  | .none => "none"

def Coverage.complement : Coverage → Coverage
  | .all => .notAll
  | .notAll => .all
  | .some => .none
  | .none => .some

/-- With an active named subject the two negations both act on the object
    quantifier. A quantified subject or a passive clause needs its own explanation. -/
def Clause.coverage (clause : Clause) : Option Coverage :=
  match clause.passive, clause.agent, clause.patient, clause.jointly with
  | false, .named _, .quantified quantity _ negative, false => do
    let base : Coverage ← match quantity with
      | .participation .all => some .all
      | .participation .each => none
      | .some => some .some
      | .none => some .none
    return if clause.predicate.negative != negative then base.complement else base
  | _, _, _, _ => none

theorem complement_coverage (clause : Clause) :
    clause.complement.coverage = clause.coverage.map Coverage.complement := by
  rcases clause with ⟨passive, agent, patient, predicate, jointly⟩
  cases passive <;> cases agent <;> cases patient <;> cases jointly <;> try rfl
  rename_i subject quantity noun negative
  rcases quantity with (_ | _) | _ | _ <;> cases negative <;> cases polarity : predicate.negative <;>
    simp [Clause.complement, Clause.coverage, polarity, Coverage.complement]

def Coverage.holds {α : Type _} (coverage : Coverage) (members : Logic.Group α) (test : α → Prop) : Prop :=
  match coverage with
  | .all => ∀ item, members item → test item
  | .notAll => ¬ ∀ item, members item → test item
  | .some => ∃ item, members item ∧ test item
  | .none => ¬ ∃ item, members item ∧ test item

/-- The explanation concerns the positive action on this very group, for
    arbitrary domains (including the empty one) and both positions of ли. -/
theorem coverage_iff_holds {α : Type _} (world : Situation α) (clause : Clause)
    {coverage : Coverage} (read : clause.coverage = some coverage) :
    ∃ subject noun, clause.agent = .named subject ∧
      (∃ quantity negative, clause.patient = .quantified quantity noun negative) ∧
      (clause.holds world ↔ coverage.holds (world.domain noun)
        (world.action { clause.predicate with negative := false } (world.namedAgents subject))) := by
  classical
  rcases clause with ⟨passive, agent, patient, predicate, jointly⟩
  cases passive <;> cases agent <;> cases patient <;> cases jointly <;> try contradiction
  rename_i subject quantity noun negative
  refine ⟨subject, noun, rfl, ⟨quantity, negative, rfl⟩, ?_⟩
  rcases quantity with (_ | _) | _ | _ <;> cases negative <;> cases polarity : predicate.negative <;>
    simp [Clause.coverage, polarity, Coverage.complement] at read
  all_goals
    subst coverage
    simp [Clause.holds, bindAgent, bindPatient, deny, polarity, Quantity.bind, Coverage.holds]

theorem coverage_empty {α : Type _} (test : α → Prop) :
    Coverage.all.holds (fun _ => False) test ∧ Coverage.none.holds (fun _ => False) test ∧
    ¬ Coverage.some.holds (fun _ => False) test ∧ ¬ Coverage.notAll.holds (fun _ => False) test := by
  simp [Coverage.holds]

/-- With a nonempty group, seeing nobody is one way of not seeing everyone. -/
theorem none_implies_not_all {α : Type _} {members : Logic.Group α} {test : α → Prop}
    (inhabited : ∃ item, members item) (nobody : Coverage.none.holds members test) :
    Coverage.notAll.holds members test := by
  obtain ⟨item, inside⟩ := inhabited
  exact fun everyone => nobody ⟨item, inside, everyone item inside⟩

private def Argument.rename (name : String → Option String) : Argument → Option Argument
  | .named word => (name word).map .named
  | argument => some argument

def Clause.renameArguments (clause : Clause) (name : String → Option String) : Option Clause := do
  let agent ← clause.agent.rename name
  let patient ← clause.patient.rename name
  return { clause with agent, patient }

theorem renamed_arguments_keep_meaning {α : Type _} {source target : Situation α}
    {before after : Clause} {name : String → Option String}
    (renamed : before.renameArguments name = some after)
    (domains : target.domain = source.domain) (action : target.action = source.action)
    (agents : ∀ old new, name old = some new → target.namedAgents new = source.namedAgents old)
    (patients : ∀ old new, name old = some new → target.namedPatient new = source.namedPatient old) :
    after.holds target ↔ before.holds source := by
  obtain ⟨agent, agentRead, tail⟩ := Option.bind_eq_some_iff.mp renamed
  obtain ⟨patient, patientRead, result⟩ := Option.bind_eq_some_iff.mp tail
  obtain rfl := Option.some.inj result
  have agentDenotation (event : Logic.Group α → α → Prop) (scope : (α → Prop) → Prop) :
      bindAgent target event agent before.jointly scope =
        bindAgent source event before.agent before.jointly scope := by
    cases previous : before.agent with
    | named word =>
      simp [Argument.rename, previous, Option.map_eq_some_iff] at agentRead
      obtain ⟨next, named, rfl⟩ := agentRead
      simp [bindAgent, agents word next named]
    | quantified quantity noun negative =>
      simp [Argument.rename, previous] at agentRead
      subst agent
      simp [bindAgent, domains]
  have patientDenotation (scope : α → Prop) :
      bindPatient target patient scope = bindPatient source before.patient scope := by
    cases previous : before.patient with
    | named word =>
      simp [Argument.rename, previous, Option.map_eq_some_iff] at patientRead
      obtain ⟨next, named, rfl⟩ := patientRead
      simp [bindPatient, patients word next named]
    | quantified quantity noun negative =>
      simp [Argument.rename, previous] at patientRead
      subst patient
      simp [bindPatient, domains]
  simp [Clause.holds, action, agentDenotation, patientDenotation]

private theorem compact_patient_keeps_meaning {α : Type _} (world : Situation α)
    (argument : Argument) (scope : α → Prop) :
    bindPatient world argument.compact scope ↔ bindPatient world argument scope := by
  classical
  cases argument with
  | named => rfl
  | quantified quantity noun negative =>
    cases quantity <;> cases negative <;> simp [Argument.compact, bindPatient, Quantity.bind, deny]

private theorem compact_agent_keeps_meaning {α : Type _} (world : Situation α)
    (event : Logic.Group α → α → Prop) (argument : Argument) (jointly : Bool) (scope : (α → Prop) → Prop) :
    bindAgent world event (if jointly then argument else argument.compact) jointly scope ↔
      bindAgent world event argument jointly scope := by
  classical
  cases jointly with
  | true => rfl
  | false =>
    cases argument with
    | named => rfl
    | quantified quantity noun negative =>
      cases quantity <;> cases negative <;> simp [Argument.compact, bindAgent, Quantity.bind, deny]

theorem compact_arguments_keeps_meaning {α : Type _} (world : Situation α) (clause : Clause) :
    clause.compactArguments.holds world ↔ clause.holds world := by
  have patient := funext (fun scope => propext (compact_patient_keeps_meaning world clause.patient scope))
  have agent := funext (fun scope => propext (compact_agent_keeps_meaning world
    (world.action { clause.predicate with negative := false }) clause.agent clause.jointly scope))
  simp only [Clause.holds, Clause.compactArguments, patient, agent]

private theorem opposite_patient_denies_original {α : Type _} (world : Situation α)
    {original changed : Argument} (opposite : original.oppositeExistence = some changed) (scope : α → Prop) :
    bindPatient world changed scope ↔ ¬ bindPatient world original scope := by
  classical
  cases original with
  | named => contradiction
  | quantified quantity noun negative =>
    cases quantity <;> cases negative <;> simp [Argument.oppositeExistence] at opposite
    all_goals subst changed; simp [bindPatient, Quantity.bind, deny]

private theorem opposite_agent_denies_original {α : Type _} (world : Situation α)
    (event : Logic.Group α → α → Prop) {original changed : Argument}
    (opposite : original.oppositeExistence = some changed) (scope : (α → Prop) → Prop) :
    bindAgent world event changed false scope ↔ ¬ bindAgent world event original false scope := by
  classical
  cases original with
  | named => contradiction
  | quantified quantity noun negative =>
    cases quantity <;> cases negative <;> simp [Argument.oppositeExistence] at opposite
    all_goals subst changed; simp [bindAgent, Quantity.bind, deny]

theorem moving_predicate_negation_keeps_meaning {α : Type _} (world : Situation α)
    {clause shorter : Clause} (moved : clause.movePredicateNegation = some shorter) :
    shorter.holds world ↔ clause.holds world := by
  cases negative : clause.predicate.negative with
  | false => simp [Clause.movePredicateNegation, negative] at moved
  | true =>
    cases passive : clause.passive with
    | false =>
      cases opposite : clause.patient.oppositeExistence with
      | none => simp [Clause.movePredicateNegation, negative, passive, opposite] at moved
      | some changed =>
        have same := funext (fun scope => propext (opposite_patient_denies_original world opposite scope))
        simp [Clause.movePredicateNegation, negative, passive, opposite] at moved
        subst shorter
        simp [Clause.holds, passive, negative, deny, same]
    | true =>
      cases jointly : clause.jointly with
      | true => simp [Clause.movePredicateNegation, negative, passive, jointly] at moved
      | false =>
        cases opposite : clause.agent.oppositeExistence with
        | none => simp [Clause.movePredicateNegation, negative, passive, jointly, opposite] at moved
        | some changed =>
          have same := funext (fun scope => propext (opposite_agent_denies_original world
            (world.action { clause.predicate with negative := false }) opposite scope))
          simp [Clause.movePredicateNegation, negative, passive, jointly, opposite] at moved
          subst shorter
          simp [Clause.holds, passive, negative, jointly, deny, same]

theorem speech_form_keeps_meaning {α : Type _} (world : Situation α) (clause : Clause) (markPatient : Bool) :
    (clause.speechForm markPatient).1.holds world ↔ clause.holds world := by
  have compact := compact_arguments_keeps_meaning world clause
  simp only [Clause.speechForm]
  split
  · exact compact
  · rename_i moved
    split
    · exact (moving_predicate_negation_keeps_meaning world moved).trans compact
    · exact compact

theorem moving_negation_does_not_add_words (clause : Clause) (markPatient : Bool) :
    (clause.renderForSpeech markPatient).length ≤
      (clause.compactArguments.render (markPatient || clause.compactArguments.markPatientForSpeech)).length := by
  dsimp only [Clause.renderForSpeech, Clause.speechForm]
  split
  · exact Nat.le_refl _
  · split
    · rename_i chosen
      simp at chosen
      exact chosen.1.1
    · exact Nat.le_refl _

private theorem alternate_base_keeps_meaning {α : Type _} (world : Situation α) (clause : Clause) :
    (clause.compactArguments.movePredicateNegation.getD clause.speechForm.1).holds world ↔ clause.holds world := by
  cases moved : clause.compactArguments.movePredicateNegation with
  | none => simpa [moved] using speech_form_keeps_meaning world clause false
  | some shorter =>
    simpa [moved] using
      (moving_predicate_negation_keeps_meaning world moved).trans (compact_arguments_keeps_meaning world clause)

private theorem fixed_arguments_commute {α : Type _} (world : Situation α)
    (event : Logic.Group α → α → Prop) (jointly : Bool) (agent patient : Argument)
    (stable : commutingArguments jointly agent patient = true) :
    bindAgent world event agent jointly (bindPatient world patient) ↔
      bindPatient world patient (fun item => bindAgent world event agent jointly (· item)) := by
  cases agent with
  | named => rfl
  | quantified quantity actors actorNegative =>
    cases patient with
    | named => rfl
    | quantified amount objects objectNegative =>
      cases actorNegative with
      | true => contradiction
      | false =>
        have together : jointly = true := stable
        subst jointly
        rfl

private theorem matching_quantifiers_commute {α : Type _} (world : Situation α)
    (event : Logic.Group α → α → Prop) (agent patient : Argument)
    (stable : commutingQuantifiers agent patient = true) :
    bindAgent world event agent false (bindPatient world patient) ↔
      bindPatient world patient (fun item => bindAgent world event agent false (· item)) := by
  cases agent with
  | named => rfl
  | quantified quantity actors actorNegative =>
    cases patient with
    | named => rfl
    | quantified amount objects objectNegative =>
      cases quantity <;> cases amount <;> cases actorNegative <;> cases objectNegative <;>
        simp [commutingQuantifiers] at stable
      · constructor
        · intro holds item valid actor member
          exact holds actor member item valid
        · intro holds actor member item valid
          exact holds item valid actor member
      · constructor
        · rintro ⟨actor, member, item, valid, occurs⟩
          exact ⟨item, valid, actor, member, occurs⟩
        · rintro ⟨item, valid, actor, member, occurs⟩
          exact ⟨actor, member, item, valid, occurs⟩

theorem changing_voice_keeps_meaning {α : Type _} (world : Situation α) (clause : Clause)
    (stable : clause.voiceMayChange = true) :
    ({ clause with passive := !clause.passive } : Clause).holds world ↔ clause.holds world := by
  have clean : clause.predicate.negative = false := by
    simp [Clause.voiceMayChange, Bool.and_eq_true] at stable
    exact stable.1
  let event := world.action { clause.predicate with negative := false }
  have scopes : bindAgent world event clause.agent clause.jointly (bindPatient world clause.patient) ↔
      bindPatient world clause.patient (fun item => bindAgent world event clause.agent clause.jointly (· item)) := by
    by_cases fixed : commutingArguments clause.jointly clause.agent clause.patient = true
    · exact fixed_arguments_commute world event clause.jointly clause.agent clause.patient fixed
    · have matching : clause.jointly = false ∧ commutingQuantifiers clause.agent clause.patient = true := by
        simpa [Clause.voiceMayChange, clean, fixed] using stable
      rw [matching.1]
      exact matching_quantifiers_commute world event clause.agent clause.patient matching.2
  cases voice : clause.passive with
  | false => simpa [Clause.holds, deny, clean, event, voice] using scopes.symm
  | true => simpa [Clause.holds, deny, clean, event, voice] using scopes

theorem compact_voice_keeps_meaning {α : Type _} (world : Situation α) (clause : Clause) :
    clause.compactVoice.1.holds world ↔ clause.holds world := by
  dsimp only [Clause.compactVoice]
  split
  · rename_i selected
    simp at selected
    exact (changing_voice_keeps_meaning world _ selected.1.1).trans (alternate_base_keeps_meaning world clause)
  · exact speech_form_keeps_meaning world clause false

theorem preferred_voice_adds_no_junctions (clause : Clause) :
    Voice.junctionCount clause.renderPreferredVoice ≤ Voice.junctionCount clause.renderForSpeech := by
  dsimp only [Clause.renderPreferredVoice, Clause.compactVoice, Clause.renderForSpeech]
  split
  · rename_i selected
    simp at selected
    dsimp
    omega
  · exact Nat.le_refl _

theorem modes_preserve_participation {α : Type _} (world : Situation α) (mode : Particles.Participation)
    (noun item : String) (predicate : Voice.Predicate) :
    (Clause.holds world ⟨false, .quantified (.participation mode) noun false, .named item,
      { predicate with negative := false }, false⟩) ↔
      Particles.Participation.holds (world.domain noun)
        (fun group => world.action { predicate with negative := false } group (world.namedPatient item)) mode := by
  cases mode <;> rfl

theorem together_uses_the_whole_group {α : Type _} (world : Situation α) (noun item : String)
    (predicate : Voice.Predicate) :
    (Clause.holds world ⟨false, .quantified (.participation .all) noun false, .named item,
      { predicate with negative := false }, true⟩) ↔
      Logic.together (world.domain noun)
        (fun group => world.action { predicate with negative := false } group (world.namedPatient item)) := by
  rfl

theorem named_passive_adds_two_words (clause : Clause) :
    ({ clause with passive := false } : Clause).render.length + 2 =
      ({ clause with passive := true } : Clause).render.length := by
  simp [Clause.render, Voice.predicateWords]
  omega

private def positiveQuantifiers (passive : Bool) (agent patient : Quantity) (actors objects : String)
    (predicate : Voice.Predicate) : Clause :=
  ⟨passive, .quantified agent actors false, .quantified patient objects false,
    { predicate with negative := false }, false⟩

theorem existentials_can_change_voice {α : Type _} (world : Situation α) (actors objects : String)
    (predicate : Voice.Predicate) :
    (positiveQuantifiers false .some .some actors objects predicate).holds world ↔
      (positiveQuantifiers true .some .some actors objects predicate).holds world := by
  exact (changing_voice_keeps_meaning world (positiveQuantifiers false .some .some actors objects predicate) rfl).symm

theorem universals_can_change_voice {α : Type _} (world : Situation α) (actors objects : String)
    (mode : Particles.Participation) (predicate : Voice.Predicate) :
    (positiveQuantifiers false (.participation mode) (.participation .all) actors objects predicate).holds world ↔
      (positiveQuantifiers true (.participation mode) (.participation .all) actors objects predicate).holds world := by
  exact (changing_voice_keeps_meaning world
    (positiveQuantifiers false (.participation mode) (.participation .all) actors objects predicate) rfl).symm

private def love (passive : Bool) : Clause :=
  ⟨passive, .quantified (.participation .all) "ир" false, .quantified .some "ир" false,
    ⟨.love, false, .neutral, .implicit, false, none⟩, false⟩

theorem read_each_has_someone : parse ["ам", "ир", "мил", "иам", "ир"] = some (love false) := by decide

theorem read_someone_for_everyone :
    parse ["иам", "ир", "сэ", "мил", "рэн", "ам", "ир"] = some (love true) := by decide

theorem common_object_implies_each_has_one {α : Type _} (world : Situation α)
    (common : (love true).holds world) : (love false).holds world := by
  obtain ⟨item, inside, all⟩ := common
  intro person member
  exact ⟨item, inside, all person member⟩

private def separateObjects : Situation Bool :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ => false,
    fun _ group item => group (!item) ∧ ∀ person, group person → person = !item⟩

/-- In a scene with two people, each loves the other and nobody is loved by both. -/
theorem reversing_scope_can_change_the_reading :
    (love false).holds separateObjects ∧ ¬ (love true).holds separateObjects := by
  constructor
  · intro person _
    refine ⟨!person, trivial, (· = person), fun _ _ => trivial, rfl, ?_, ?_⟩
    · simp
    · intro other equal
      simpa using equal
  · rintro ⟨item, _, all⟩
    obtain ⟨group, _, member, _, only⟩ := all item trivial
    have impossible := only item member
    cases item <;> cases impossible

private def seeing (negativeAgent negativeVerb : Bool) : Clause :=
  ⟨false, .quantified (.participation .all) "ир" negativeAgent, .quantified .some "ир" false,
    ⟨.see, negativeVerb, .neutral, .implicit, false, none⟩, false⟩

private def oneWitness : Situation Bool :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ => false,
    fun _ group _ => group true ∧ ¬ group false⟩

/-- Moving ли from the first quantifier to the verb changes who is claimed to see someone. -/
theorem denying_all_differs_from_denying_each :
    (seeing true false).holds oneWitness ∧ ¬ (seeing false true).holds oneWitness := by
  constructor
  · intro every
    obtain ⟨_, _, group, _, included, _, excludes⟩ := every false trivial
    exact excludes included
  · intro nobody
    exact nobody true trivial ⟨true, trivial, (· = true), fun _ _ => trivial, rfl, rfl, by decide⟩

end Laiu.Quantifiers
