import Laiu.OriginBridge
import Laiu.Reported
import Laiu.WorldSemantics

/-! ORIGIN-03 · structural bridge to the actual typed parsers. Experimental,
    limited to explicitly resolved single actions and one content frame.
    No truth conditions for individual Laiu operators are chosen here. -/
namespace Laiu.OriginSpeech

open OriginSemantics OriginBridge Modality Syntax

universe u v w z

inductive FrameKind where
  | desire | report | directive
  deriving DecidableEq, Repr

def FrameKind.arity : FrameKind → Nat
  | .desire => 1
  | .report | .directive => 2

structure Mappings (E : Type u) (R : Type v) (F : Type w) where
  surface : SurfaceMap E R F String Time
  distinctParticipants : surface.speaker ≠ surface.listener
  frameKey : FrameKind → R
  distinct : Function.Injective frameKey

def relativeRole : Person → Option Role
  | .speaker => some .speaker
  | .listener => some .listener
  | _ => none

private def lowerAction {E : Type u} {R : Type v} {F : Type w}
    (m : Mappings E R F) (a : SimpleAction) : Option (Claim E R F) :=
  if !a.again && !a.continuing && !a.result && a.phase == .neutral &&
      a.arguments.isEmpty && a.time != .implicit then
    match relativeRole a.subject with
    | some role => lower m.surface ⟨role, a.verb.word, a.time, a.negative⟩
    | none => none
  else none

private def frame {E : Type u} {R : Type v} {F : Type w}
    (m : Mappings E R F) (kind : FrameKind) (participants : List Person)
    (time : Time) (negative : Bool) (child : SimpleAction) : Option (FramedClaim E R F) :=
  if time = .implicit then none else
    match participants.mapM relativeRole, m.surface.scope time, lowerAction m child with
    | some roles, some scope, some content =>
      let args := roles.map m.surface.resolve
      if h : args.length = kind.arity then
        some ⟨⟨⟨m.frameKey kind, kind.arity⟩, args, scope, h⟩, content, negative⟩
      else none
    | _, _, _ => none

private def lowerReport {E : Type u} {R : Type v} {F : Type w}
    (m : Mappings E R F) (s : Reported.Speech) : Option (FramedClaim E R F) :=
  frame m (if s.force == .directive then .directive else .report)
    [s.speaker, s.recipient] s.time false s.child

private def lowerDesire {E : Type u} {R : Type v} {F : Type w}
    (m : Mappings E R F) (c : Clause) : Option (FramedClaim E R F) :=
  if c.operator == .desire && c.phase == .neutral && !c.result then
    match c.complement with
    | .action (.simple child) => frame m .desire [c.subject] c.time c.negative child
    | _ => none
  else none

/-- Actual parser entry points, not another surface parser. The anchor must be
    resolved by the caller as in ORIGIN-02. Unsupported forms return none. -/
def readReport {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    (resolved actual : A) (m : Mappings E R F) (short : Bool) (words : List String) :
    Option (FramedClaim E R F) :=
  if resolved = actual then (Reported.parse short words).bind (lowerReport m) else none

def readDesire {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    (resolved actual : A) (m : Mappings E R F) (words : List String) :
    Option (FramedClaim E R F) :=
  if resolved = actual then (Modality.parse words).bind (lowerDesire m) else none

theorem distinct_frame_kinds {E : Type u} {R : Type v} {F : Type w}
    (m : Mappings E R F) (a b : FrameKind) (different : a ≠ b) : m.frameKey a ≠ m.frameKey b :=
  fun same => different (m.distinct same)

theorem stale_report_rejected {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} (resolved actual : A) (m : Mappings E R F) (short : Bool) (words : List String)
    (stale : resolved ≠ actual) : readReport resolved actual m short words = none := by
  simp [readReport, stale]

theorem stale_desire_rejected {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} (resolved actual : A) (m : Mappings E R F) (words : List String)
    (stale : resolved ≠ actual) : readDesire resolved actual m words = none := by
  simp [readDesire, stale]


/-! Concrete parser fixtures use arbitrary identifiers, not a new lexicon. -/
private inductive FixtureKey where
  | action | frame (kind : FrameKind)
  deriving DecidableEq, Repr

private def fixture : Mappings String FixtureKey Time where
  surface := {
    speaker := "x"
    listener := "y"
    relation := fun word => if word = "ки" then some ⟨.action, 1⟩ else none
    scope := fun t => if t = .implicit then none else some t }
  distinctParticipants := by decide
  frameKey := .frame
  distinct := by
    intro a b h
    exact FixtureKey.frame.inj h

private structure Projection where
  frameKey : FixtureKey
  frameArguments : List String
  frameScope : Time
  contentKey : FixtureKey
  contentArguments : List String
  contentScope : Time
  contentNegative : Bool
  frameNegative : Bool
  deriving DecidableEq, Repr

private def projected (f : FramedClaim String FixtureKey Time) : Projection :=
  ⟨f.frame.relation.key, f.frame.arguments, f.frame.scope,
    f.content.atom.relation.key, f.content.atom.arguments, f.content.atom.scope,
    f.content.negative, f.negative⟩

private def messageWords := ["и", "мит", "ло", "куа", "а", "тэ", "а", "ли", "ки", "лу", "эт"]
private def directiveWords := ["и", "мит", "ло", "куа", "а", "тэ", "а", "мо", "ли", "ки", "лу", "эт"]
private def desireWords := ["а", "ми", "лэ", "ли", "ки", "лу"]
private def negativeDesireWords := ["а", "ли", "ми", "лэ", "ли", "ки", "лу"]

set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- Same negative content is not the same relation to that content. -/
example :
    (readReport 1 1 fixture false messageWords).map projected =
      some ⟨.frame .report, ["x", "y"], .past, .action, ["y"], .future, true, false⟩ ∧
    (readReport 1 1 fixture false directiveWords).map projected =
      some ⟨.frame .directive, ["x", "y"], .past, .action, ["y"], .future, true, false⟩ ∧
    (readDesire 1 1 fixture desireWords).map projected =
      some ⟨.frame .desire, ["y"], .present, .action, ["y"], .future, true, false⟩ ∧
    (readDesire 1 1 fixture negativeDesireWords).map projected =
      some ⟨.frame .desire, ["y"], .present, .action, ["y"], .future, true, true⟩ := by native_decide

/-- Existing short reported imperative preserves frame, content and both scopes. -/
example :
    (readReport 1 1 fixture true (Reported.compact true directiveWords)).map projected =
    (readReport 1 1 fixture false directiveWords).map projected := by native_decide

private def flippedFixture : Mappings String FixtureKey Time where
  surface := { fixture.surface with speaker := "y", listener := "x" }
  distinctParticipants := by decide
  frameKey := fixture.frameKey
  distinct := fixture.distinct

/-- The same entities and scopes survive a move to the other speaker when
    the existing relative forms are correspondingly exchanged. -/
example :
    (readReport 1 1 flippedFixture false
      ["а", "мит", "ло", "куа", "и", "тэ", "и", "ли", "ки", "лу", "эт"]).map projected =
      (readReport 1 1 fixture false messageWords).map projected ∧
    (readReport 1 1 flippedFixture false
      ["а", "мит", "ло", "куа", "и", "тэ", "и", "мо", "ли", "ки", "лу", "эт"]).map projected =
      (readReport 1 1 fixture false directiveWords).map projected ∧
    (readDesire 1 1 flippedFixture ["и", "ми", "лэ", "ли", "ки", "лу"]).map projected =
      (readDesire 1 1 fixture desireWords).map projected ∧
    (readDesire 1 1 flippedFixture ["и", "ли", "ми", "лэ", "ли", "ки", "лу"]).map projected =
      (readDesire 1 1 fixture negativeDesireWords).map projected ∧
    (readReport 1 1 flippedFixture false messageWords).map projected ≠
      (readReport 1 1 fixture false messageWords).map projected := by native_decide

/-- No implicit scopes, unresolved entities, unsupported lexical matches or
    false conversion of a standalone imperative into an assertion of its content. -/
example :
    (readReport 1 2 fixture false directiveWords).isNone = true ∧
    (readDesire 1 2 fixture desireWords).isNone = true ∧
    (readReport 1 1 fixture false ["и", "мит", "куа", "а", "тэ", "а", "мо", "ки", "лу", "эт"]).isNone = true ∧
    (readReport 1 1 fixture false ["и", "мит", "ло", "куа", "о", "тэ", "о", "мо", "ки", "лу", "эт"]).isNone = true ∧
    (readDesire 1 1 fixture ["а", "ми", "лэ", "ру", "лу"]).isNone = true ∧
    (readDesire 1 1 fixture ["мо", "ли", "ки", "лу"]).isNone = true ∧
    (readReport 1 1 fixture false ["и", "ли", "мит", "ло", "куа", "а", "тэ", "а", "мо", "ли", "ки", "лу", "эт"]).isNone = true := by native_decide


/-! ORIGIN-03c · inverse rendering is checked against the actual parser.
    A supplied inverse may be incomplete or inconsistent; no candidate is
    returned unless the whole resolved frame is recovered. -/

structure Rendering (E : Type u) (R : Type v) (F : Type w) where
  action : RenderMap E R F String Time
  kind : R → Option FrameKind

private def personOfRole : Role → Person
  | .speaker => .speaker
  | .listener => .listener

private def restoreAction {E : Type u} {R : Type v} {F : Type w}
    (render : Rendering E R F) (claim : Claim E R F) : Option SimpleAction := do
  let a ← lift render.action claim
  if known : a.verb ∈ Morphology.verbs then
    guard (a.clock != .implicit)
    return ⟨personOfRole a.role, a.negative, false, .neutral, ⟨a.verb, known⟩,
      a.clock, false, false, []⟩
  else none

private def candidate {E : Type u} {R : Type v} {F : Type w}
    (render : Rendering E R F) (claim : FramedClaim E R F) : Option (FrameKind × List String) := do
  let kind ← render.kind claim.frame.relation.key
  let time ← render.action.clock claim.frame.scope
  guard (time != .implicit)
  let roles ← claim.frame.arguments.mapM render.action.role
  let child ← restoreAction render claim.content
  match kind, roles with
  | .desire, [role] =>
    let clause : Clause := ⟨personOfRole role, .desire, claim.negative, .neutral, time,
      false, .action (.simple child)⟩
    return (kind, clause.render)
  | .report, [source, recipient] | .directive, [source, recipient] =>
    guard (!claim.negative)
    let speech : Reported.Speech := ⟨personOfRole source, personOfRole recipient, time,
      if kind = .directive then .directive else .message, child⟩
    return (kind, speech.render false)
  | _, _ => none

/-- The selected kind chooses a real parser; reports are rendered in full
    canonical form, not necessarily in the original spelling. -/
def readRendered {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    (resolved actual : A) (m : Mappings E R F) (rendered : FrameKind × List String) :
    Option (FramedClaim E R F) :=
  match rendered.1 with
  | .desire => readDesire resolved actual m rendered.2
  | _ => readReport resolved actual m false rendered.2

private def checkCandidate {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} [DecidableEq E] [DecidableEq R] [DecidableEq F]
    (resolved actual : A) (m : Mappings E R F) (claim : FramedClaim E R F)
    (rendered : FrameKind × List String) : Option (FrameKind × List String) :=
  if readRendered resolved actual m rendered = some claim then some rendered else none

def writeFrame {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    [DecidableEq E] [DecidableEq R] [DecidableEq F]
    (resolved actual : A) (m : Mappings E R F) (render : Rendering E R F)
    (claim : FramedClaim E R F) : Option (FrameKind × List String) :=
  if resolved = actual then (candidate render claim).bind (checkCandidate resolved actual m claim)
  else none

/-- Every successful rendering recovers the complete original core claim,
    including both scopes, argument order, arities and both polarities. -/
theorem writeFrame_recovers {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    [DecidableEq E] [DecidableEq R] [DecidableEq F]
    (resolved actual : A) (m : Mappings E R F) (render : Rendering E R F)
    (claim : FramedClaim E R F) (words : FrameKind × List String)
    (written : writeFrame resolved actual m render claim = some words) :
    readRendered resolved actual m words = some claim := by
  by_cases anchor : resolved = actual
  · subst resolved
    cases h : candidate render claim with
    | none => simp [writeFrame, h] at written
    | some c =>
      simp [writeFrame, h, checkCandidate] at written
      obtain ⟨back, rfl⟩ := written
      exact back
  · simp [writeFrame, anchor] at written

theorem stale_render_rejected {A : Type z} [DecidableEq A] {E : Type u} {R : Type v} {F : Type w}
    [DecidableEq E] [DecidableEq R] [DecidableEq F]
    (resolved actual : A) (m : Mappings E R F) (render : Rendering E R F)
    (claim : FramedClaim E R F) (stale : resolved ≠ actual) :
    writeFrame resolved actual m render claim = none := by
  simp [writeFrame, stale]

/-- Recovery is independent of the chosen model; unknown frame values and
    both polarities are preserved because the resolved claim itself is equal. -/
theorem writeFrame_preserves_truth {A : Type z} [DecidableEq A] {E : Type u} {R : Type v}
    {F : Type w} [DecidableEq E] [DecidableEq R] [DecidableEq F]
    (resolved actual : A) (m : Mappings E R F) (render : Rendering E R F)
    (claim : FramedClaim E R F) (words : FrameKind × List String)
    (model : Atom E R F → Claim E R F → Option Bool)
    (written : writeFrame resolved actual m render claim = some words) :
    (readRendered resolved actual m words).bind (fun c => c.truth model) = claim.truth model := by
  rw [writeFrame_recovers resolved actual m render claim words written]
  rfl

private def fixtureRender : Rendering String FixtureKey Time where
  action := {
    role := fun e => if e = "x" then some .speaker else if e = "y" then some .listener else none
    verb := fun r => if r.key = .action ∧ r.arity = 1 then some "ки" else none
    clock := fun t => if t = .implicit then none else some t }
  kind := fun k => match k with
    | .frame kind => some kind
    | .action => none

private def readFixture := readRendered 1 1 fixture
private def writeFixture := writeFrame 1 1 fixture fixtureRender

example :
    (readFixture (.report, messageWords)).bind writeFixture = some (.report, messageWords) ∧
    (readFixture (.directive, directiveWords)).bind writeFixture = some (.directive, directiveWords) ∧
    (readFixture (.desire, desireWords)).bind writeFixture = some (.desire, desireWords) ∧
    (readFixture (.desire, negativeDesireWords)).bind writeFixture = some (.desire, negativeDesireWords) ∧
    (readReport 1 1 fixture true (Reported.compact true directiveWords)).bind writeFixture =
      some (.directive, directiveWords) := by native_decide

private def wrongRoles : Rendering String FixtureKey Time :=
  { fixtureRender with action := { fixtureRender.action with role := fun _ => some .speaker } }

private def wrongTime : Rendering String FixtureKey Time :=
  { fixtureRender with action := { fixtureRender.action with clock := fun _ => some .present } }

private def wrongKind : Rendering String FixtureKey Time :=
  { fixtureRender with kind := fun _ => some .report }

example :
    (readFixture (.directive, directiveWords)).bind
      (writeFrame 1 1 fixture wrongRoles) = none ∧
    (readFixture (.desire, desireWords)).bind
      (writeFrame 1 1 fixture wrongTime) = none ∧
    (readFixture (.directive, directiveWords)).bind
      (writeFrame 1 1 fixture wrongKind) = none ∧
    (readFixture (.desire, desireWords)).bind
      (writeFrame 1 2 fixture fixtureRender) = none ∧
    (readFixture (.report, messageWords)).bind
      (fun c => writeFixture { c with negative := true }) = none := by native_decide

private def flippedRender : Rendering String FixtureKey Time :=
  { fixtureRender with action := { fixtureRender.action with
      role := fun e => if e = "x" then some .listener else if e = "y" then some .speaker else none } }

example :
    (readFixture (.report, messageWords)).bind (writeFrame 1 1 flippedFixture flippedRender) =
      some (.report, ["а", "мит", "ло", "куа", "и", "тэ", "и", "ли", "ки", "лу", "эт"]) ∧
    (readFixture (.desire, negativeDesireWords)).bind (writeFrame 1 1 flippedFixture flippedRender) =
      some (.desire, ["и", "ли", "ми", "лэ", "ли", "ки", "лу"]) := by native_decide

/-- Inconsistent but individually valid inverse maps must not silently change
    the meaning when the same forward correspondence is still selected. -/
example :
    (readFixture (.report, messageWords)).bind (writeFrame 1 1 fixture flippedRender) = none ∧
    (readFixture (.desire, negativeDesireWords)).bind
      (writeFrame 1 1 fixture flippedRender) = none := by native_decide

private def fixturePeople : List Person := [.speaker, .listener]
private def fixtureTimes : List Time := [.past, .present, .future]
private def fixtureAction (person : Person) (time : Time) (negative : Bool) : SimpleAction :=
  ⟨person, negative, false, .neutral, ⟨"ки", by decide⟩, time, false, false, []⟩

private def allReportFixtures : List (FrameKind × List String) :=
  fixturePeople.flatMap fun source =>
  fixturePeople.flatMap fun recipient =>
  if source = recipient then [] else
    fixtureTimes.flatMap fun time =>
    fixturePeople.flatMap fun child =>
    fixtureTimes.flatMap fun childTime =>
    [false, true].flatMap fun inner =>
    [FrameKind.report, .directive].filterMap fun kind =>
    if kind = .directive ∧ (child ≠ recipient ∨ childTime = .past) then none else
      let speech : Reported.Speech :=
        ⟨source, recipient, time, if kind = .directive then .directive else .message,
          fixtureAction child childTime inner⟩
      some (kind, speech.render false)

private def allDesireFixtures : List (FrameKind × List String) :=
  fixturePeople.flatMap fun person =>
  fixtureTimes.flatMap fun time =>
  fixtureTimes.flatMap fun childTime =>
  [false, true].flatMap fun outer =>
  [false, true].map fun inner =>
    let clause : Clause := ⟨person, .desire, outer, .neutral, time, false,
      .action (.simple (fixtureAction person childTime inner))⟩
    (.desire, clause.render)

private def canonicalRoundTrip (input : FrameKind × List String) : Bool :=
  match readFixture input with
  | none => false
  | some claim => decide (writeFixture claim = some input)

/-- Enumerate independent explicit scopes, polarities and legal role
    combinations through both actual parsers; no mock parser is involved. -/
example :
    allReportFixtures.length = 96 ∧ allDesireFixtures.length = 72 ∧
    (allReportFixtures ++ allDesireFixtures).all canonicalRoundTrip = true := by native_decide


/-! ORIGIN-03d · one concrete desire fragment mapped to the existing
    world-indexed semantics. The fixture is a test of the boundary, not a
    definition of desire or a claim that every human formula can lower. -/

private def fixturePerson : List String → Option Person
  | ["x"] => some .speaker
  | ["y"] => some .listener
  | _ => none

private def fixtureWorldModel (m : WorldSemantics.Interpretation.{z}) :
    WorldModel String FixtureKey Time m.World where
  atom := fun atom =>
    if atom.relation.key == .action && atom.relation.arity == 1 &&
        atom.scope != .implicit then
      match fixturePerson atom.arguments with
      | none => none
      | some person =>
        let lexical := m.simplePredicate person ⟨"ки", by decide⟩ []
        some (m.time atom.scope (m.phase .neutral (m.aspect false false lexical)))
    else none
  frame := fun atom _ content =>
    if atom.relation.key == .frame .desire && atom.relation.arity == 1 &&
        atom.scope != .implicit then
      match fixturePerson atom.arguments with
      | none => none
      | some person => some (m.time atom.scope (m.phase .neutral (m.modal .desire person content)))
    else none

private def desireFixtureClaim (outerNegative childNegative : Bool) : FramedClaim String FixtureKey Time :=
  ⟨⟨⟨.frame .desire, 1⟩, ["y"], .present, rfl⟩,
    ⟨⟨⟨.action, 1⟩, ["y"], .future, rfl⟩, childNegative⟩, outerNegative⟩

private def desireFixtureWords (outerNegative childNegative : Bool) :=
  ["а"] ++ (if outerNegative then ["ли"] else []) ++ ["ми", "лэ"] ++
    (if childNegative then ["ли"] else []) ++ ["ки", "лу"]

private def desireFixtureClause (outerNegative childNegative : Bool) : Clause :=
  ⟨.listener, .desire, outerNegative, .neutral, .present, false,
    .action (.simple ⟨.listener, childNegative, false, .neutral,
      ⟨"ки", by decide⟩, .future, false, false, []⟩)⟩

/-- The actual parser and the origin reader agree on both negative scopes.
    For every original world interpretation (including arbitrary time, aspect,
    phase and desire operators), the resolved origin model recovers the
    complete world-indexed denotation of this typed desire clause. -/
theorem desire_fixture_preserves_intension (m : WorldSemantics.Interpretation.{z})
    (outerNegative childNegative : Bool)
    (lowered : readDesire 1 1 fixture (desireFixtureWords outerNegative childNegative) =
      some (desireFixtureClaim outerNegative childNegative))
    (parsed : Modality.parse (desireFixtureWords outerNegative childNegative) =
      some (desireFixtureClause outerNegative childNegative)) :
    (readDesire 1 1 fixture (desireFixtureWords outerNegative childNegative)).bind
      (fun c => c.intension (fixtureWorldModel m)) =
    (Modality.parse (desireFixtureWords outerNegative childNegative)).map
      (fun c => WorldSemantics.formulaMeaningAt m c.formula) := by
  rw [lowered, parsed]
  cases outerNegative <;> cases childNegative <;> rfl

example : ∀ a b : Bool, readDesire 1 1 fixture (desireFixtureWords a b) =
    some (desireFixtureClaim a b) := by
  intro a b
  cases a <;> cases b <;> native_decide

example : ∀ a b : Bool, Modality.parse (desireFixtureWords a b) =
    some (desireFixtureClause a b) := by
  intro a b
  cases a <;> cases b <;> native_decide

/-- Two arbitrary witness models agree on the child's truth at the selected
    world, but disagree on the frame. The existential operator is only a
    countermodel, not the truth condition of the human word ми. -/
private def desireWitness (always : Bool) : WorldSemantics.Interpretation where
  World := Bool
  noun := fun _ _ _ => False
  groupedAction := fun _ _ => False
  simplePredicate := fun _ _ _ world => always = true ∨ world = true
  aspect := fun _ _ p world => p world
  modal := fun _ _ p _ => ∃ world : Bool, p world
  phase := fun _ p world => p world
  time := fun _ p world => p world
  result := fun p world => p world

private def holdsAt {W : Type} (world : W) (p : Option (W → Prop)) : Prop :=
  ∃ q, p = some q ∧ q world

theorem actual_content_bit_is_insufficient :
    ((desireFixtureClaim false true).content.intension
      (fixtureWorldModel (desireWitness false))).isSome = true ∧
    ((desireFixtureClaim false true).content.intension
      (fixtureWorldModel (desireWitness true))).isSome = true ∧
    ¬ holdsAt true ((desireFixtureClaim false true).content.intension
      (fixtureWorldModel (desireWitness false))) ∧
    ¬ holdsAt true ((desireFixtureClaim false true).content.intension
      (fixtureWorldModel (desireWitness true))) ∧
    holdsAt true ((desireFixtureClaim false true).intension
      (fixtureWorldModel (desireWitness false))) ∧
    ¬ holdsAt true ((desireFixtureClaim false true).intension
      (fixtureWorldModel (desireWitness true))) := by
  simp [holdsAt, desireFixtureClaim, Claim.intension, FramedClaim.intension,
    fixtureWorldModel, fixturePerson, desireWitness]


/-! ORIGIN-03e · reported speech uses the existing Reported.Model, not
    the world-indexed modal evaluator. Its time operator is local to each
    world, and its force is an input to the speech relation. -/

private def fixtureForce : FixtureKey → Option Reported.Force
  | .frame .report => some .message
  | .frame .directive => some .directive
  | _ => none

private def reportWorldModel {W : Type} (m : Reported.Model W) :
    WorldModel String FixtureKey Time W where
  atom := fun atom => do
    guard (atom.relation.key == .action && atom.relation.arity == 1 &&
      atom.scope != .implicit)
    let person ← fixturePerson atom.arguments
    return fun world =>
      let ops := m.events.localModel world
      ops.time atom.scope (ops.phase .neutral
        (ops.aspect false false (ops.simplePredicate person ⟨"ки", by decide⟩ [])))
  frame := fun atom _ content => do
    guard (atom.relation.arity == 2 && atom.scope != .implicit)
    let force ← fixtureForce atom.relation.key
    let [source, recipient] := atom.arguments | none
    let src ← fixturePerson [source]
    let dst ← fixturePerson [recipient]
    return fun world =>
      (m.events.localModel world).time atom.scope (m.say world src dst force content)

private def reportFixtureClaim (force : Reported.Force) (negative : Bool) :
    FramedClaim String FixtureKey Time :=
  ⟨⟨⟨.frame (if force == .directive then .directive else .report), 2⟩,
      ["x", "y"], .past, rfl⟩,
    ⟨⟨⟨.action, 1⟩, ["y"], .future, rfl⟩, negative⟩, false⟩

private def reportFixtureSpeech (force : Reported.Force) (negative : Bool) : Reported.Speech :=
  ⟨.speaker, .listener, .past, force,
    ⟨.listener, negative, false, .neutral, ⟨"ки", by decide⟩, .future, false, false, []⟩⟩

private def reportFixtureWords (force : Reported.Force) (negative : Bool) : List String :=
  ["и", "мит", "ло", "куа", "а", "тэ", "а"] ++
    (if force == .directive then ["мо"] else []) ++
    (if negative then ["ли"] else []) ++ ["ки", "лу", "эт"]

/-- Conditional correspondence for the actual typed report. The same
    proof covers the shortened directive when it parses to the same speech. -/
theorem report_fixture_preserves_intension {W : Type} (m : Reported.Model W)
    (force : Reported.Force) (negative short : Bool) (words : List String)
    (lowered : readReport 1 1 fixture short words = some (reportFixtureClaim force negative))
    (parsed : Reported.parse short words = some (reportFixtureSpeech force negative)) :
    (readReport 1 1 fixture short words).bind (fun c => c.intension (reportWorldModel m)) =
      (Reported.parse short words).map (fun r world => r.meaning m world) := by
  rw [lowered, parsed]
  cases force <;> cases negative <;> rfl

example : ∀ (force : Reported.Force) (negative : Bool),
    readReport 1 1 fixture false (reportFixtureWords force negative) =
      some (reportFixtureClaim force negative) ∧
    Reported.parse false (reportFixtureWords force negative) =
      some (reportFixtureSpeech force negative) := by
  intro force negative
  cases force <;> cases negative <;> native_decide

example : ∀ negative : Bool,
    let full := reportFixtureWords .directive negative
    let short := Reported.compact true full
    short ≠ full ∧
      readReport 1 1 fixture true short = some (reportFixtureClaim .directive negative) ∧
      Reported.parse true short = some (reportFixtureSpeech .directive negative) := by
  intro negative
  cases negative <;> native_decide

private def reportWitness : Reported.Model Bool where
  events := {
    localModel := fun _ => {
      noun := fun _ _ => False
      groupedAction := fun _ => False
      simplePredicate := fun _ _ _ => False
      aspect := fun _ _ p => p
      modal := fun _ _ p => p
      phase := fun _ p => p
      time := fun _ p => p
      result := fun p => p }
    reports := fun _ _ _ _ _ => False }
  say := fun _ _ _ force _ => force = .message

/-- A model can know that a message was spoken without asserting its
    content. The same content can belong to a different speech force. -/
theorem report_does_not_assert_content :
    ¬ holdsAt false ((reportFixtureClaim .message false).content.intension
      (reportWorldModel reportWitness)) ∧
    holdsAt false ((reportFixtureClaim .message false).intension
      (reportWorldModel reportWitness)) ∧
    ¬ holdsAt false ((reportFixtureClaim .directive false).intension
      (reportWorldModel reportWitness)) := by
  simp [holdsAt, reportFixtureClaim, Claim.intension, FramedClaim.intension,
    reportWorldModel, fixturePerson, fixtureForce, reportWitness, guard]

private def unavailableReportModel : WorldModel String FixtureKey Time Bool where
  atom := fun _ => none
  frame := fun _ _ _ => none

private def observedMessage (frame : Atom String FixtureKey Time)
    (content : Claim String FixtureKey Time) : Option (Bool → Prop) :=
  if frame = (reportFixtureClaim .message false).frame ∧
      content = (reportFixtureClaim .message false).content then some (fun _ => True) else none

/-- Separate evidence about a speech event may be evaluated even when
    its propositional content cannot be interpreted. Another force or
    polarity is not licensed by the same observation. -/
theorem independent_message_evidence :
    (reportFixtureClaim .message false).content.intension unavailableReportModel = none ∧
    (reportFixtureClaim .message false).intension unavailableReportModel = none ∧
    (reportFixtureClaim .message false).observe unavailableReportModel observedMessage =
      some (fun _ => True) ∧
    (reportFixtureClaim .directive false).observe unavailableReportModel observedMessage = none ∧
    (reportFixtureClaim .message true).observe unavailableReportModel observedMessage = none := by
  simp [FramedClaim.observe, Claim.intension, FramedClaim.intension,
    unavailableReportModel, observedMessage, reportFixtureClaim]

end Laiu.OriginSpeech
