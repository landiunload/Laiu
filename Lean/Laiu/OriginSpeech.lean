import Laiu.OriginBridge
import Laiu.Reported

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

end Laiu.OriginSpeech
