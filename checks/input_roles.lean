import Laiu.Modality
import Laiu.Quantifiers

/-! Independent adapter for four closed statements in the learner's reference.
    No speaker is supplied. The passive and two-group readings are existing
    clauses. The unary and causative rules below compose smaller readers. -/
open Laiu Laiu.Quantifiers

private def flag (b : Bool) (w : String) := if b then w else ""
private def fields := String.intercalate "|"

private def participant (w : String) : Bool :=
  (Syntax.readPerson w).isSome || (Morphology.readNounForm w).isSome

private def passive (ws : List String) : Option String := do
  let c ← Voice.parse ws
  let .passive _ _ _ := c | none
  let r := c.reading
  let v := r.predicate
  guard (v.spatial.isNone && Voice.render c == ws && participant r.patient &&
    r.agent.all (fun a => participant a && Binding.independent a r.patient))
  return fields ["passive", r.patient, flag v.negative "ли", String.join v.phase.words,
    v.verb.word, String.join v.time.words, flag v.result "ка", r.agent.getD ""]

-- A participant may act as part of a group. Do not equate ам with мэви.
private def participates {α : Type} (m : Situation α) (v : Voice.Predicate)
    (actors : String) (person item : α) : Prop :=
  ∃ g, (∀ member, g member → m.domain actors member) ∧ g person ∧
    m.action {v with negative := false} g item

private def scopeClause (passive shared : Bool) (first second : String)
    (v : Voice.Predicate) : Clause :=
  let outer := Argument.quantified (if shared then .some else .participation .all) first false
  let inner := Argument.quantified (if shared then .participation .all else .some) second false
  ⟨passive, if passive then inner else outer, if passive then outer else inner,
    {v with negative := false}, false⟩

-- Exactly the two explanations shown for a positive mixed-quantifier reading.
theorem scopeClause_holds {α : Type} (m : Situation α) (p shared : Bool)
    (first second : String) (v : Voice.Predicate) :
    (scopeClause p shared first second v).holds m ↔
      let pair := fun x y => if p then participates m v second y x else participates m v first x y
      if shared then ∃ x, m.domain first x ∧ ∀ y, m.domain second y → pair x y
      else ∀ x, m.domain first x → ∃ y, m.domain second y ∧ pair x y := by
  cases p <;> cases shared <;> rfl

private def witness (ws : List String) : Option String := do
  let c ← Quantifiers.parse ws
  let .quantified q first _ := (if c.passive then c.patient else c.agent) | none
  let .quantified _ second _ := (if c.passive then c.agent else c.patient) | none
  let v := c.predicate
  let shared := q == .some
  guard (v.phase == .neutral && !v.result && v.spatial.isNone &&
    c == scopeClause c.passive shared first second v)
  let marked := !c.passive && ws == c.render true
  guard (ws == c.render marked)
  return fields ["witness", String.intercalate " " c.agent.words,
    String.intercalate " " c.patient.words, v.verb.word, String.join v.time.words,
    flag c.passive "сэ", if c.passive then "рэн" else flag marked "ас",
    if shared then "common" else "each"]

-- A predicate negation in a one-argument sentence is *inside* the quantifier.
private def unaryCoverage (q : Coverage) (outer inner : Bool) : Coverage :=
  let base := if !inner then q else match q with
    | .all => .none
    | .some => .notAll
    | .none => .all
    | .notAll => .some
  if outer then base.complement else base

theorem unaryCoverage_holds {α : Type} (members : Logic.Group α) (asleep : α → Prop)
    (q : Coverage) (outer inner : Bool) :
    (unaryCoverage q outer inner).holds members asleep ↔
      let p := q.holds members (fun x => if inner then ¬ asleep x else asleep x)
      if outer then ¬ p else p := by
  classical
  cases q <;> cases outer <;> cases inner <;>
    simp [unaryCoverage, Coverage.holds, Coverage.complement]

private def sleep (ws : List String) : Option String := do
  let read ← readArgument ws
  let .quantified q noun outer := read.argument | none
  let base : Coverage ← match q with
    | .participation .all => some .all
    | .some => some .some
    | .none => some .none
    | _ => none
  let (inner, "но" :: tail) := Syntax.takeNegation read.tail | none
  let (time, []) := Syntax.takeTime tail | none
  guard (ws == read.argument.words ++ (if inner then ["ли"] else []) ++ ["но"] ++ time.words)
  return fields ["sleep", flag outer "ли", q.word, noun, flag inner "ли", "но",
    String.join time.words, (unaryCoverage base outer inner).word]

-- The causative is not a flat object of мут (Arguments.readArguments rejects
-- that). Only the actor after мут controls the independent, typed action.
private structure Cause where
  initiator : Syntax.Person
  time : Syntax.Time
  act : Modality.SimpleAction

private def readCause (ws : List String) : Option Cause := do
  let who :: "мут" :: rest := ws | none
  let initiator ← Syntax.readPerson who
  let (time, actor :: body) := Syntax.takeTime rest | none
  let performer ← Syntax.readPerson actor
  let .simple a ← Modality.readAction performer body | none
  guard (Binding.independent who actor && performer == a.subject && a.render == body &&
    !a.negative && !a.again && !a.continuing && a.phase == .neutral)
  match a.verb.word, a.arguments with
  | "но", [] | "мит", [] | "ки", [] => pure ()
  | "кэ", [.object (.nominal ⟨[], _⟩) _] | "ву", [.object (.nominal ⟨[], _⟩) _] => pure ()
  | "ки", [.spatial .direction (.nominal ⟨[], place⟩)] =>
    guard (["там","тив","ти"].contains place.word)
  | _, _ => none
  return ⟨initiator, time, a⟩

-- This adapter does not assume that coercion entails success. Supply the
-- causal relation and the lexical interpretation separately.
private def causeMeaning (m : Modality.Interpretation)
    (trigger : Syntax.Person → Syntax.Time → Syntax.Person → Prop → Prop)
    (ws : List String) : Option Prop := do
  let c ← readCause ws
  return trigger c.initiator c.time c.act.subject (c.act.denotation m)

-- The agent of taking water is the listener, even inside the model's
-- lexical predicate. The speaker supplies the cause, never a recipient.
example (m : Modality.Interpretation)
    (trigger : Syntax.Person → Syntax.Time → Syntax.Person → Prop → Prop) :
    causeMeaning m trigger ["и","мут","а","кэ","ил"] =
      some (trigger .speaker .implicit .listener (m.time .implicit (m.phase .neutral
        (m.aspect false false (m.simplePredicate .listener ⟨"кэ", by decide⟩
          [.object (.nominal ⟨[], ⟨"ил", .singular⟩⟩) false]))))) := by
  rfl

private def cause (ws : List String) : Option String := do
  let c ← readCause ws
  let a := c.act
  return fields ["cause", c.initiator.word, String.join c.time.words, a.subject.word,
    a.verb.word, String.join a.time.words, flag a.result "ка",
    String.intercalate " " (a.arguments.flatMap Modality.Argument.words)]

private def reading (text : String) : Option String :=
  let raw := if text.endsWith "." then (text.dropEnd 1).toString else text
  let ws := Pronouns.normalize (raw.splitOn " ")
  passive ws <|> witness ws <|> sleep ws <|> cause ws

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((reading line.trimAscii.toString).getD "reject")
