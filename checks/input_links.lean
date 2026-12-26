import Laiu.ModalChoice
import Laiu.IfClause
import Laiu.ClauseLink

/-! Independent learner-fragment adapter. Return the roles with the words
    reconstructed from the parsed trees, including any shared subject.
    No active question, addressee or previous turn is supplied. -/
open Laiu Syntax Modality
private abbrev Words := List String

private def field (role : String) (ws : Words) := role ++ ":" ++ String.intercalate " " ws
private def stance : Attribution.Stance → List String
  | .plain => []
  | .possible => [field "possible" Attribution.Stance.possible.words]
  | .impossible => [field "impossible" Attribution.Stance.impossible.words]

private def report (ws : Words) : Option (List String) := do
  let c ← Attribution.parse ws
  guard (c.source.isSome || c.stance != .plain)
  guard (Attribution.render c == ws)
  let src := c.source.toList.map (fun p => field "source" ["мэн", p.word])
  return src ++ stance c.stance ++
    [field (if c.content.negative then "negative" else "event") (Syntax.render c.content)]

-- Both outcomes can still be open in the first utterance. This model
-- distinguishes "possible not" and "not possible" for a parsed movement.
private def allows (s : ModalChoice.Scene) (ws : Words) : Prop :=
  ∃ c, ModalChoice.report ws = some c ∧ ModalChoice.compatible c s

example (s : ModalChoice.Scene) (both : s.reports none .man .future = ⟨true,true⟩) :
    allows s ["эли","у","ли","ки","лу"] ∧ ¬ allows s ["ли","эли","у","ки","лу"] := by
  let walk : Syntax.Phrase := ⟨.man, false, .neutral, .go, .future, false, none⟩
  have a : ModalChoice.report ["эли","у","ли","ки","лу"] =
      some ⟨none,.possible,{ walk with negative := true }⟩ := by decide +revert
  have b : ModalChoice.report ["ли","эли","у","ки","лу"] =
      some ⟨none,.impossible,walk⟩ := by decide +revert
  simp [allows, a, b, walk, ModalChoice.compatible, ModalChoice.Options.allows, both]

private def full (a : SimpleAction) : Words := a.subject.word :: a.render

private def limited (a : SimpleAction) : Bool :=
  if a.again || a.continuing then false else
  match a.verb.word with
  | "ки" | "ру" | "роки" => (Syntax.parse (full a)).isSome
  | "но" => a.arguments.isEmpty
  | "нум" | "ву" | "сум" | "пи" | "та" =>
    match a.arguments with
    | [] => a.verb.word != "сум"
    | [.object (.nominal ⟨[], ⟨w,.singular⟩⟩) false] => Morphology.nouns.contains w
    | _ => false
  | _ => false

private def simple (s : EmotionalContent.Statement) : Option SimpleAction := do
  let .simple a := s | none
  guard (limited a)
  return a

private def action (ws : Words) := (EmotionalContent.parse ws).bind simple

private def condition (ws : Words) : Option (List String) := do
  let r ← IfClause.parse ws
  -- The parser itself checks IfClause.clear for a new seam after эли.
  guard (IfClause.render r false == ws || IfClause.render r true == ws)
  let a ← simple r.clauses.anchor
  let b ← simple r.clauses.main
  let label := if r.kind == .openCondition then "open" else "counterfactual"
  return [field label (r.kind.word :: full a)] ++ stance r.stance ++ [field "then" (full b)]

private def personalTime (ws : Words) : Option (List String) := do
  let p ← WhenClause.parse ws
  guard (WhenClause.render p false == ws || WhenClause.render p true == ws)
  let a ← simple p.anchor
  let b ← simple p.main
  return [field "when" ("луа" :: full a), field "main" (full b)]

-- The sky pattern of TimeAnswers, now as an explicit anchor. Do not invent
-- a question just to call recover, or treat a celestial noun as a person.
private def skyTime (ws : Words) : Option (List String) := do
  let "луа" :: rest := ws | none
  let [s :: "ри" :: body, main] := rest.splitOn "," | none
  let (t, [whereAt]) := takeTime body | none
  guard (["ар","ну"].contains s && ["боу","ниу"].contains whereAt)
  let b ← action main
  return [field "when" (["луа",s,"ри"] ++ t.words ++ [whereAt]), field "main" (full b)]

-- The written reference also uses риа without the optional pause.
-- Normalize the pause and the two people for ClauseLink's full form.
private def clearSubject (ws : Words) : Option Words := do
  let p :: rest := ws | none
  return (← readPerson p).clearWord :: rest

private def cause (ws : Words) : Option (List String) := do
  let [lhs, rhs] := ws.splitOn "риа" | none
  let left ← clearSubject (if lhs.getLast? == some "," then lhs.dropLast else lhs)
  let right ← clearSubject rhs
  let p ← ClauseLink.parse false (left ++ [",","риа"] ++ right)
  guard (p.link == .cause && limited p.first && limited p.second)
  return [field "main" (full p.first), field "cause" (p.link.word false :: full p.second)]

-- Direction of causation in the existing semantics is from second to first.
example {W : Type} (m : EmotionalContent.Model W) (rel : ClauseLink.Relations W) (w : W)
    (a b : SimpleAction) (h : ClauseLink.Pair.meaning m rel w ⟨a,.cause,b⟩) :
    rel.causes w b a := h.2.2

-- Experimental composition from two existing action readings. Only
-- the subject can cross каи. A purpose does not assert its realization.
private structure Purpose where
  main : SimpleAction
  aim : SimpleAction
  deriving DecidableEq

private def purpose (ws : Words) : Option Purpose := do
  let [left, right] := ws.splitOn "каи" | none
  let a ← action left
  let b ← action (← Pronouns.restoreSubject a.subject right)
  return ⟨a,b⟩

private def Purpose.meaning {W : Type} (p : Purpose) (m : EmotionalContent.Model W)
    (intends : W → SimpleAction → (W → Prop) → Prop) (w : W) : Prop :=
  p.main.meaning (m.localModel w) ∧ intends w p.main (fun v => p.aim.meaning (m.localModel v))

-- In the actual world the moon is hidden. In the intended world I see it.
-- I walk in both. The same parsed aim is false as a claim about actuality.
private def garden : EmotionalContent.Model Bool where
  localModel visible := {
    noun := fun _ _ => False
    groupedAction := fun _ => False
    simplePredicate := fun _ v _ => v.word = "ки" ∨ (v.word = "пи" ∧ visible = true)
    aspect := fun _ _ => id
    modal := fun _ _ => id
    phase := fun _ => id
    time := fun _ => id
    result := id }
  reports := fun _ _ _ _ _ => False

example : ∃ p, purpose ["и","ки","ин","тив","каи","пи","ну"] = some p ∧
    p.meaning garden (fun _ _ q => q true) false ∧ ¬ p.aim.meaning (garden.localModel false) := by
  let walk : SimpleAction :=
    ⟨.speaker,false,false,.neutral,⟨"ки",by decide⟩,.implicit,false,false,
      spatialArguments (some (.location,.garden))⟩
  let see : SimpleAction :=
    { walk with
      verb := ⟨"пи", by decide⟩
      arguments := [.object (.nominal ⟨[],⟨"ну",.singular⟩⟩) false] }
  refine ⟨⟨walk,see⟩, by decide +revert, ?_⟩
  simp [Purpose.meaning, ← SimpleAction.denotation_eq_meaning,
    SimpleAction.denotation, garden, walk, see]

private def reading (ws : Words) : Option (List String) := do
  match ws.headD "" with
  | "мэн" | "эли" | "ли" => report ws
  | "им" | "ним" => condition ws
  | "луа" => personalTime ws <|> skyTime ws
  | _ =>
    if ws.contains "риа" then cause ws else
      let p ← purpose ws
      return [field "main" (full p.main), field "goal" ("каи" :: full p.aim)]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let raw := line.trimAscii.toString
    let ws := if raw.isEmpty then [] else raw.splitOn " "
    if let "#seams" :: words := ws then
      IO.println (String.ofList (words.map fun w =>
        if IfClause.clear .possible [w] then '1' else '0'))
      continue
    let body := if ws.getLast? == some "." then ws.dropLast else ws
    IO.println (String.intercalate "|" ((reading (Pronouns.normalize body)).getD []))
