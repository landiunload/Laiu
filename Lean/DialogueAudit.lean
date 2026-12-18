import Laiu

open Laiu Laiu.CompoundExperiment
open Laiu.Phonology

private def requireCheck (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def stock : Std.HashSet String := .ofList Morphology.reservedForms

private def wordCost (ws : List String) : Nat := (ws.map vowelBeats).sum

/-- Lexical screen only. A written comma marks the required vocative pause. -/
private def wordsOf (id cell : String) : IO (List String) := do
  if cell == "—" then return []
  requireCheck (cell.startsWith "`" && cell.endsWith "`") s!"{id}: bad quoting {cell}"
  let text := ((cell.drop 1).dropEnd 1).toString
  let mut words := []
  for sentence in text.toList.splitOnP (fun c => ['?', '.', '!'].contains c) do
    let s := (String.ofList sentence).trimAscii.toString
    if s.isEmpty then continue
    let parts := s.splitOn ","
    for (part, i) in parts.zipIdx do
      let ws := part.trimAscii.toString.splitOn " "
      for w in ws do
        requireCheck (stock.contains w) s!"{id}: unknown word {w}"
        if Morphology.affectionateForms.contains w then
          let some root := Morphology.readAffectionateAddress ws
            | throw (IO.userError s!"{id}: no pause after {w}")
          requireCheck (i == 0 && Morphology.affectionateForm root == w)
            s!"{id}: misplaced address {w}"
      requireCheck (unwantedResemblance ws).isNone s!"{id}: avoided sound in {part}"
      words := words ++ ws
  requireCheck (!words.isEmpty) s!"{id}: empty utterance"
  return words

/-- Full replies selected independently from the intended dialogue.
    For a negative question, a denial restores a positive statement. -/
private def targets : List (Nat × String) :=
  [(44, "и тим а"), (45, "и ли рэл а"), (51, "и нэм"), (52, "и ли нэм"),
   (53, "и нэм"), (55, "и рэл а"), (56, "а тим и"), (61, "и мэло а"),
   (63, "и ро а"), (64, "и ро ло а")]

open EmotionalReplies in
private def checkReply (id : String) (q r full : List String) : IO Unit := do
  let ask : Turn := ⟨1, 2, 0⟩
  let reply : Turn := ⟨2, 1, 0⟩
  let pending := [(ask, q)]
  let some heard := answerTurn pending reply r
    | throw (IO.userError s!"{id}: unsupported reply")
  requireCheck (heard == full && wordCost r < wordCost full) s!"{id}: bad expansion {heard}"
  let some (.simple action) := EmotionalContent.parse full
    | throw (IO.userError s!"{id}: unsupported target")
  requireCheck (compact? ⟨[q], true⟩ action == some r) s!"{id}: failed recompression"
  for stale in [ask, ⟨3, 1, 0⟩, ⟨2, 3, 0⟩, ⟨2, 1, 1⟩] do
    requireCheck (answerTurn pending stale r).isNone s!"{id}: stale turn"
  for openTurns in [[], pending ++ [(ask, ["нэм", "эм"])]] do
    requireCheck (answerTurn openTurns reply r).isNone s!"{id}: missing or competing question"

/-- Audit existing explicit action syntax, without licensing additional ellipsis. -/
private def explicitAction (body : List String) : Option Modality.SimpleAction := do
  let first :: rest := body.dropLast | none
  let subject ← Syntax.readPerson first
  let .simple action ← Modality.readAction subject rest | none
  if action.subject == subject && action.render == rest then some action else none

/-- Only an explicit subject, one bare transitive verb and a closed relative object. -/
private def relativeObject (body : List String) : Option (Syntax.Person × Voice.Verb × Actor) := do
  let first :: v :: rest := body.dropLast | none
  let subject ← Syntax.readPerson first
  let verb ← Voice.readVerb v
  let actor ← readFullName rest
  if actor.number != .singular || fullName actor != rest then none
  return (subject, verb, actor)

private def checkDialogues : IO Unit := do
  let file ← IO.FS.readFile "../Корпус/Сто разговоров.md"
  let mut rows := 0
  let mut complete := 0
  let mut supplied := 0
  let mut questions := []
  let mut uncovered := []
  let mut copular := []
  let mut timed := []
  let mut explicit := []
  let mut relatives := []
  let mut omitted := 0
  let mut nicknames := 0
  let mut checkedReplies := 0
  let mut total := 0
  let mut short := 0
  let mut seen := #[]
  for line in file.splitOn "\n" do
    if !line.startsWith "| " || line.startsWith "| № " || line.startsWith "| --- " then continue
    let ["", id, a, u, b, v, note, ""] :=
      (line.splitOn "|").map (fun c => c.trimAscii.toString)
      | throw (IO.userError s!"malformed dialogue {line}")
    rows := rows + 1
    requireCheck (id.length == 3 && id.toNat? == some rows && !a.isEmpty && !b.isEmpty &&
      !seen.contains (a, b)) s!"{id}: duplicate, incomplete or out of sequence"
    seen := seen.push (a, b)
    let q ← wordsOf id u
    let r ← wordsOf id v
    let both := !q.isEmpty && !r.isEmpty
    requireCheck (!note.isEmpty && (note == "—") == both) s!"{id}: unlabelled gap"
    if both then complete := complete + 1
    for ws in [q, r] do
      if !ws.isEmpty then supplied := supplied + 1
      nicknames := nicknames + (ws.filter Morphology.affectionateForms.contains).length
    let address := q.head?.any Morphology.affectionateForms.contains
    let body := if address then q.drop 1 else q
    if u.endsWith "?`" && !u.contains '.' && (!u.contains ',' || address) &&
        (body.getLast?.bind Particles.readQuestion).isSome then
      if let some reading := YesNoQuestions.parseAddressed (some .one) body then
        let reduced := YesNoQuestions.renderAddressed (some .one) reading
        requireCheck (reduced == body &&
          YesNoQuestions.parseAddressed (some .one) reading.render == some reading)
          s!"{id}: question changed after compression"
        if reading.render != body then
          requireCheck (reading.render == "а" :: body &&
            (YesNoQuestions.parseAddressed none body).isNone &&
            (YesNoQuestions.parseAddressed (some .group) body).isNone &&
            (YesNoQuestions.parseAddressed (some .polite) body).isNone)
            s!"{id}: restoration outside a conversation with one known listener"
          omitted := omitted + 1
        questions := rows :: questions
      else if let some reading := CopularQuestions.parse body then
        requireCheck (CopularQuestions.parse reading.render == some reading)
          s!"{id}: bad copular reading"
        copular := rows :: copular
      else if let some reading := TemporalAdverbs.parse body then
        for pos in [TemporalAdverbs.Position.initial, .final] do
          requireCheck (TemporalAdverbs.parse (TemporalAdverbs.render reading pos) == some reading)
            s!"{id}: time adverb changed meaning"
        timed := rows :: timed
      else if let some action := explicitAction body then
        if rows == 16 then
          requireCheck (action.verb.word == "ву" && action.time == .past && !action.continuing)
            "016: lost past tense"
        if rows == 93 then
          requireCheck (action.verb.word == "бис" && action.time == .implicit && action.continuing)
            "093: lost continuing aspect"
        explicit := rows :: explicit
      else if let some (person, verb, actor) := relativeObject body then
        requireCheck (person == .listener && (body.getLast? == some "эм") &&
          ((verb == .see && actor == ⟨"ну", .love, .singular⟩ && rows == 86) ||
           (verb == .know && actor == ⟨"там", .build, .singular⟩ && rows == 87)))
          s!"{id}: check relative roles"
        relatives := rows :: relatives
      else uncovered := rows :: uncovered
    if let some (_, target) := targets.find? (fun p => p.1 == rows) then
      let answer := target.splitOn " "
      checkReply id q r answer
      checkedReplies := checkedReplies + 1
      total := total + wordCost answer
      short := short + wordCost r
  IO.println s!"{rows} dialogues, {complete} complete, {supplied} translated turns"
  IO.println s!"{questions.length} question round trips, {omitted} omitted subjects, {nicknames} vocatives"
  IO.println s!"unsupported polar questions: {uncovered.reverse}"
  IO.println s!"copular {copular.reverse}, timed {timed.reverse}, action clauses {explicit.reverse}"
  IO.println s!"relative objects {relatives.reverse}"
  IO.println s!"{checkedReplies} contextual replies, {total} vs {short} vowel beats"
  requireCheck (rows == 100 && checkedReplies == targets.length && supplied >= 175 &&
    complete >= 81 && nicknames >= 7) "missing dialogue cases"
  let covered := [5,10,11,12,17,19,21,30,32,35,37,41,43,44,45,50,51,52,53,54,55,56,58,
    61,63,64,66,71,75,76,77,84,91,96]
  requireCheck (covered.all questions.contains) "lost question coverage"
  requireCheck ([2,14,73,79,95].all copular.contains && timed.contains 72)
    "lost copular or temporal reading"
  requireCheck ([16,93].all explicit.contains && [86,87].all relatives.contains)
    "lost action or relative reading"

/-- Enumerate every exact split with two or three existing words.
    Voice only covers a fragment. A lexical split is not a sentence. -/
private def splits (surface : String) : List (List String) := Id.run do
  let cs := surface.toList
  let mut hits := []
  for i in [1:cs.length] do
    let first := String.ofList (cs.take i)
    if !stock.contains first then continue
    let tail := cs.drop i
    let last := String.ofList tail
    if stock.contains last then hits := [first, last] :: hits
    for j in [1:tail.length] do
      let mid := String.ofList (tail.take j)
      let endWord := String.ofList (tail.drop j)
      if stock.contains mid && stock.contains endWord then
        hits := [first, mid, endWord] :: hits
  return hits

private def reducedStock : Std.HashSet String :=
  .ofList (Morphology.reservedForms.map withoutSoundLength)

private def checkOrder (report : String) (order : Order) : IO Unit := do
  let mut sounds : Std.HashSet String := {}
  let mut pairs := 0
  let mut triples := 0
  let mut clauses := 0
  let mut cost := 0
  for a in candidates do
    let w := encode order a
    requireCheck (decode order w == some a) s!"collision: {w}"
    requireCheck (!reducedStock.contains (withoutSoundLength w))
      s!"existing word after loss of length: {w}"
    requireCheck (hasSyllableShape w && fitsRepeatMarks w &&
      (unwantedResemblance [w]).isNone) s!"bad profile: {w}"
    requireCheck ((Morphology.readNounForm w).isNone &&
      (Morphology.readAffectionateAddress [w]).isNone) s!"leaked into canon: {w}"
    sounds := sounds.insert (withoutSoundLength w)
    cost := cost + vowelBeats w
    let alternatives := splits w
    if alternatives.any (·.length == 2) then pairs := pairs + 1
    if alternatives.any (·.length == 3) then triples := triples + 1
    if alternatives.any (fun ws => (Voice.parse ws).isSome) then clauses := clauses + 1
  IO.println s!"{repr order}: {sounds.size} sound forms, {pairs} pairs, {triples} triples, {clauses} Voice, {cost} beats"
  let label := match order with
    | .patientFirst => "имя + глагол + ур"
    | .verbFirst => "глагол + имя + ур"
    | .agentFirst => "глагол + ур + имя"
    | .linked c => s!"имя + {c} + глагол + ур"
  let row := s!"| {label} | {sounds.size} | {pairs} | {clauses} |"
  requireCheck (triples == candidates.length && report.contains row)
    s!"recheck the published table: {row}"
  if order == .patientFirst then
    requireCheck (clauses == candidates.length && pairs == candidates.length)
      "recheck the boundary counterexamples"
  if order == .linked 'э' then
    requireCheck (sounds.size == candidates.length && pairs == 0 && clauses == 0)
      "reassess the linker experiment"

private def checkTrialVerb (root : String) : IO Unit := do
  let family := verbFamily root
  let heard := family.map withoutSoundLength
  requireCheck (heard.eraseDups.length == family.length &&
    !heard.any reducedStock.contains)
    s!"family overlap: {root}"
  for w in family do
    requireCheck (hasSyllableShape w && fitsRepeatMarks w && (unwantedResemblance [w]).isNone &&
      !(splits w).any (·.length == 2)) s!"problematic derivation: {w}"
  let left := ["и", "а", "ила", "мо", "ли", "тэ", "ми"]
  let right := ["и", "а", "наа", "сии", "ло", "лу", "эм", "иру", "ир"]
  let contexts := left.map (· ++ root) ++ right.map (root ++ ·)
  let hits := (contexts.flatMap splits).filter (·.length == 2)
  IO.println s!"{root}: {family.length} forms, {contexts.length} boundaries, competing pairs {hits}"
  if root == "вэл" then requireCheck hits.isEmpty "recheck вэл"
  if root == "лум" then
    requireCheck (hits == [["лу", "ми"], ["лу", "ма"]]) "recheck лум"

def main : IO Unit := do
  checkDialogues
  requireCheck (candidates.length == 2 * actions.length * Morphology.nouns.length &&
    !candidates.isEmpty && candidates.all (fun a => readFullName (fullName a) == some a))
    "missing candidates or invalid relative phrase"
  for root in ["лум", "вэл"] do checkTrialVerb root
  IO.println s!"{candidates.length} compounds per layout"
  let report ← IO.FS.readFile "../Ревизия языка.md"
  for order in [.patientFirst, .verbFirst, .agentFirst] ++ Lexicon.vowels.map Order.linked do
    checkOrder report order
