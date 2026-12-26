import Laiu

open Laiu Laiu.CompoundExperiment
open Laiu.Phonology

private def requireCheck (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def stock : Std.HashSet String := .ofList Morphology.reservedForms

private def wordCost (ws : List String) : Nat := (ws.map vowelBeats).sum

/-- Lexical screen only. A written comma marks the required vocative pause. -/
private def wordsOf (id cell : String) (trial : Bool) : IO (List String) := do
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
        requireCheck (stock.contains w || (trial && DialogueTrial.proposed.contains w))
          s!"{id}: unknown or unmarked word {w}"
        if Morphology.affectionateForms.contains w then
          let some root := Morphology.readAffectionateAddress ws
            | throw (IO.userError s!"{id}: no pause after {w}")
          requireCheck (i == 0 && Morphology.affectionateForm root == w)
            s!"{id}: misplaced address {w}"
      requireCheck (unwantedResemblance ws).isNone s!"{id}: avoided sound in {part}"
      words := words ++ ws
  requireCheck (!words.isEmpty) s!"{id}: empty utterance"
  return words

/-- wordsOf is a lexical screen. A single question or response must also
    occupy one whole turn, with the expected final boundary. -/
private def oneTurn (cell : String) (ws : List String) (mark : String) : Bool :=
  cell == "`" ++ String.intercalate " " ws ++ mark ++ "`"

#guard !oneTurn "`эмас эн ариам. а пи?`" ["эмас","эн","ариам","а","пи"] "?"
#guard !oneTurn "`во?`" ["во"] "."
#guard !oneTurn "`эмир мил эмир.`" ["эмир","мил","эмир"] "?"
#guard !oneTurn "`мо му ил куа и?`" ["мо","му","ил","куа","и"] "."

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

/-- Experimental licensing is per turn. An unmarked slot always uses the stock lexicon. -/
private def trialsA := [7,9,18,29,38,47,59,68,78,89,94,97,98,100]
private def trialsB := [2,13,28,59,68,94,100]

open DialogueTrial in
private def checkScene (i : Nat) (q r : List String) : IO Unit := do
  let guardScene := fun ok => requireCheck ok s!"{i}: changed scene roles or content"
  match i with
  | 2 => guardScene (r.take 3 == ["ли","и","ри"] && readRoles (r.drop 3) == some [(.beside,"или")])
  | 9 | 59 | 89 =>
    let some a := parseAsk (some .one) q | throw (IO.userError s!"{i}: contact question")
    let wanted : Action := match i with
      | 9 => ⟨.listener, .waitFor, true, .speaker⟩
      | 59 => ⟨.speaker, .hug, false, .listener⟩
      | _ => ⟨.listener, .help, true, .speaker⟩
    guardScene (a == wanted && parseAsk none (ask false a) == some a &&
      (i == 59 || ((parseAsk (some .polite) q).isNone && (parseAsk (some .group) q).isNone)))
    if i == 59 then guardScene (r == ["ла", "малэ"])
    if i == 89 then guardScene (r == ["ла","эмас","и","тил","ко"])
  | 13 => guardScene (choices r == some ("пар","нар") &&
      SelectionTrial.offer q r == some ⟨.water,"пар","нар"⟩)
  | 18 =>
    guardScene (q == ["а","ри",trialAdjective,"эм"] && r.take 3 == ["ла","и","ми"] &&
      Syntax.parse (["и"] ++ (r.drop 3).dropLast) ==
        some ⟨.speaker,false,.neutral,.move,.implicit,false,some (.direction,.house)⟩ &&
      Possessives.parse (r.drop 6) == some .speaker)
  | 28 => guardScene (readRoles r == some [(.behind,"тив")])
  | 29 => guardScene (q.take 3 == ["и","тал","ки"] && q.getLast? == some "эм" &&
      readRoles (q.drop 3).dropLast == some [(.companion,"а")])
  | 38 =>
    let s : QuestionContextReview.Scene := ⟨⟨1,2,0⟩,0⟩
    let field : SelectionTrial.Indication := ⟨s.reverse,"ари",[7,8],.far,[8]⟩
    guardScene (selectFrom q == some ("ари",.listener,.see) &&
      SelectionTrial.resolve (.one s q) s.reverse field r == some ⟨s,.listener,.see,8⟩ &&
      (SelectionTrial.resolve (.one s q) s.reverse {field with targets := [7,8]} r).isNone)
  | 47 => guardScene (repeatRequest q == some .near)
  | 68 =>
    guardScene (q.head?.bind readDay == some .tomorrow &&
      Syntax.parse q.tail.dropLast == some ⟨.listener,false,.neutral,.returnTo,.implicit,false,none⟩ &&
      q.getLast? == some "эм" && r.head? == some "ли" && r.tail.head?.bind readDay == some .today &&
      r.drop 2 == ["нуу"])
  | 78 => guardScene (askPair q == some .love && PairReplyTrial.matchReply q r == some .love)
  | 80 => guardScene (placeQuestion q == some (.listener, .man, .neutral))
  | 90 =>
    let some a := explicitAction q | throw (IO.userError "090: no shared action")
    guardScene (a.subject == .inclusive && a.verb.word == "ко" && a.time == .future &&
      a.result && !a.negative && a.arguments.isEmpty && q.getLast? == some "эм")
  | 94 => guardScene (q.take 3 == ["мо","мит","мэра"] &&
      readRoles (q.drop 3) == some [(.recipient,"и")] &&
      r.getLast? == some "эм" && readRoles r.dropLast == some [(.topic,"ну")])
  | 97 => guardScene (q.head? == some "мо" &&
      readAction .listener q.tail == some ⟨.listener,.hug,false,.speaker⟩)
  | 98 => guardScene (q.take 2 == ["мо","ри"] &&
      readRoles (q.drop 2) == some [(.companion,"и"),(.until,"пур")])
  | 100 =>
    let some w := readWish q.tail | throw (IO.userError "100: missing wish")
    let first : EmotionalReplies.Turn := ⟨1,2,0⟩
    let second : EmotionalReplies.Turn := ⟨2,1,0⟩
    let prior := [(first,w)]
    guardScene (q.head? == some (Morphology.affectionateForm "ар") && w == ⟨"ал","мэми"⟩ &&
      w.words == q.tail && echo prior second r == some (w,1) && (echo [] second r).isNone &&
      (echo prior first r).isNone && (echo (prior ++ prior) second r).isNone &&
      (echo prior ⟨2,1,1⟩ r).isNone)
  | 7 => guardScene (alreadyHere q == some (.listener, "тоу", .neutral))
  | _ => pure ()

private def questionTurn : EmotionalReplies.Turn := ⟨7, 9, 1⟩
private def replyTurn : EmotionalReplies.Turn := ⟨9, 7, 1⟩

open WarmTurns in
private def expandWarm (source short : Words) (cell : String) : IO Words := do
  let past := [(questionTurn,source)]
  if short == ["на","и"] then
    let some full := also past replyTurn short | throw (IO.userError s!"no shared feeling: {source}")
    return full
  if let answer :: follow := short then
    if follow == prompt then
      requireCheck (cell == "`" ++ answer ++ ". на эм?`") "missing pause or question marker"
      let some result := askBack past replyTurn [answer] follow
        | throw (IO.userError s!"no exchange: {source}")
      requireCheck (compact past replyTurn [answer] result == some prompt)
        s!"no gain over the ordinary short question: {source}"
      return answer :: result.follow.render
  let some full := objectReply past replyTurn short
    | throw (IO.userError s!"cannot recover object answer: {source}")
  return full

private def checkWarmExamples : IO Unit := do
  let doc ← IO.FS.readFile "../Чувства и короткая речь.md"
  let [_, part] := doc.splitOn "### Три способа убрать повтор"
    | throw (IO.userError "missing warm dialogue section")
  let mut count := 0
  let mut before := 0
  let mut after := 0
  let mut examples := []
  for line in (part.splitOn "\n").takeWhile (fun l => !l.startsWith "#") do
    if !line.startsWith "| `" then continue
    let ["", source, full, short, _, ""] := (line.splitOn "|").map (·.trimAscii.toString)
      | throw (IO.userError "bad warm dialogue example")
    let question ← wordsOf "warm" source false
    let expected ← wordsOf "warm" full false
    let reply ← wordsOf "warm" short false
    let result ← expandWarm question reply short
    requireCheck (result == expected && wordCost reply < wordCost expected &&
      !examples.contains question) s!"changed or repeated example: {line}"
    examples := question :: examples
    count := count + 1
    before := before + wordCost expected
    after := after + wordCost reply
  requireCheck (count == 9) "missing warm dialogue example"
  let [_, group] := doc.splitOn "### Я тоже, мы тоже"
    | throw (IO.userError "missing number contrasts")
  let mut replies := []
  for line in (group.splitOn "\n").takeWhile (fun l => !l.startsWith "#") do
    if !line.startsWith "| `" then continue
    let ["", short, full, _, ""] := (line.splitOn "|").map (·.trimAscii.toString)
      | throw (IO.userError "bad group dialogue example")
    let reply ← wordsOf "group" short false
    let expected ← wordsOf "group" full false
    let pending := [(questionTurn, ["и","мэло","лу","там"])]
    requireCheck (WarmTurns.also pending replyTurn reply == some expected &&
      wordCost reply < wordCost expected) s!"lost speaker group: {line}"
    replies := replies ++ [reply]
  requireCheck (replies == TurnReplies.experiencers.map (AdditionReplies.short .actor))
    "missing, repeated or reordered speaker group"
  IO.println s!"{count} warm examples, {before} vs {after} beats in replies"

open WarmTurns in
private def checkOwnerLoss (nouns : List String) (report : String) : IO Unit := do
  let mut losses := []
  for form in OwnerSpeech.forms do
    let mut vowels := 0
    let mut consonants := 0
    for noun in nouns do
      let some v := OwnerSpeech.risks noun form .vowel | throw (IO.userError s!"bad owner: {form}")
      let some c := OwnerSpeech.risks noun form .consonant | throw (IO.userError s!"bad owner: {form}")
      if !v.isEmpty then vowels := vowels + 1
      if !c.isEmpty then consonants := consonants + 1
    losses := losses ++ [(form,vowels,consonants)]
  requireCheck (losses == [([],0,0), (["сули"],0,0), (["сула"],0,0),
    (["сулила"],468,0), (["си","и"],33,36), (["си","а"],468,0), (["си","ила"],0,468)])
    s!"recheck possessor after deletion: {losses}"
  let [_, part] := report.splitOn "#### Если пропал один звук"
    | throw (IO.userError "missing owner loss section")
  let rows := ((part.splitOn "\n").takeWhile (!·.startsWith "#")).filter (·.startsWith "| ")
  let expectedRows := losses.map fun (form,v,c) =>
    let label := if form.isEmpty then "Без владельца" else "`" ++ String.intercalate " " form ++ "`"
    s!"| {label} | {v} | {c} |"
  requireCheck ((rows.drop 2).map (·.trimAscii.toString) == expectedRows)
    "stale table of possessor losses"
  for noun in nouns do
    for mode in [OwnerSpeech.Loss.vowel, .consonant, .either] do
      for p in OwnerSpeech.owners do
        let actual := OwnerSpeech.suggest noun p mode
        if p == .inclusive && mode == .either then
          requireCheck actual.isNone s!"no single form covers both losses: {noun}"
          continue
        let some choice := actual | throw (IO.userError s!"missing owner choice: {noun}")
        let expected := if p == .inclusive && mode == .vowel then
            Possessives.renderFull p else Possessives.renderShort p
        let question := [(questionTurn, ["эмас","а","мэло"])]
        requireCheck (choice == expected && Possessives.parse choice == some p &&
          objectReply question replyTurn (noun :: choice) == some (["и","мэло",noun] ++ choice))
          s!"changed owner in answer: {noun} {choice}"
  IO.println s!"{nouns.length} nouns: deletion before a second collapse, same noun, seven endings"

open WarmTurns in
private def checkHeardAnswers (report : String) : IO Unit := do
  let mut profiles : Std.HashMap String Words := {}
  let nouns := Morphology.reservedForms.eraseDups.filter (fun s => (Morphology.readNounForm s).isSome)
  let place := [(questionTurn, ["эмас","а","мэло"])]
  checkOwnerLoss nouns report
  for noun in nouns do
    for owner in OwnerSpeech.forms do
      let reply := noun :: owner
      let some full := objectReply place replyTurn reply
        | throw (IO.userError s!"unreadable noun answer: {reply}")
      requireCheck (full == ["и","мэло"] ++ reply) s!"lost owner: {reply}"
      let key := withoutSoundLength (String.join reply)
      if let some prev := profiles[key]? then
        throw (IO.userError s!"lost boundary or length: {prev} / {reply}")
      profiles := profiles.insert key reply
  requireCheck (nouns.length == 468 && profiles.size == 3276) "recheck the noun inventory"
  for p in TurnReplies.experiencers do
    let token := AdditionReplies.short .actor p
    requireCheck (!profiles.contains (TurnReplies.heardActor p) &&
      AdditionReplies.clearInSpeech token) s!"unclear echo: {token}"
  let mut count := 0
  for verb in ["тим","ро","мэло","рэл","нэм"] do
    for noun in Morphology.nouns do
      for time in [[], ["ло"], ["лу"]] do
        let body := [verb] ++ time ++ [noun]
        let statement := "и" :: body
        for p in TurnReplies.experiencers do
          let reply := AdditionReplies.short .actor p
          let expected := "на" :: p.clearWord :: body
          let some parsed := YesNoQuestions.readPredicate expected.tail
            | throw (IO.userError s!"unsupported expansion: {expected}")
          requireCheck (also [(questionTurn,statement)] replyTurn reply == some expected &&
            TurnReplies.expand [statement] reply == some expected &&
            TurnReplies.compact [statement] parsed == some reply && beats reply < beats expected)
            s!"lost person, time or object: {statement}, {reply}"
          count := count + 1
  for s in ["и нэм","и мэу","и ро тив"] do
    for w in ["ии","ила","а","эм","и мэ","на и"] do
      let bad := "на" :: w.splitOn " "
      requireCheck (also [(questionTurn,s.splitOn " ")] replyTurn bad).isNone s!"overreach: {bad}"
  for p in TurnReplies.experiencers do
    for s in ["и мил а","и мэло а","и мэло и","и мэу тэ а роки лу эт","и ли нэм","и нэм эм"] do
      let token := AdditionReplies.short .actor p
      requireCheck (also [(questionTurn,s.splitOn " ")] replyTurn token).isNone
        s!"unsafe echo {s} / {token}"
  IO.println s!"{count} shared feelings, {profiles.size} distinct object answers without spaces or length"

open WarmTurns in
private def checkContexts : IO Unit := do
  let first := questionTurn
  let now := replyTurn
  let mut total := 0
  for verb in ["тим","ро","мэло","рэл","нэм","мил","пи","би","бис"] do
    for time in [[], ["ло"], ["лу"]] do
      for obj in ["и","ну","там"] do
        let question := [verb] ++ time ++ [obj, "эм"]
        let past := [(first, question)]
        let target := if obj == "и" then "а" else obj
        for answer in ["ла", "ли"] do
          let some read := askBack past now [answer] prompt
            | throw (IO.userError s!"unsupported warm test: {question}")
          let negative := if answer == "ли" then ["ли"] else []
          let fullAnswer := ["и"] ++ negative ++ [verb] ++ time ++ [target]
          let some original := YesNoQuestions.parse ("а" :: question)
            | throw (IO.userError s!"missing full question: {question}")
          requireCheck (read.follow == original && read.answer == fullAnswer &&
            compact past now [answer] read == some prompt &&
            (compact past now [answer] { read with answer := [] }).isNone)
            s!"reversal, tense, object or polarity: {question}, {answer}, {read.answer}"
          for wrong in [first, ⟨9,7,2⟩, ⟨9,8,1⟩, ⟨8,7,1⟩] do
            requireCheck (askBack past wrong [answer] prompt).isNone "stale exchange"
          requireCheck ((askBack [] now [answer] prompt).isNone &&
            (askBack (past ++ [(first,["неизвестно"])]) now [answer] prompt).isNone)
            "missing or competing source"
          total := total + 1
  for s in ["ли нэм эм","тим и лам","мил ну лим","и тим а эм","мэло у эм",
            "рэл и","а мэу тэ и роки лу эт эм","аа мил ну эм","мэло и эла тим и эм"] do
    requireCheck (askBack [(first,s.splitOn " ")] now ["ла"] prompt).isNone s!"overreach: {s}"
  for s in ["и мил а","и мэло а","и мэло и","и мэу тэ а роки лу эт","и ли нэм"] do
    requireCheck (also [(first,s.splitOn " ")] now ["на","и"]).isNone s!"shifted participant: {s}"
  let pending := [(first,["нэм","эм"])]
  let some equalCost := askBack pending now ["ла"] prompt | throw (IO.userError "bare fear")
  requireCheck (compact pending now ["ла"] equalCost).isNone "equal cost must keep the original"
  let memory := [(first,["эмас","а","ро"])]
  for bad in [["мон","сули","сула"],["вимун"],["мон","си"],["и"]] do
    requireCheck (objectReply memory now bad).isNone s!"invalid object {bad}"
  let mut objects := 0
  for verb in ["тим","ро","мэло","рэл","нэм"] do
    let past := [(first,["эмас","а",verb])]
    for noun in Morphology.nouns do
      let statement := ["и",verb,noun]
      let spoken := [(first,statement)]
      requireCheck (also spoken now ["на","и"] == some ("на" :: statement) &&
        (also (spoken ++ spoken) now ["на","и"]).isNone) s!"shared feeling: {statement}"
      for owner in [[], ["сули"], ["сула"], ["сулила"], ["си","и"], ["си","а"], ["си","ила"]] do
        let short := noun :: owner
        requireCheck (objectReply past now short == some (statement ++ owner) &&
          (objectReply (past ++ past) now short).isNone &&
          (objectReply past first short).isNone) s!"lost referent: {verb}, {short}"
        objects := objects + 1
  IO.println s!"{total} exchanges, {objects} object answers with context controls"

/-- Recover a proposed omission without looking at the row number. Afterwards
    compare the result to the intended scene, including the inner subject. -/
private def additionalPolar : List (Nat × String) :=
  [(2,"а ри ин там эм"), (16,"а ву ло эм"), (18,"а ри вэн эм"),
   (68,"тумлу а роки эм"), (72,"лэлэ а ки эм"), (80,"а та тэ эмбо у ри эт эм"),
   (86,"а пи ир тэ тэр мил ну эт эм"), (87,"а та ир тэ тэр ко там эт эм"), (93,"а бис бис эм")]

private def checkOmission (trial : Bool) (q : List String) (reading : Conversation.Reading) : IO Unit := do
  let full := reading.render
  requireCheck (Conversation.explicit trial full == some reading &&
    Conversation.compact trial (some .one) full == some q &&
    Conversation.options trial q == [reading] && reading.subject == "а" &&
    q.length + 1 == full.length && wordCost q + 1 == wordCost full)
    s!"incomplete or ambiguous addressee recovery: {q}"
  for ctx in [none, some Directives.Addressee.group, some .polite] do
    requireCheck ((Conversation.restore trial ctx q).isNone &&
      (Conversation.compact trial ctx full).isNone) s!"unlicensed addressee: {q}"
  if trial then
    requireCheck (Conversation.restore false (some .one) q).isNone s!"trial leak: {q}"

private def openTurns := [3,4,23,36,85]

private def checkOpenTurn (i : Nat) (q r : List String) : IO (List String × List String) := do
  let past := [(questionTurn, q)]
  requireCheck (r.length == 1) s!"{i}: expected a one-word answer"
  for stale in [[],past ++ [(questionTurn,["?"])],[(⟨7,9,2⟩,q)],[(replyTurn,q)]] do
    requireCheck ((Conversation.route stale replyTurn r).isNone &&
      (Conversation.who stale replyTurn r).isNone) s!"{i}: stale answer"
  if [36,85].contains i then
    let some answer := Conversation.who past replyTurn r
      | throw (IO.userError s!"{i}: answer has no agent")
    let obj := if i == 36 then "ариам" else "ну"
    requireCheck (answer == Conversation.fillActor .speaker .love obj &&
      q == ["эмир","мил",obj] && r == ["и"]) s!"{i}: wrong object or experiencer"
    return (q,answer.render)
  let some answer := Conversation.route past replyTurn r
    | throw (IO.userError s!"{i}: no route")
  let expected := match i with
    | 3 => ["и","ки","куа","там"]
    | 4 => ["и","ки","эн","тив"]
    | _ => ["ила","ки","лу","куа","или"]
  let explicitQ := OpenQuestions.restore (some .one) q
  requireCheck (answer.render == expected && Conversation.route [(questionTurn,explicitQ)] replyTurn r ==
    some answer) s!"{i}: lost place, role or time"
  if i != 23 then
    let some context := SpatialAnswers.readQuestion q (some .one)
      | throw (IO.userError s!"{i}: ordinary spatial reading missing")
    requireCheck (SpatialAnswers.compactQuestion (some .one) explicitQ == q &&
        SpatialAnswers.recover (some context) r == some expected &&
        (SpatialAnswers.readQuestion q none).isNone &&
        SpatialAnswers.compact (some context) expected == r) s!"{i}: spatial readers disagree"
  return (if i == 4 then explicitQ else q, [answer.relation.word,answer.place])

private def written (ws : List String) := (ws.map String.length).sum

private def russian (text : String) : Nat × Nat × Nat := Id.run do
  let isLetter := fun c => ('а' ≤ c && c ≤ 'я') || c == 'ё' || ('А' ≤ c && c ≤ 'Я') || c == 'Ё'
  let words := (text.toList.splitOnP (!isLetter ·)).filter (!·.isEmpty)
  let letters := words.flatten
  let vowels := letters.filter fun c => "аеиоуыэюяёАЕИОУЫЭЮЯЁ".toList.contains c
  return (words.length, letters.length, vowels.length)

private def compareDialogues (rows : List (List String × List String × String)) (report : String) : IO Unit := do
  let mut count := 0
  let mut full := (0,0,0)
  let mut compact := (0,0,0)
  let mut all := (0,0,0)
  let mut ru := (0,0,0)
  let mut less := (0,0,0)
  let add := fun (a b : Nat × Nat × Nat) => (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)
  for (old,now,text) in rows do
    let reference := russian text
    let cost := (now.length, written now, wordCost now)
    all := add all cost
    ru := add ru reference
    less := add less ((decide (cost.1 < reference.1)).toNat,
      (decide (cost.2.1 < reference.2.1)).toNat, (decide (cost.2.2 < reference.2.2)).toNat)
    if old != now then
      count := count + 1
      full := add full (old.length, written old, wordCost old)
      compact := add compact cost
  requireCheck (count == additionalPolar.length + openTurns.length) "missing measured scene"
  IO.println s!"{count} dialogues: {full} vs {compact}, all {all}, Russian {ru}, shorter {less}"
  for (label,t) in [("С развёрнутыми репликами",full),("С короткими репликами",compact),
      ("Laiu",all),("Русский",ru),("Сценки, где Laiu короче",less)] do
    requireCheck (report.contains s!"| {label} | {t.1} | {t.2.1} | {t.2.2} |")
      s!"outdated dialogue metrics: {label} {t}"

open Conversation in
private def checkConversationModel : IO Unit := do
  let mut polar := 0
  let mut routes := 0
  let mut actors := 0
  for (row, sentence) in additionalPolar do
    let trial := trialsA.contains row
    let body := (sentence.splitOn " ").dropLast
    for marker in ["эм","лам","лим"] do
      let long := body ++ [marker]
      let some result := Conversation.compact trial (some .one) long
        | throw (IO.userError s!"not compact: {long}")
      let some parsed := restore trial (some .one) result
        | throw (IO.userError s!"not restored: {result}")
      requireCheck (parsed.render == long && result.getLast? == some marker)
        s!"lost question bias: {long}"
      checkOmission trial result parsed
      for wrong in [result.dropLast, result ++ [marker],long] do
        requireCheck (restore trial (some .one) wrong).isNone s!"extra addressee: {wrong}"
      polar := polar + 1
  for s in ["а ву ло эм","ила ву ло эм","амэ ри ин там эм","авэ ри ин там эм",
            "пи ир тэ мил ну эт эм","пи ир тэ тэр мил ну эм","та тэ эмбо ри эт эм",
            "та тэ эмбо у ри эм","лэлэ ки ло эм","тумлу роки ло эм","ми ми эм",
            "ри эм эм","ри ин там","ки эм","тим и эм","ро мон сули эм"] do
    requireCheck (restore true (some .one) (s.splitOn " ")).isNone s!"unsafe recovery: {s}"
  for person in Syntax.Person.all do
    for v in actions do
      for n in Morphology.nouns do
        let question := ["эмир",v.word,n]
        let reply := [person.clearWord]
        let expected := fillActor person v n
        requireCheck (who [(questionTurn,question)] replyTurn reply == some expected &&
            expected.render == [person.word,v.word,n]) s!"lost question slot: {question} {reply}"
        actors := actors + 1
  for q in ["эмир мил эмир","эмир мил а","эмир мил и","эмир мил","эмир ли мил ну",
            "эмир мил ну эм","эмас мил ну","эмир тэ мил ну эт"] do
    requireCheck (who [(questionTurn,q.splitOn " ")] replyTurn ["и"]).isNone s!"unfilled gap: {q}"
  for reply in [[], ["ии"],["и","а"],["ла"]] do
    requireCheck (who [(questionTurn,["эмир","мил","ну"])] replyTurn reply).isNone
      s!"indistinct actor: {reply}"
  for (word,rel) in [("эмкуа",Syntax.Relation.direction),("эмэн",.source)] do
    for v in [Syntax.Travel.go,.move,.returnTo] do
      for time in [Syntax.Time.implicit,.past,.present,.future] do
        for phase in [Syntax.Phase.neutral,.starts,.stops] do
          for p in [Syntax.Person.listener,.inclusive] do
            let clause : Syntax.Phrase := ⟨p,false,phase,v,time,false,none⟩
            let asked := word :: Syntax.render clause
            let short := if p == .listener then word :: asked.drop 2 else asked
            let agent := if p == .listener then Syntax.Person.speaker else .inclusive
            let target := {clause with person := agent}
            for place in ["там","тив","ти","или","сок"] do
              let wanted : Route := ⟨target,rel,place⟩
              for q in [asked,short].eraseDups do
                requireCheck (route [(questionTurn,q)] replyTurn [place] == some wanted)
                  s!"lost movement: {q}, {place}"
              routes := routes + 1
  for q in ["эмкуа ии ки","эмкуа инэ ки","эмкуа аа ки","эмкуа и ки",
            "эмкуа ми ки","эмкуа ки ин тив","эмэн ли ки","эмкуа му ил","эмбо ки"] do
    requireCheck (route [(questionTurn,q.splitOn " ")] replyTurn ["тив"]).isNone
      s!"unresolved or competing place slot: {q}"
  for r in [[],["эн","тив"],["сули"],["ил"],["ир"],["ну"]] do
    requireCheck (route [(questionTurn,["эмкуа","ки"])] replyTurn r).isNone s!"invalid target: {r}"
  IO.println s!"{polar} polar, {routes} routes, {actors} agent answers"

private def checkDialogues (report : String) : IO Unit := do
  let file ← IO.FS.readFile "../Корпус/Сто разговоров.md"
  let mut modalLong := []
  let mut modalBrief := []
  let mut comparisons := []
  let mut rows := 0
  let mut complete := 0
  let mut supplied := 0
  let mut questions := []
  let mut uncovered := []
  let mut details := []
  let mut sceneChecked := []
  let mut copular := []
  let mut timed := []
  let mut explicit := []
  let mut relatives := []
  let mut omitted := 0
  let mut recovered := []
  let mut contacts := []
  let mut nicknames := 0
  let mut trialTurns := 0
  let mut trialRows := 0
  let mut checkedReplies := 0
  let mut total := 0
  let mut short := 0
  let mut seen := #[]
  let mut words := 0
  let mut beats := 0
  let mut savedWords := 0
  let mut savedBeats := 0
  for line in file.splitOn "\n" do
    if !line.startsWith "| " || line.startsWith "| № " || line.startsWith "| --- " then continue
    let ["", id, a, u, b, v, note, ""] :=
      (line.splitOn "|").map (fun c => c.trimAscii.toString)
      | throw (IO.userError s!"malformed dialogue {line}")
    rows := rows + 1
    requireCheck (id.length == 3 && id.toNat? == some rows && !a.isEmpty && !b.isEmpty &&
      !seen.contains (a, b)) s!"{id}: duplicate, incomplete or out of sequence"
    seen := seen.push (a, b)
    let trialA := trialsA.contains rows
    let warmReply := [5,35,62].contains rows
    let trialB := trialsB.contains rows || warmReply
    if trialA || trialB then trialRows := trialRows + 1
    trialTurns := trialTurns + trialA.toNat + trialB.toNat
    let flag := if trialA then (if trialB then "АБ" else "А") else "Б"
    requireCheck (if trialA || trialB then note.startsWith s!"Проба {flag} · "
                  else !note.startsWith "Проба") s!"{id}: wrong trial scope"
    let q ← wordsOf id u trialA
    let r ← wordsOf id v (trialsB.contains rows)
    if rows == 11 || rows == 19 then
      let old : EmotionalReplies.Turn := ⟨1,2,3⟩
      let now : EmotionalReplies.Turn := ⟨2,1,3⟩
      let offer := q.drop (if rows == 19 then 1 else 0)
      let full := if rows == 11 then [["и","ми","ил"],["малу"]] else [["малу"],["и","ли","ми","ил"]]
      let brief := if rows == 11 then [["ла"],["малу"]] else [["малу"],["ли"]]
      let shown := if rows == 11 then brief else full
      requireCheck (u == (if rows == 11 then "`ми ил эм?`" else "`арилун, ми ил эм?`") &&
        v == "`" ++ String.intercalate ", " (shown.map (String.intercalate " ")) ++ ".`" &&
        ModalReplies.Thanks.shorten [(old,[offer])] now false full == some brief &&
        ModalReplies.Thanks.restore [(old,offer)] now false brief == some full)
        s!"{id}: lost pause, gratitude or polarity"
    words := words + q.length + r.length
    beats := beats + wordCost q + wordCost r
    if warmReply then
      let restored ← expandWarm q r v
      let expected := match rows with
        | 5 => ["ла","а","пи","ас","и","эм"]
        | 35 => ["ла","а","мил","ну","эм"]
        | _ => ["и","мэло","там","сулила"]
      requireCheck (restored == expected && wordCost restored > wordCost r)
        s!"{id}: lost content in short turn"
      savedWords := savedWords + (restored.length - r.length)
      savedBeats := savedBeats + (wordCost restored - wordCost r)
    if rows == 54 then requireCheck (r == ["ли","и","нэм","ил"]) "054: protect water boundary"
    if rows == 96 then requireCheck (r == ["ла","вимун","и","мил","а"]) "096: keep the reassurance"
    let restored := Conversation.restore trialA (some .one) q
    let direct := openTurns.contains rows || rows == 38 || rows == 78
    if restored.isSome || direct then
      requireCheck (oneTurn u q "?") s!"{id}: bad question boundary"
    if direct then
      requireCheck (oneTurn v r ".") s!"{id}: bad answer boundary"
    if rows == 13 then
      requireCheck (oneTurn u q "." && oneTurn v r "?") s!"{id}: bad request or choice boundary"
    let (longQ, longR) ← if openTurns.contains rows then checkOpenTurn rows q r
      else if let some reading := restored then do
        checkOmission trialA q reading
        pure (reading.render,r)
      else pure (q,r)
    if let some (_,original) := additionalPolar.find? (fun p => p.1 == rows) then
      requireCheck (restored.isSome && longQ == original.splitOn " ")
        s!"{id}: missing or changed outer subject"
    else requireCheck restored.isNone s!"{id}: unexpected extra reading"
    comparisons := (longQ ++ longR, q ++ r, a ++ " " ++ b) :: comparisons
    let q := if restored.isSome then longQ else q
    checkScene rows q r
    let both := !q.isEmpty && !r.isEmpty
    requireCheck (!note.isEmpty && both) s!"{id}: missing translation"
    if both then complete := complete + 1
    for ws in [q, r] do
      if !ws.isEmpty then supplied := supplied + 1
      nicknames := nicknames + (ws.filter Morphology.affectionateForms.contains).length
    let address := q.head?.any Morphology.affectionateForms.contains
    let body := if address then q.drop 1 else q
    if [10,11,17,21,58,91].contains rows then
      let past : WarmTurns.History := [(⟨1,2,3⟩,body)]
      let now : EmotionalReplies.Turn := ⟨2,1,3⟩
      if rows == 17 then
        requireCheck (ModalReplies.compact past now true r).isNone "017 changes the action"
      else
        let first := r.take 1
        let some expanded := ModalReplies.expand past now true first
          | throw (IO.userError s!"{id}: no modal answer")
        let expected := match rows with
          | 10 | 21 => ["и","ми","ки"]
          | 11 => ["и","ми","ил"]
          | 58 => ["и","ми","тэ","а","ри","тоу","эт"]
          | _ => ["и","ли","ми","но"]
        requireCheck (expanded.render == expected && ModalReplies.compact past now true expected == some first &&
          (ModalReplies.compact past now true r.tail).isNone)
          s!"{id}: missing polarity or lost continuation"
        if rows != 21 then
          modalLong := modalLong ++ q ++ expected ++ r.tail
          modalBrief := modalBrief ++ q ++ r
    if u.endsWith "?`" && !u.contains '.' && (!u.contains ',' || address) &&
        (body.getLast?.bind Particles.readQuestion).isSome then
      if restored.isSome then recovered := rows :: recovered
      if let some action := DialogueTrial.parseAsk (some .one) body then
        if DialogueTrial.ask false action != body then
          requireCheck (body == DialogueTrial.ask true action &&
            (DialogueTrial.parseAsk none body).isNone) s!"{id}: ambiguous contact subject"
          contacts := rows :: contacts
      if [7,9,18,29,59,68,80,89,90].contains rows then
        sceneChecked := rows :: sceneChecked
      else if let some (detail, marker) := DialogueDetails.parseAddressed (some .one) body then
        let explicitBody := "а" :: body
        requireCheck ((YesNoQuestions.parseCandidates body.dropLast).isEmpty &&
          marker == .neutral && (DialogueDetails.parse (DialogueDetails.write false detail marker) ==
          some (detail,marker)) && DialogueDetails.write true detail marker == explicitBody &&
          DialogueDetails.parse explicitBody == some (detail,marker) &&
          (DialogueDetails.parseAddressed none body).isNone &&
          (DialogueDetails.parseAddressed (some .group) body).isNone &&
          (DialogueDetails.parseAddressed (some .polite) body).isNone)
          s!"{id}: ambiguous or lossy modifier"
        savedWords := savedWords + 1
        savedBeats := savedBeats + (wordCost explicitBody - wordCost body)
        if rows == 26 then
          requireCheck (detail == .motion ⟨.listener,false,.neutral,.go,.implicit,false,none⟩ .fast &&
            DialogueDetails.readDetail r.tail ==
              some (.motion ⟨.speaker,false,.neutral,.go,.implicit,false,none⟩ .slow) &&
            r.head? == some "ли") "026: pace or roles changed"
        if rows == 46 then
          requireCheck (detail == .remember .listener ⟨"мон",.singular⟩ .speaker &&
            Possessives.parse ((r.drop 2).take 1) == some .listener &&
            r.take 2 == ["ла","мон"] && r.drop 3 == ["ри","сим"]) "046: owner changed"
        details := rows :: details
      else if let some reading := YesNoQuestions.parseAddressed (some .one) body then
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
  for (label,ws) in [("Полный ответ на «хочешь?»",modalLong),("Ответ с ла или ли",modalBrief)] do
    requireCheck (report.contains s!"| {label} | {ws.length} | {written ws} | {wordCost ws} |")
      s!"outdated modal comparison {label}: {ws.length}, {written ws}, {wordCost ws}"
  compareDialogues comparisons report
  IO.println s!"{trialTurns} trial turns in {trialRows} dialogues"
  requireCheck (trialTurns == 24 && trialRows == 20) "check trial labels and update the overview"
  IO.println s!"all roles: {words} words, {beats} beats; five expansions add {savedWords} words, {savedBeats} beats"
  requireCheck (savedWords == 9 && savedBeats == 10) "recheck the five full turns"
  IO.println s!"{questions.length} question round trips, {omitted} omitted subjects, {nicknames} vocatives"
  let polar := questions.length + details.length + copular.length + timed.length +
    explicit.length + relatives.length + sceneChecked.length
  let missing := omitted + details.length + recovered.length + contacts.length
  requireCheck (polar == 55 && missing == 45 && omitted == 32 && contacts.reverse == [9,89] &&
    recovered.reverse == additionalPolar.map Prod.fst &&
    report.contains s!"В {missing} из {polar} вопросов опущено `а`") "recheck addressee count"
  IO.println s!"unsupported polar questions: {uncovered.reverse}"
  IO.println s!"modifier parses {details.reverse}; scenario checks {sceneChecked.reverse}"
  IO.println s!"copular {copular.reverse}, timed {timed.reverse}, action clauses {explicit.reverse}"
  IO.println s!"relative objects {relatives.reverse}"
  IO.println s!"{checkedReplies} contextual replies, {total} vs {short} vowel beats"
  requireCheck (rows == 100 && checkedReplies == targets.length && supplied == 200 &&
    complete == 100 && nicknames >= 8 && uncovered.isEmpty && [26,46].all details.contains &&
    sceneChecked.reverse == [7,9,18,29,59,68,80,89,90]) "missing dialogue cases"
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
  if order == .linked "э" then
    requireCheck (sounds.size == candidates.length && pairs == 0 && clauses == 0)
      "reassess the linker experiment"

/-- A single substituted segment after loss of length. This is a lexical
    neighbourhood, not a model of perception or a test of verb valency. -/
private def adjacentSound (a b : String) : Bool :=
  a.length == b.length && ((a.toList.zip b.toList).filter fun (x,y) => x != y).length == 1

private def checkTrialVerb (root : String) : IO Unit := do
  for (left, right) in [(["и"],["а","эм"]), (["мо"],["и"])] do
    let say := fun v => withoutSoundLength (String.join (left ++ [v] ++ right))
    let near := (Morphology.verbs ++ ["тун","пум"]).filter fun v =>
      adjacentSound (say root) (say v)
    requireCheck (near == (if root == "вэл" then ["рэл"] else ["нум","сум","пум"]))
      s!"recheck near neighbours of {left} {root} {right}: {near}"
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

open DialogueTrial (canSplit)

private def countSplits (existing group : List String) (loss : Bool) : Nat :=
  let vocab := Std.HashSet.ofList (existing ++ group)
  (group.filter (fun word => canSplit vocab word loss)).length

open DialogueTrial in
private def checkFamilies : IO Unit := do
  let allWords := Morphology.reservedForms.eraseDups ++ proposed
  let normalized := allWords.map withoutSoundLength
  let mut reduced : Std.HashSet String := reducedStock
  for w in proposed do
    requireCheck (!stock.contains w && hasSyllableShape w && fitsRepeatMarks w &&
      (unwantedResemblance [w]).isNone) s!"unavailable trial form {w}"
    let heard := withoutSoundLength w
    if w == Morphology.superlative trialAdjective then
      requireCheck (heard == trialAdjective) "revisit the degree contrast"
    else
      requireCheck (!reduced.contains heard) s!"trial length conflict {w}"
    reduced := reduced.insert heard
  requireCheck (proposed.eraseDups.length == proposed.length && proposed.length == 66)
    "duplicate or missing trial form"
  let notes ← IO.FS.readFile "../Деривация.md"
  let some glossary := (notes.splitOn "## Слова для диалогов").tail.head?
    | throw (IO.userError "missing trial glossary")
  for w in trialNouns ++ trialVerbs ++ [trialAdjective] ++ standalone ++ days.map Day.word do
    requireCheck (glossary.contains ("`" ++ w ++ "`")) s!"missing glossary item {w}"
  IO.println s!"{proposed.length} trial forms, length-dependent degree: {Morphology.superlative trialAdjective}"
  let objects := Morphology.nouns ++ trialNouns
  let verbs := (actions.map Voice.Verb.word) ++ trialVerbs
  for link in ["эр", "ос"] do
    let mut group := []
    for n in objects do
      for v in verbs do
        for num in [Morphology.NounNumber.singular, .plural] do
          let w := (Morphology.NounForm.mk (n ++ link ++ v ++ Morphology.agentSuffix) num).word
          requireCheck (hasSyllableShape w && fitsRepeatMarks w &&
            (unwantedResemblance [w]).isNone && !reduced.contains (withoutSoundLength w))
            s!"unusable form {w}"
          group := w :: group
    for a in candidates do
      let w := encode (.linked link) a
      requireCheck (group.contains w && decode (.linked link) w == some a &&
        wordCost (fullName a) == vowelBeats w + 2) s!"bad conversion: {w}"
    let flat := group.map withoutSoundLength
    requireCheck (flat.eraseDups.length == group.length) s!"collision within {link}"
    let active := Std.HashSet.ofList normalized
    let mixedVocab := Std.HashSet.ofList (normalized ++ flat)
    let allowed := candidates.filter (fun a => (shorten active mixedVocab link a).isSome)
    let noisy := fun c => ['п','б','т','к','с','в'].contains c
    let clusters := allowed.filter fun a =>
      link.toList.getLast?.any noisy && a.verb.word.toList.head?.any noisy
    requireCheck (clusters.length == (if link == "эр" then 0 else 150))
      s!"recheck obstruent pairs with {link}: {clusters.length}"
    let blocked := ["лиил", "рари"] ++ (if link == "эр" then ["лап", "пэкат"] else ["вус"])
    let expected := candidates.filter fun a => a.number == .singular && !blocked.contains a.patient
    requireCheck (allowed == expected && allowed.length == (if link == "эр" then 174 else 180) &&
      shorten active mixedVocab link ⟨"ну",.love,.singular⟩ == some ("ну" ++ link ++ "милур") &&
      (shorten active mixedVocab link ⟨"лиил",.love,.singular⟩).isNone &&
      (shorten active mixedVocab link ⟨"ну",.love,.plural⟩).isNone)
      s!"check shortening decisions for {link}"
    IO.println s!"{link}: {allowed.length}/{candidates.length} optional shortenings"
    -- Check the exact set of rejected strings, even if a new split would
    -- otherwise be hidden by another one disappearing from the counts.
    let plain := Std.HashSet.ofList allWords
    let basic := group.filter (fun w => canSplit plain w false)
    let collapsed := flat.filter (fun w => canSplit active w true)
    let splitForms := if link == "эр" then group.filter (·.startsWith "пэкатэр") else []
    requireCheck (basic == splitForms && collapsed == splitForms.map withoutSoundLength &&
      splitForms.length == (if link == "эр" then 18 else 0) &&
      ["пэ","ка","тэр","милур"].all plain.contains &&
      (shorten active mixedVocab link ⟨"пэкат",.love,.singular⟩).isNone == (link == "эр"))
      s!"unexpected segmentation or unsafe shortening with {link}"
    let mixed := countSplits allWords group false
    let mixedLoss := countSplits normalized flat true
    IO.println s!"{link}: {group.length} distinct, splits {basic.length}/{collapsed.length}, with peers {mixed}/{mixedLoss}"
    requireCheck ((mixed, mixedLoss) == (if link == "эр" then (351,369) else (342,360)))
      s!"revisit the boundary analysis of {link}"
    let extra := if link == "эр" then ("лап", "ла", "пэ") else ("вус", "ву", "со")
    for (w, pre, remainder) in [("лиил", "ли", "ил"), extra, ("рари", "ра", "ари")] do
      let suffix := link ++ "милур"
      requireCheck (group.contains (w ++ suffix) && group.contains (remainder ++ suffix) &&
        stock.contains pre && withoutSoundLength (w ++ suffix) ==
          withoutSoundLength (pre ++ remainder ++ suffix)) s!"lost boundary witness {w}"
  requireCheck (canSplit (.ofList ["а", "б", "в", "г"]) "абвг" false &&
    !canSplit (.ofList ["аб", "бв"]) "абв" false &&
    canSplit (.ofList ["аб", "бв"]) "абв" true &&
    !canSplit (.ofList ["абв"]) "абв" true) "invalid boundary search"

open Echo in
private def checkEcho : IO Unit := do
  let doc ← IO.FS.readFile "../Чувства и короткая речь.md"
  let report ← IO.FS.readFile "../Ревизия языка.md"
  let verbs := ["мил","мэло","тим","рэл","ро","нэм"]
  let times := [[],["ло"],["лэ"],["лу"]]
  let mut total := 0
  let mut rivals := 0
  let mut clearObjects := 0
  -- Same verb and four tenses. Compare an intact reply with a damaged
  -- alternative, then admit damage on both sides. Count each alternative once.
  let mut hits := [0,0,0,0,0]
  let mut shared := [0,0,0,0,0]
  let mut identities : Std.HashSet String := {}
  for v in verbs do
    let short : Line := ⟨none,["на",v]⟩
    for time in times do
      let ws := ["и",v] ++ time ++ ["а"]
      let source : Line := ⟨none,ws⟩
      let past := [(questionTurn,source)]
      requireCheck (expand past replyTurn short == some source &&
        compact past replyTurn source == some short &&
        (TurnReplies.expand [ws] ["на","и"]).isNone)
        s!"wrong echo direction: {ws}"
      for other in verbs do
        if other != v then
          requireCheck ((expand past replyTurn ⟨none,["на",other]⟩).isNone)
            s!"unexpected change of verb: {v} / {other}"
      for other in times do
        if other != time then
          requireCheck ((compact past replyTurn ⟨none,["и",v] ++ other ++ ["а"]⟩).isNone)
            s!"echo changed time: {v}"
      for root in Morphology.nouns do
        let w := Morphology.affectionateForm root
        let src : Line := ⟨some "нулун",ws⟩
        let named := [(questionTurn,src)]
        let spoken := {short with address := some w}
        let full := {source with address := some w}
        requireCheck (expand named replyTurn spoken == some full &&
          compact named replyTurn full == some spoken &&
          (unwantedResemblance (w :: short.body)).isNone &&
          sharedConsonantBoundaries (w :: short.body) == [(w,"на")])
          s!"lost nickname or pause: {w}, {v}"
        if time.isEmpty then
          let signature := AddressSpeech.profile true root (String.join short.body)
          requireCheck (!identities.contains signature) s!"merged echo: {w}, {v}"
          identities := identities.insert signature
        total := total + 1
      for bad in [[],past ++ past,[(replyTurn,source)],[(questionTurn,{source with address := some "ну"})]] do
        requireCheck ((expand bad replyTurn short).isNone) "invalid preceding turn"
      for bad in [⟨7,9,1⟩,⟨9,7,2⟩,⟨9,8,1⟩,⟨8,7,1⟩] do
        requireCheck ((expand past bad short).isNone) "speaker or reference time changed"
      for bad in [[v],["на","и"],["на","а"],["наа"],["на",v,"а"],["на",v,"эм"]] do
        requireCheck ((expand past replyTurn ⟨none,bad⟩).isNone) s!"invalid echo {bad}"
      requireCheck ((expand past replyTurn ⟨some "ну",short.body⟩).isNone)
        "bare noun accepted as a nickname"
    for bad in [["и","ли",v,"а"],["и",v,"о"],["и",v,"там"],["и",v,"а","эм"],
        ["а",v,"и"],["и",v,v,"а"],["и",v,"ка","а"],["и",v],["и",v,"имэ"],
        ["и","ми","тэ","и",v,"а","эт"]] do
      requireCheck ((expand [(questionTurn,⟨none,bad⟩)] replyTurn short).isNone)
        s!"unlicensed echo of {bad}"
    let forms := [[v],[v,"а"],["и",v],short.body,["и",v,"а"]]
    let profiles := forms.map ClearFeelings.possible
    for subject in Syntax.Person.all do
      for obj in [[]] ++ Syntax.Person.all.map (fun p => [p.clearWord]) do
        for neg in [[],["ли"]] do
          for time in times do
            let ws := [subject.clearWord] ++ neg ++ [v] ++ time ++ obj
            if v != "мил" && Pronouns.normalize obj != obj then
              let some reference := YesNoQuestions.readPredicate (Pronouns.normalize ws)
                | throw (IO.userError s!"unreadable pronoun reference: {ws}")
              requireCheck (YesNoQuestions.readPredicate ws == some reference)
                s!"clear object missing or changed: {ws}"
              clearObjects := clearObjects + 1
            if ws == ["и",v,"а"] || (YesNoQuestions.readPredicate ws).isNone then continue
            rivals := rivals + 1
            let readings := ClearFeelings.possible ws
            hits := hits.zipWith (fun k ss => if readings.contains ss.head! then k+1 else k) profiles
            shared := shared.zipWith (fun k ss => if AddressSpeech.overlaps readings ss then k+1 else k) profiles
    -- Removing the consonant of the negation can merge the two adjacent vowels.
    let neg := ["и","ли",v,"а"]
    requireCheck ((YesNoQuestions.readPredicate neg).isSome &&
      (ClearFeelings.possible neg).contains (withoutSoundLength ("и" ++ v ++ "а")))
      s!"revisit the damaged source for {v}"
    let pairs := AddressSpeech.conflicts true ("на" ++ v)
    requireCheck (pairs.length == 21 && !pairs.any (fun (x,y) =>
      ["ну","вим"].contains x || ["ну","вим"].contains y))
      s!"recheck the selected nicknames with {v}"
  requireCheck (total == 792 && identities.size == 198 && rivals == 8530 &&
    clearObjects == 5 * 13 * 6 * 2 * 4 && report.contains "8 530 фраз" &&
    hits == [35,18,46,0,19] && shared == [35,53,74,48,83])
    s!"revisit echo alternatives: {total}, {identities.size}, {rivals}, {hits}, {shared}"
  for (label,a,b) in List.zip ["глагол","глагол а","и глагол","на глагол","и глагол а"]
      (hits.zip shared) do
    requireCheck (report.contains s!"| {label} | {a} | {b} |") s!"wrong echo counts: {label}"
  for (src,w,root) in [("и мил а","мил","вим"),("и мэло лу а","мэло","ну")] do
    let name := Morphology.affectionateForm root
    let line : Line := ⟨none,src.splitOn " "⟩
    let answer : Line := ⟨some name,["на",w]⟩
    requireCheck (doc.contains s!"`{src}.`" && doc.contains s!"`{name}, на {w}.`" &&
      expand [(questionTurn,line)] replyTurn answer == some {line with address := some name})
      s!"changed exercise: {name}, на {w}"
  requireCheck ((ClearFeelings.possible ["на","мэло"]).contains "амэло" &&
    (ClearFeelings.possible ["а","мэло","э"]).contains "амэло" &&
    (YesNoQuestions.readPredicate ["а","мэло","э"]).isSome &&
    (TurnReplies.summarize ["и","мил","а"] ["и","мил","а"]).map (·.render) ==
      some ["ила","мил","наа"]) "check reciprocal report and noisy reply"
  IO.println s!"{total} named echoes, {identities.size} signatures, {rivals} rivals, hits {hits}/{shared}"
  for v in Morphology.verbs do
    let past : Echo.History := [(questionTurn,⟨none,["и",v,"а"]⟩)]
    requireCheck ((expand past replyTurn ⟨none,["на",v]⟩).isSome == verbs.contains v)
      s!"revisit scope of echo for {v}"

open ClearFeelings in
private def checkClearFeelings : IO Unit := do
  let doc ← IO.FS.readFile "../Чувства и короткая речь.md"
  let mut total := 0
  let mut examples := 0
  for (v,obj) in [("нэм",[]),("мэло",["и"]),("ро",["и"]),("рэл",["и"]),("тим",["и"]),("мэу",[])] do
    for subj in [[],["а"]] do
      for neg in [false,true] do
        for time in [[],["ло"],["лу"]] do
          for marker in ["эм","лам","лим"] do
            let question := subj ++ (if neg then ["ли"] else []) ++ [v] ++ time ++ obj ++ [marker]
            let past := [(questionTurn,question)]
            let objects := if obj.isEmpty then [] else ["а"]
            let positive := ["и",v] ++ time ++ objects
            let negative := ["и","ли",v] ++ time ++ objects
            let expected := if neg then (["ла"],positive) else (positive,["ли"])
            let some m := meanings past replyTurn
              | throw (IO.userError s!"missing emotional reading: {question}")
            requireCheck (m == (if neg then (negative,positive) else (positive,negative)) &&
              (choices m).length == 9 && ((choices m).filter separate).length == (if neg then 6 else 5) &&
              shortest m == [expected] && cost expected == wordCost positive + 1 &&
              !separate m && !separate (["ла"],["ли"]) &&
              (hear m (["ла"],["ли"]) "л").isNone &&
              (hear m m (withoutSoundLength (String.join positive))).isNone)
              s!"revisit the shortest distinct answers: {question}"
            for stale in [[],past ++ past,[(replyTurn,question)]] do
              requireCheck ((meanings stale replyTurn).isNone) s!"stale question: {question}"
            if subj.isEmpty && time.isEmpty && marker == "эм" && (v == "нэм" || (v == "мэло" && !neg)) then
              let showWords := fun ws => String.intercalate " " ws
              let row := s!"| `{showWords question}?` | `{showWords expected.1}.` | `{showWords expected.2}.` |"
              requireCheck (doc.contains row)
                s!"exercise out of sync: {question}"
              examples := examples + 1
            total := total + 1
  for q in ["мил и эм","бис и эм","эмас а нэм"] do
    requireCheck ((meanings [(questionTurn,q.splitOn " ")] replyTurn).isNone)
      s!"unsupported structure in the emotional model: {q}"
  requireCheck (total == 216 && examples == 3) "incomplete emotional question matrix"
  IO.println s!"{total} emotion questions, nine response pairs each, {examples} rehearsals"

private def checkRankLayout (endings : List String) (expectedCost expectedEdges : Nat) : IO Unit := do
  let fields := endings.zipIdx |>.flatMap fun (s,r) =>
    Morphology.digits.map fun d => (r,d ++ s)
  let mut edges := 0
  for (r,x) in fields do
    for (t,y) in fields do
      if t < r && (!(sharedVowelBoundaries [x,y]).isEmpty ||
          !(sharedConsonantBoundaries [x,y]).isEmpty) then edges := edges + 1
  requireCheck (fields.length == 63 && wordCost (fields.map Prod.snd) == expectedCost &&
    edges == expectedEdges) s!"revisit rank cost and adjacent repeats for {endings}"

private def checkNumberSpeech (report : String) : IO Unit := do
  checkRankLayout Morphology.rankSuffixes 153 189
  checkRankLayout ["","м","мэ","н","нэ","л","лэ"] 153 0
  checkRankLayout SpokenBlock.endings 144 0
  checkRankLayout ["","м","н","р","в","л","с"] 126 0
  for bad in ["","нэнэ","катикати","катимкатин","катимкатим","катили","катирэнэг"] do
    requireCheck ((SpokenBlock.read bad).isNone) s!"invalid numeral accepted: {bad}"
  for (s,n) in [("нэ",0),("кати",1),("катим",10),("катин",100),("катирэкати",10001),
      ("катилэ",1000000),("атилэатилатирэатиратинатимати",9999999)] do
    requireCheck (SpokenBlock.read s == some n && SpokenBlock.heard n == s)
      s!"unexpected rank or boundary in {s}"
  let fields := (List.range NumberWords.width).flatMap fun r =>
    (List.range 9).map fun d => (r,d)
  let sounds : Std.HashSet String := .ofList (Morphology.reservedForms.map withoutSoundLength)
  let mut pairs := 0
  for f in fields do
    let x := SpokenBlock.token f
    requireCheck (hasSyllableShape x && fitsRepeatMarks x && (unwantedResemblance [x]).isNone &&
      (x == NumberWords.canonicalField f || !sounds.contains (withoutSoundLength x)))
      s!"recheck experimental number field {x}"
    for g in fields do
      if f.1 ≤ g.1 then continue
      let ws := [x,SpokenBlock.token g]
      requireCheck ((sharedVowelBoundaries ws).isEmpty && (sharedConsonantBoundaries ws).isEmpty &&
        (unwantedResemblance ws).isNone) s!"recheck experimental number boundary {ws}"
      pairs := pairs + 1
  let mut plain : Std.HashSet String := {}
  let mut vowels : Std.HashSet String := {}
  let mut consonants : Std.HashSet String := {}
  let mut flat : Std.HashSet String := {}
  let mut clashes : Std.HashSet String := {}
  let mut saved := 0
  for n in [:10000] do
    let ws := NumberWords.spell n
    let s := String.join ws
    let key := withoutSoundLength s
    plain := plain.insert s
    vowels := vowels.insert (withoutVowelLength s)
    consonants := consonants.insert (withoutConsonantLength s)
    if flat.contains key then clashes := clashes.insert key
    flat := flat.insert key
    let trial := SpokenBlock.words n
    requireCheck (NumberWords.parse ws == some n && SpokenBlock.read (SpokenBlock.heard n) == some n)
      s!"failed numeral round trip {n}"
    saved := saved + (wordCost ws - wordCost trial)
  let affected := 10000 - flat.size + clashes.size
  IO.println s!"Number fields {fields.length}, pairs {pairs}, distinct canonical joins {plain.size}/{vowels.size}/{consonants.size}/{flat.size}, ambiguous values {affected}, saved vowel beats {saved}"
  requireCheck (pairs == 1701 && plain.size == 10000 && vowels.size == 9910 &&
    consonants.size == 8002 && flat.size == 7930 && affected == 4104 && saved == 9000)
    "revisit the numeral collision study"
  let lesson ← IO.FS.readFile "../Числа.md"
  for (a,b) in [(17,107),(1001,1009),(1179,1979),(2015,2095)] do
    let x := NumberWords.spell a
    let y := NumberWords.spell b
    requireCheck (withoutSoundLength (String.join x) == withoutSoundLength (String.join y) &&
      SpokenBlock.heard a != SpokenBlock.heard b) s!"lost numeral witness {a}/{b}"
    if a < 1100 then
      for ws in [x,y] do
        requireCheck (lesson.contains ("`" ++ String.intercalate " " ws ++ "`"))
          s!"missing spoken numeral example {ws}"
  for n in [17,107,1001,1009] do
    let trial := String.intercalate " " (SpokenBlock.words n)
    requireCheck (report.contains ("`" ++ trial ++ "`")) s!"missing trial {trial}"

open QuestionSpeech in
private def checkSpeechObjects (report : String) : IO Unit := do
  let idx := buildIndex forms
  let mut valid := 0
  let mut countSpelling := 0
  let mut blocked := 0
  let mut counts := Array.replicate 12 0
  -- One map for BOTH ways of reading. Never trust a count of distinct sounds
  -- alone: the same sound may recur only with the very same content.
  let mut seen : Std.HashMap Sound YesNoQuestions.Utterance := {}
  for f in forms do
    let x := f.words false
    let y := f.words true
    let some u := QuestionSpeech.read x | do
      requireCheck ((QuestionSpeech.read y).isNone) s!"only marked object parses: {y}"
      continue
    valid := valid + 1
    requireCheck (QuestionSpeech.read y == some u) s!"object marker changed the question: {x}"
    let regular := Pronouns.normalize x
    if regular != x then
      requireCheck (QuestionSpeech.read regular == some u &&
        QuestionSpeech.read (Pronouns.normalize y) == some u)
        s!"pronoun spelling changed question: {x}"
      countSpelling := countSpelling + 1
    if f.object.isNone && (select idx f true).isNone then blocked := blocked + 1
    for brief in [false,true] do
      let some c := rehearse idx f brief
        | throw (IO.userError s!"unresolved object: {x}")
      let ws := f.words c.marked
      let key := sound ws c.suffix
      requireCheck (c.suffix < ws.length && QuestionSpeech.read ws == some u &&
        (unwantedResemblance ws).isNone && (f.object.isNone || decode idx key == some u))
        s!"unreadable choice: {ws}"
      if let some prev := seen[key]? then
        requireCheck (prev == u) s!"mixed reading strategies collide: {ws}, {key}"
      seen := seen.insert key u
      let k := (if brief then 6 else 0) + (if c.marked then 3 else 0) + c.suffix
      counts := counts.modify k (· + 1)
  IO.println s!"{valid} questions, {countSpelling} alternative spellings, {blocked} need shared context, {counts}, {seen.size} readings"
  requireCheck (forms.length == 23040 && valid == 20736 && blocked == 108 &&
    countSpelling == 1584 && seen.size == 21202 &&
    counts == #[19798,348,102,480,8,0,19798,430,486,14,8,0])
    "revisit object marking and speech boundaries"
  for (label,k) in [("Сначала пробовать слитно",0),("Сначала пробовать без `ас`",6)] do
    let plain := (toString counts[k]!).toList
    let splitAt := plain.length - 3
    let joined := String.ofList (plain.take splitAt) ++ " " ++ String.ofList (plain.drop splitAt)
    let pause := counts[k+1]! + counts[k+2]!
    let both := counts[k+4]! + counts[k+5]!
    requireCheck (report.contains s!"| {label} | {joined} | {pause} | {counts[k+3]!} | {both} |")
      s!"outdated reading strategy in the speech report: {label}"
  for (left,right) in [("би и эм","би э эм"),("пи ас и лам","пи ас ил лам"),
      ("пи ло ас о эм","пи ло ас со эм"),("мэло эм","мэло о эм"),
      ("мэло эм","мэло э эм"),("нэм эм","нэм э эм"),("рэл эм","рэл лэ эм")] do
    let x := left.splitOn " "
    let y := right.splitOn " "
    let some a := QuestionSpeech.read x | throw (IO.userError left)
    let some b := QuestionSpeech.read y | throw (IO.userError right)
    requireCheck (a != b && sound x 0 == sound y 0 && (decode idx (sound x 0)).isNone)
      s!"lost sound contrast: {left} / {right}"
  for (phrase,flow,brief) in [("би и эм",(true,0),(false,2)),("пи и эм",(true,0),(false,2)),
      ("ли би и эм",(true,0),(false,2)),("би э эм",(true,0),(false,1)),
      ("бис и эм",(false,0),(false,0)),("пи ил лам",(false,1),(false,1)),
      ("пи и лам",(false,1),(false,1)),("рэл э эм",(true,0),(true,0)),
      ("мил ил лам",(true,1),(true,1)),("пи ло о эм",(false,2),(false,2)),
      ("мэло имэ эм",(false,0),(false,0)),("мэло и эм",(false,0),(false,0)),
      ("мэло инэ эм",(false,0),(false,0)),("мэло о эм",(false,2),(false,2))] do
    let some f := forms.find? (fun row => row.words false == phrase.splitOn " ")
      | throw (IO.userError phrase)
    requireCheck (select idx f false == some ⟨flow.1,flow.2⟩ &&
      select idx f true == some ⟨brief.1,brief.2⟩) s!"wrong speech choice: {phrase}"
  for s in ["мэло а эм","мэло ас ас имэ эм","мэло ас эм","би ас эм","пи и эм эм",
      "мэло мэ эм","мэло имэ имэ эм","мэло ли ли имэ эм"] do
    requireCheck ((QuestionSpeech.read (s.splitOn " ")).isNone) s!"accepted invalid question {s}"

open ContactPermission in
private def checkPermission (report : String) : IO Unit := do
  let old : EmotionalReplies.Turn := ⟨7,13,5⟩
  let now : EmotionalReplies.Turn := ⟨13,7,5⟩
  let mut total := 0
  let mut words := 0
  let mut beats := 0
  let mut letters := 0
  let mut prompts := #[]
  for v in DialogueTrial.contacts do
    for future in [false,true] do
      for outer in [false,true] do
        for inner in [false,true] do
          for marker in [Particles.Question.neutral,.biased .confirm,.biased .deny] do
            let q : Prompt := ⟨⟨outer,inner,v,future⟩,marker⟩
            let past := [(old,q.words)]
            requireCheck (readPrompt q.words == some q && (unwantedResemblance q.words).isNone)
              s!"lost permission scope: {q.words}"
            for op in [Modality.Operator.permission,.desire,.ability,.obligation,.attempt] do
              let ws := render true op q.claim ++ [marker.word]
              requireCheck (readModal true ws.dropLast == some (op,q.claim) &&
                ((readPrompt ws).isSome == (op == .permission))) s!"lost operator: {ws}"
              prompts := prompts.push (op,q,ClearFeelings.possible ws)
            for a in [Particles.Answer.confirm,.deny] do
              let result := q.claim.reply a
              let answer := full result
              requireCheck (readModal false answer == some (.permission,result) &&
                result.outer == (outer != (a == .deny)) && result.inner == inner &&
                result.verb == v && result.future == future)
                s!"scope or participants changed: {answer}"
              for tail in tails do
                let brief := a.word :: tail
                requireCheck (!safe q a brief && safe q a (answer ++ tail))
                  s!"revisit damaged replies: {q.words} {brief}"
                for name in none :: Morphology.affectionateForms.map some do
                  let short : Echo.Line := ⟨name,brief⟩
                  let long : Echo.Line := ⟨name,answer ++ tail⟩
                  requireCheck (expand past now short == some long &&
                    compact past now long == some short &&
                    (unwantedResemblance long.body).isNone && (unwantedResemblance brief).isNone)
                    s!"lost answer, politeness or address: {q.words} {short.body}"
                  total := total + 1
                  words := words + (long.body.length - brief.length)
                  beats := beats + (wordCost long.body - wordCost brief)
                  letters := letters + ((String.join long.body).length - (String.join brief).length)
  let mut distinct := 0
  let mut damaged := 0
  let mut intact := 0
  for (op,q,sounds) in prompts do
    if op != .permission then continue
    for (m,p,_) in prompts do
      if m != .permission then continue
      let past := [(old,q.words),(old,p.words)]
      let different := (q.claim.verb,q.claim.future,q.claim.inner) !=
        (p.claim.verb,p.claim.future,p.claim.inner)
      if different then distinct := distinct + 1
      for a in [Particles.Answer.confirm,.deny] do
        let l : Echo.Line := ⟨some "вимун",full (q.claim.reply a)⟩
        let expected := if different then some q else none
        requireCheck (identify past now l == expected && identify past.reverse now l == expected &&
          (compact past now l).isNone && (expand past now ⟨some "вимун",[a.word]⟩).isNone)
          "an ambiguous answer picked a topic or lost an explicit contrast"
    let others := prompts.filter fun (m,p,_) => m != op || p != q
    if others.any (fun (_,_,s) => s.contains sounds.head!) then intact := intact + 1
    if others.any (fun (_,_,s) => AddressSpeech.overlaps sounds s) then damaged := damaged + 1
  IO.println s!"Permission: {prompts.size} prompts, {intact}/{damaged} at risk, {total} answers; saved {words} words, {beats} beats and {letters} letters"
  requireCheck (prompts.size == 360 && distinct == 4752 && total == 14688 &&
    words == 66096 && beats == 66096 && letters == 132192 && damaged == 72 && intact == 57 &&
    report.contains s!"У {intact} из {damaged} вопросов" && report.contains "4 752" &&
    report.contains "14 688") "recheck permission dialogues and report"
  let q := ["и","тал","вэл","а","эм"]
  let past := [(old,q)]
  let yes : Echo.Line := ⟨none,["ла"]⟩
  for s in ["и вэл а эм","и лип вэл а эм","и ми вэл а эм","и тал вэл а",
      "тал вэл а эм","и тал вэл эм","и тал вэл и эм","а тал вэл и эм","и тал вэл а эм эм",
      "и ли ли тал вэл а эм","и тал ли ли вэл а эм","мо вэл и","и тал вэл у эм"] do
    requireCheck ((expand [(old,s.splitOn " ")] now yes).isNone) s!"false permission: {s}"
  for s in ["ла ли","малу","малэ","мо вэл и","а тал пум и","а тал ли вэл и","а тал вэл лу и",
      "и тал вэл а","а тил вэл и","а тал вэл и малэ малу"] do
    let l : Echo.Line := ⟨none,s.splitOn " "⟩
    requireCheck ((expand past now l).isNone && (compact past now l).isNone)
      s!"changed request or unsupported reply: {s}"
  for bad in [[],past ++ past,past ++ [(old,["и","тал","пум","а","эм"])],
      [(old,["нэм","эм"])] ++ past] do
    requireCheck ((expand bad now yes).isNone) "ambiguous source"
  for bad in [old,⟨13,7,6⟩,⟨13,9,5⟩,⟨9,7,5⟩] do
    requireCheck ((expand past bad yes).isNone) "stale or foreign answer"
  requireCheck ((expand past now ⟨some "вим",["ла"]⟩).isNone &&
    (expand [(⟨7,7,5⟩,q)] ⟨7,7,5⟩ yes).isNone) "invalid address or self-dialogue"
  for (x,y,t) in [("ла малу","ли малу","лмалу"),("вимун ла","вимун ли","вимунл"),
      ("и тал вэл а эм","и тал ли вэл а эм","италвэлаэм"),
      ("и тал вэл а эм","и ли тал вэл а эм","италвэлаэм"),
      ("и тал вэл а эм","и тил вэл а эм","итлвэлаэм")] do
    requireCheck ([x,y].all (fun s => (ClearFeelings.possible (s.splitOn " ")).contains t))
      s!"missing damage witness {t}"
  requireCheck (ClearFeelings.separate (["ла","малэ"],["ли","малу"]) &&
    safe ⟨⟨false,false,.hug,false⟩,.neutral⟩ .deny ["а","ли","тал","вэл","и"])
    "revisit courtesy contrasts"
  let lesson ← IO.FS.readFile "../Чувства и короткая речь.md"
  for (request,short,answer) in [("и тал вэл а эм","ла малэ","а тал вэл и малэ"),
      ("и тал вэл а эм","ли малу","а ли тал вэл и малу"),
      ("и ли тал вэл а эм","ла","а ли тал вэл и"),
      ("и тал ли вэл а эм","ла","а тал ли вэл и")] do
    let response : Echo.Line := ⟨none,short.splitOn " "⟩
    requireCheck (expand [(old,request.splitOn " ")] now response ==
      some ⟨none,answer.splitOn " "⟩ && lesson.contains (request ++ "?"))
      s!"lost contrast or example: {request}"

open OwnObject Morphology in
private def checkOwner (report : String) : IO Unit := do
  let mut idx : Index := {}
  let mut tails := 0
  let mut sounds := 0
  for n in nounForms do
    for form in spellings do
      for edge in edges do
        let some e := readTail n form edge | throw (IO.userError s!"bad owner: {form}")
        tails := tails + 1
        let ws := n.word :: (form ++ edge)
        for cut in [:ws.length] do
          idx := idx.alter (heard ws cut) (fun prev => some (e :: prev.getD []))
          sounds := sounds + 1
  requireCheck (spellings.length == 107 && spellings.Nodup && edges.Nodup &&
    tails == 141240 && sounds == 527538 && idx.size == 462711) "revisit possessive inventory"
  let mut ambiguous := []
  for edge in edges do
    let mut bad := 0
    for n in nounForms do
      let target : Endpoint := ⟨n,some .localSubject,edge⟩
      let full := [n.word,extended] ++ edge
      let short := [n.word,possessivePrefix] ++ edge
      requireCheck (clear idx (heard full 0) target && (unwantedResemblance full).isNone &&
        (unwantedResemblance short).isNone) s!"unresolved full possessive: {full}"
      if !clear idx (heard short 0) target then
        bad := bad + 1
        requireCheck (!edge.isEmpty && clear idx (heard short edge.length) target)
          s!"one boundary insufficient: {short}"
    if bad > 0 then
      requireCheck (bad == nounForms.length) s!"recheck which nouns are affected: {edge}"
      ambiguous := ambiguous ++ edge
  requireCheck (ambiguous == ["эм","лим","эу","эла","им","оту","эна","эни","эт","ин","эн"] &&
    report.contains (String.intercalate ", " (ambiguous.map (fun x => "`" ++ x ++ "`"))) &&
    report.contains "141 240") "recheck the list of lost possessive boundaries"
  for w in [possessivePrefix,extended] do
    requireCheck (!reservedForms.contains w && !DialogueTrial.proposed.contains w &&
      !(reservedForms.map withoutSoundLength).contains (withoutSoundLength w) &&
      !DialogueTrial.canSplit (.ofList (reservedForms.map withoutSoundLength))
        (withoutSoundLength w) true) s!"possessive root collision {w}"
  let split := reservedForms.filter (fun w => w.startsWith possessivePrefix &&
    reservedForms.contains (w.drop possessivePrefix.length).toString)
  requireCheck (split.length == 19 && personal.all (fun s => split.contains (possessivePrefix ++ s)) &&
    extended == possessivePrefix ++ "сии") "recheck the new word splits"
  let old : EmotionalReplies.Turn := ⟨1,2,7⟩
  let now : EmotionalReplies.Turn := ⟨2,1,7⟩
  let mut count := 0
  let mut saved := 0
  for verb in [Voice.Verb.love,.see,.hear,.listen,.build,.know] do
    for phase in [Syntax.Phase.neutral,.starts,.stops] do
      for time in [Syntax.Time.implicit,.past,.present,.future] do
        for neg in [false,true] do
          for result in [false,true] do
            let pred : Voice.Predicate := ⟨verb,neg,phase,time,result,none⟩
            for marked in [false,true] do
              let n : NounForm := ⟨"мон",.singular⟩
              let body := Voice.predicateWords pred false ++
                (if marked then [Voice.patientMarker] else []) ++ [n.word]
              for q in [Particles.Question.neutral,.biased .confirm,.biased .deny] do
                let full := body ++ [extended,q.word]
                let short := body ++ [possessivePrefix,q.word]
                let expected : OwnObject.Clause := ⟨.pronoun .listener,pred,n,.localSubject,some q⟩
                requireCheck (OwnObject.parse (some .one) short == some expected &&
                  OwnObject.parse none ("а" :: full) == some expected &&
                  (OwnObject.parse none short).isNone && (OwnObject.parse (some .group) short).isNone &&
                  (OwnObject.parse (some .polite) short).isNone)
                  s!"lost actor or scope: {short}"
                count := count + 1
                let choice := shorten idx (some .one) full
                requireCheck (choice == (if ambiguous.contains q.word then none else some short))
                  s!"incorrect contraction: {full}"
                if choice.isSome then saved := saved + 1
                for a in [Particles.Answer.confirm,.deny] do
                  let target := {pred with negative := neg != (a == .deny)}
                  let reply := ["и"] ++ Voice.predicateWords target false ++ [n.word,possessivePrefix]
                  let r : OwnObject.Clause := ⟨.pronoun .speaker,target,n,.localSubject,none⟩
                  requireCheck (respond [(old,full)] now a == some r &&
                    respond [(old,short)] now a == some r && OwnObject.parse none reply == some r)
                    s!"lost local reference in answer: {reply}"
  IO.println s!"Own object: {tails} tails, {ambiguous}, {count} questions, {saved} shorter in joined speech"
  requireCheck (count == 1728 && saved == 576) "recheck the question inventory"
  let q := ["мил","мон","сул","эм"]
  let other := ["мил","мон","сулэ","эм"]
  let plural := ["мил","мон","сулээ","эм"]
  let yes := ["и","мил","мон","сул"]
  let no := ["и","ли","мил","мон","сул"]
  let some mine := OwnObject.parse (some .one) q | throw (IO.userError "missing own voice")
  for ws in [other,plural] do
    let some another := OwnObject.parse (some .one) ws | throw (IO.userError "missing owner")
    requireCheck (another.owner != mine.owner && heard ws 0 == heard q 0 &&
      heard ws 1 != heard q 1 && (respond [(old,ws)] now .confirm).isNone)
      "other voices incorrectly bound to the listener"
  for (a,reply) in [(Particles.Answer.confirm,yes),(.deny,no)] do
    let some c := OwnObject.parse none reply | throw (IO.userError "missing reply")
    requireCheck (respond [(old,q)] now a == some c &&
      (respond [(old,q),(old,other)] now a).isNone && (respond [(old,q)] old a).isNone &&
      (respond [(old,q)] ⟨2,1,8⟩ a).isNone && (respond [] now a).isNone)
      "question context missing or changed"
  let lesson ← IO.FS.readFile "../Обладание и передача.md"
  for (s,owner) in [("о мил мон сул",Owner.localSubject),
      ("о мил мон суло",.explicit (.pronoun .woman)),
      ("и мил мон сула",.explicit (.pronoun .listener)),
      ("ирам мил са сул",.localSubject),("ирам мил са сулэмэ",.explicit (.pronoun .neutralPlural))] do
    let some c := OwnObject.parse none (s.splitOn " ") | throw (IO.userError s)
    requireCheck (c.owner == owner && lesson.contains s) s!"lost ownership example: {s}"
  for w in personal ++ nounForms.map NounForm.word do
    for n in nounForms do
      let long := [w,"мил",n.word,extended]
      let short := [w,"мил",n.word,possessivePrefix]
      let some c := OwnObject.parse none long | throw (IO.userError s!"unparsed: {long}")
      requireCheck (c.owner == .localSubject && OwnObject.parse none short == some c &&
        shorten idx none long == some short && (String.join short).length + 3 == (String.join long).length &&
        (short.map vowelBeats).sum + 2 == (long.map vowelBeats).sum)
        s!"wrong shortened statement: {long}"
  for s in ["мон сул","мон сулсии","мил мон сул","о мил сул","о мил сии сул",
      "о мил мон сул и","о мил мон суло сул","а мил мон си сул","о мил мон сул эм эм",
      "мон сул сэ мил рэн о","и ми тэ а мил мон сул эт","и мил мон сул на а мил мон сул"] do
    requireCheck ((OwnObject.parse (some .one) (s.splitOn " ")).isNone) s!"unsupported scope: {s}"
  for s in ["о мил мон суло","о мил мон си о","эмэ мил са сулэмэ","мил мон сулсии эм",
      "мил мон сулсии лим","и мил мон сули"] do
    requireCheck ((shorten idx (some .one) (s.splitOn " ")).isNone) s!"unsafe owner deletion: {s}"

open Morphology WarmTurns in
private def checkOvertOwners : IO Unit := do
  let old : EmotionalReplies.Turn := ⟨7,13,9⟩
  let now : EmotionalReplies.Turn := ⟨13,7,9⟩
  let mut count := 0
  let mut declined := 0
  for v in [Voice.Verb.love,.see,.hear,.listen,.build,.know] do
    for time in [Syntax.Time.implicit,.past,.present,.future] do
      for neg in [false,true] do
        let p : Voice.Predicate := ⟨v,neg,.neutral,time,false,none⟩
        let body := Voice.predicateWords p false ++ ["мон"]
        for owner in Syntax.Person.all do
          for q in [Particles.Question.neutral,.biased .confirm,.biased .deny] do
            let expected : OwnedAction.Reading :=
              ⟨.pronoun .listener,p,⟨"мон",.singular⟩,.pronoun owner⟩
            let target : YesNoQuestions.Utterance := ⟨.owned expected,q⟩
            let short := body ++ [clearPossessiveForm owner,q.word]
            let marked := Voice.predicateWords p false ++ ["ас","мон","си",owner.clearWord,q.word]
            requireCheck (YesNoQuestions.parseAddressed (some .one) short == some target &&
              YesNoQuestions.parseAddressed (some .one) marked == some target &&
              YesNoQuestions.parse ("а" :: body ++ [possessiveForm owner,q.word]) == some target &&
              YesNoQuestions.parse target.render == some target && (YesNoQuestions.parse short).isNone)
              s!"lost overt subject or owner: {short}"
            count := count + 1
            let shifted := match owner with
              | .speaker => some Syntax.Person.listener
              | .listener => some Syntax.Person.speaker
              | .we | .exclusive | .youPlural | .polite => none
              | x => some x
            if shifted.isNone then declined := declined + 1
            for a in [Particles.Answer.confirm,.deny] do
              let result := answerOwnedTurn [(old,short)] now [a.word]
              if let some who := shifted then
                let full := ["и"] ++ (if neg != (a == .deny) then ["ли"] else []) ++
                  [v.word] ++ time.words ++ ["мон",clearPossessiveForm who]
                requireCheck (result == some full) s!"wrong voice or polarity: {short} {a.word}"
              else requireCheck result.isNone s!"unresolved group was guessed: {short}"
  let ws := ["мил","мон","сула","эм"]
  let history := [(old,ws)]
  requireCheck (count == 1872 && declined == 576 &&
    answerOwnedTurn history now ["ли"] == some ["и","ли","мил","мон","сули"] &&
    answerOwnedTurn [(old,["мил","мон","сули","эм"])] now ["ла"] == some ["и","мил","мон","сула"] &&
    answerOwnedTurn [(old,["мил","мон","си","ир","эм"])] now ["ла"] ==
      some ["и","мил","мон","си","ир"] &&
    (answerOwnedTurn history old ["ла"]).isNone && (answerOwnedTurn history ⟨13,7,10⟩ ["ла"]).isNone &&
    (answerOwnedTurn (history ++ history) now ["ла"]).isNone &&
    (answerOwnedTurn history now ["ла","ли"]).isNone)
    "overt possession dialogue or context regression"
  for bad in ["мил мон сул эм","мил мон сулсии эм","мил мон си эм","мил мон сула сули эм",
      "мил мон си а сула эм","мил мон си сул эм","мил мон си си эм"] do
    requireCheck ((YesNoQuestions.parseAddressed (some .one) (bad.splitOn " ")).isNone)
      s!"trial or malformed possessive in canon: {bad}"
  IO.println s!"Overt owners: {count} questions, {declined} need a group reference"

/- Rebuild the printed derivation, requiring a unique inverse meaning at
    every step. The linker is printed explicitly but is not a suffix. -/
open MorphemeSemantics in
private def dailyForm (base : String) (ops : List String) : Option String := do
  let mut word := base
  let mut linked := false
  guard (!ops.isEmpty)
  for s in ops do
    if s == "-л-" then
      guard (!linked)
      linked := true
      continue
    let op ← if s == "долгота" then some Operator.superlative
      else if s.startsWith "-" then Operator.fromSuffix (s.drop 1).toString else none
    let needsLink := op == .affectionate && word.toList.getLast?.any Lexicon.vowels.contains
    guard (linked == needsLink)
    let (next, _) ← derive word op
    linked := false
    word := next
  if linked then none else some word

private def checkDailyWords : IO Unit := do
  let doc ← IO.FS.readFile "../Слова на каждый день.md"
  let mut entries := []
  let mut phrases := []
  let mut lines := 0
  for line in doc.splitOn "\n" do
    if line.startsWith "> **`" then
      let some cell := (line.splitOn "**")[1]? | throw (IO.userError line)
      let _ ← wordsOf "daily example" cell false
      lines := lines + 1
    if !line.startsWith "| " || line.startsWith "| Русский " || line.startsWith "| ---" then continue
    match (line.splitOn "|").map (·.trimAscii.toString) with
    | ["", _, cell, _, parts, ""] =>
      let [w] ← wordsOf "daily word" cell false | throw (IO.userError line)
      let base :: ops := ((parts.drop 1).dropEnd 1).toString.splitOn " "
        | throw (IO.userError line)
      let some word := dailyForm base ops | throw (IO.userError s!"bad derivation: {line}")
      requireCheck (word == w && hasSyllableShape w && fitsRepeatMarks w) line
      entries := w :: entries
    | ["", _, cell, _, ""] =>
      let ws ← wordsOf "daily phrase" cell false
      let some phrase := Morphology.readNounPhrase ws | throw (IO.userError line)
      requireCheck (phrase.words == ws && phrase.adjectives.length == 1 &&
        (MorphemeSemantics.NounPhrase.adjectiveMeanings phrase).isSome &&
        (MorphemeSemantics.meaningOfLexeme phrase.noun.word).isSome) line
      phrases := ws :: phrases
    | _ => throw (IO.userError s!"malformed daily entry: {line}")
  requireCheck (entries.length == 137 && entries.eraseDups.length == entries.length &&
    phrases.length == 40 && phrases.eraseDups.length == phrases.length && lines == 21)
    s!"daily coverage: {entries.length} words, {phrases.length} phrases, {lines} examples"
  for (base, ops) in [("ари", ["-ун"]), ("вим", ["-л-", "-ун"]), ("ил", ["-ри"]),
      ("мэу", ["-ри", "-ам", "-ам"]), ("ко", ["-л-"]), ("мит", ["-ам"])] do
    requireCheck (dailyForm base ops).isNone s!"invalid chain accepted: {base} {ops}"
  IO.println s!"Daily vocabulary: {entries.length} words, {phrases.length} phrases, {lines} examples"

open ObjectLocations in
private def checkWhere (roots : List String) (cup onTable spoon bowl : List String) : IO Unit := do
  let names := stock.toList.filter canonical ++ roots
  let inventory := Std.HashSet.ofList names
  let accepted : NounTest := inventory.contains
  let back := fun qs ans => (recover accepted qs ans).map Fact.full
  let inBowl := ["ин","сув"]
  requireCheck (back [cup] onTable == some ["пулэ","ри","ба","тул"] &&
    back [spoon] bowl == some ["вэс","ри","ин","сув"] &&
    back [spoon] inBowl == some ["вэс","ри","ин","сув"] &&
    back [spoon] onTable == some ["вэс","ри","ба","тул"] &&
    back [cup] ["тул"] == some ["пулэ","ри","ин","тул"] &&
    back [cup,spoon] onTable == none && back [spoon,cup] bowl == none &&
    back [] bowl == none && back [spoon,[]] bowl == none &&
    back [[],spoon] bowl == none && back [spoon,["эмбо","а","ри"]] bowl == none &&
    (recover canonical [spoon] bowl).isNone) "object reference, contact or trial leak"
  for bad in [[], ["ин"], ["ба","ба"], ["куа","тул"], ["эн","тул"], ["мо"],
      ["ни","сув","ло"], ["ин","сув","ба","тул"]] do
    requireCheck (back [spoon] bad == none) s!"invalid location {bad}"
  let times : List Syntax.Time := [.implicit,.past,.present,.future]
  let positions : List Position := [.inside,.onTop,.above,.below]
  let mut total := 0
  for subject in roots do
    for time in times do
      let q : Topic := ⟨subject,time⟩
      for landmark in roots do
        for p in positions do
          let f : Fact := ⟨q,p,landmark⟩
          let full := f.full
          let short := compact accepted [q.ask] full
          requireCheck (short == f.short && recover accepted [q.ask] short == some f &&
            short.length == (if p == .inside then 1 else 2) &&
            wordCost short < wordCost full && (String.join short).length < (String.join full).length &&
            compact accepted [q.ask,q.ask] full == short &&
            compact accepted [] full == full) s!"location roundtrip {full}"
          for other in times do
            if time == other then continue
            let wrong := {q with time := other}
            requireCheck (compact accepted [wrong.ask] full == full &&
              compact accepted [q.ask,wrong.ask] full == full &&
              back [wrong.ask,q.ask] short == none) s!"wrong time in {full}"
          total := total + 1
  -- Same rules, no trial roots. Read the actual Obsidian examples.
  let note ← IO.FS.readFile "../Слова на каждый день.md"
  let mut examples : List Fact := []
  for line in note.splitOn "\n" do
    if !line.startsWith "> **`эмбо " then continue
    let [_, question, _, brief, _, full, _] := line.splitOn "`" | throw (IO.userError line)
    let qs := [((question.dropEnd 1).toString.splitOn " ")]
    let reply := (brief.dropEnd 1).toString.splitOn " "
    let some fact := readFull canonical (full.splitOn " ") | throw (IO.userError line)
    requireCheck (compact canonical qs fact.full == reply && recover canonical qs reply == some fact)
      s!"dictionary answer {line}"
    examples := fact :: examples
  let pairs := examples.eraseDups.length
  requireCheck (pairs == 6 && pairs == examples.length && total == 1024) "location coverage"
  -- One subject, all tenses for corrections, one default-present question.
  -- Build both indexes from successful parses, never from expected translations.
  let q : Topic := ⟨"со",.implicit⟩
  let qs := [q.ask]
  let mut fullOnly : Index := {}
  let mut shortOnly : Index := {}
  -- Compare the same 1,904 standalone present facts three ways. A retained
  -- pause isolates the marked suffix from the identical subject and copula.
  let mut unmarked : Std.HashSet String := {}
  let mut paused : Std.HashSet String := {}
  let mut explicitNow : Std.HashSet String := {}
  for n in names do
    for p in positions do
      for t in times do
        let f : Fact := ⟨{q with time := t}, p,n⟩
        let some r := readFull accepted f.full | throw (IO.userError s!"unparsed {f.full}")
        requireCheck (r == f) s!"full reading {f.full}"
        fullOnly := fullOnly.alter (heard f.full) (fun hits => some (r :: hits.getD []))
      let f : Fact := ⟨q,p,n⟩
      requireCheck (f.full == [q.subject,"ри"] ++ f.marked &&
        f.explicitTime.meaning == f.meaning) s!"pause or tense changed {f.full}"
      unmarked := unmarked.insert (heard f.full)
      paused := paused.insert (heard f.marked)
      explicitNow := explicitNow.insert (heard f.explicitTime.full)
      for ws in [f.short,f.marked].eraseDups do
        let some r := recover accepted qs ws | throw (IO.userError s!"unparsed {ws}")
        requireCheck (r == f) s!"short reading {ws}"
        shortOnly := shortOnly.alter (heard ws) (fun hits => some (r :: hits.getD []))
  let conflicts := fun (idx : Index) =>
    idx.toList.filterMap fun (k,fs) => if (fs.map Fact.meaning).eraseDups.length > 1 then some k else none
  let risky := ["ил","илам","или","илиам","ир","ирам","иру","ируам"]
  let expected := heard ["со","ри","ни","кам"] :: risky.map (fun n => heard ["со","ри","ин",n])
  let longConflicts := conflicts fullOnly
  let presentFacts := names.length * positions.length
  requireCheck (unmarked.size + expected.length == presentFacts &&
    paused.size == presentFacts && explicitNow.size == presentFacts)
    "revisit the pause and explicit-time alternatives"
  IO.println s!"Present locations: plain {unmarked.size}, retained pause {paused.size}, explicit time {explicitNow.size}"
  requireCheck (conflicts shortOnly == ["никам"] && longConflicts.length == expected.length &&
    expected.all longConflicts.contains && names.length == 476 &&
    shortOnly.size == 2379 && fullOnly.size == 7607) s!"revisit location collisions {longConflicts}"
  let mut both := fullOnly
  for (k,fs) in shortOnly do
    both := both.alter k (fun hits => some (fs ++ hits.getD []))
  requireCheck (both.size == fullOnly.size + shortOnly.size) "full / short overlap"
  let mut words := 0
  let mut letters := 0
  let mut beats := 0
  let mut shortLetters := 0
  let mut shortBeats := 0
  for n in names do
    for p in positions do
      let f : Fact := ⟨q,p,n⟩
      let pick := suggest accepted qs both f
      let standalone := suggest accepted [] fullOnly f
      let expectedShort := match p,n with
        | .inside,"никам" => f.marked
        | .below,"кам" => f.explicitTime.full
        | _,_ => f.short
      let risk := expected.contains (heard f.full)
      requireCheck (pick == some expectedShort &&
        standalone == some (if risk then f.explicitTime.full else f.full))
        s!"unsafe or excessive answer {f.full}, {pick}, {standalone}"
      let some answer := pick | throw (IO.userError "missing spoken answer")
      words := words + answer.length
      letters := letters + (String.join f.full).length
      beats := beats + wordCost f.full
      shortLetters := shortLetters + (String.join answer).length
      shortBeats := shortBeats + wordCost answer
  requireCheck (words == 3336 && letters == 21992 && beats == 10776 &&
    shortLetters == 13432 && shortBeats == 6496) "recheck answer costs in the reference"
  IO.println s!"Location costs: {names.length * 16}/{words} words, {letters}/{shortLetters} letters, {beats}/{shortBeats} beats"
  let water : Fact := ⟨q,.inside,"ил"⟩
  requireCheck ((suggest accepted qs {} water).isNone &&
    (suggest (fun _ => false) qs both water).isNone &&
    heard water.full == heard ["со","ри","ни","ил"] &&
    heard water.explicitTime.full != heard ["со","ри","лэ","ни","ил"]) "location safety"
  IO.println s!"Object locations: {pairs} active dialogues, {total} trial facts, {names.length} nouns, {shortOnly.size} short and {fullOnly.size} full sound keys"

open MorphemeSemantics in
private def checkCare (doc : String) (previous : List String) : IO Unit := do
  let verbs := ["вэма","сивэ"]
  let pad := "лэсу"
  let newForms := verbs.flatMap verbFamily ++ [pad,pad ++ Morphology.pluralSuffix,
    Morphology.affectionateForm pad]
  requireCheck (newForms.length == 29 && newForms.all (fun w => hasSyllableShape w &&
    fitsRepeatMarks w && (unwantedResemblance [w]).isNone)) "care: phonology"
  for loss in [false,true] do
    let norm := if loss then withoutSoundLength else id
    let old := Std.HashSet.ofList (previous.map norm)
    let extended := Std.HashSet.ofList ((previous ++ newForms).map norm)
    requireCheck (extended.size == old.size + newForms.length) s!"care: form collision, {loss}"
    for w in newForms do
      requireCheck (!canSplit old (norm w) loss) s!"care: previous words spell {w}, {loss}"
    for n in verbs ++ [pad,Morphology.affectionateForm pad] do
      requireCheck (!canSplit extended (norm n) loss) s!"care: split in {n}, {loss}"
    for w in old do
      if !canSplit old w loss then
        requireCheck (!canSplit extended w loss) s!"care: new segmentation of {w}, {loss}"
  requireCheck (stock.contains "мэви" && stock.contains "и" && "мэв" ++ "и" == "мэви")
    "care: recheck discarded stem"
  let [_,tail] := doc.splitOn "### У врача" | throw (IO.userError "care glossary")
  let part := (tail.splitOn "### ").headD ""
  let mut entries := []
  let mut turns := []
  for line in part.splitOn "\n" do
    if line.startsWith "> **`" then
      let some t := (line.splitOn "`")[1]? | throw (IO.userError line)
      turns := turns ++ [(t.dropEnd 1).toString.splitOn " "]
    if !line.startsWith "| " || !line.contains "`" then continue
    let ["",_,cell,_,analysis,""] := (line.splitOn "|").map (·.trimAscii.toString)
      | throw (IO.userError line)
    let ["",word,""] := cell.splitOn "`" | throw (IO.userError line)
    if !verbs.contains word && word != pad then
      let ["",chain,""] := analysis.splitOn "`" | throw (IO.userError line)
      let base :: ops := chain.splitOn " " | throw (IO.userError line)
      requireCheck (verbs.contains base && !ops.isEmpty) line
      let mut meaning : AnyMeaning := ⟨.verb,.verbRoot base⟩
      let mut form := base
      for affix in ops do
        let some op := Operator.fromSuffix (affix.drop 1).toString | throw (IO.userError line)
        let some composed := op.apply meaning | throw (IO.userError line)
        form := op.form form
        meaning := composed
        requireCheck (affix.startsWith "-" && newForms.contains form) line
      requireCheck (form == word) line
    entries := word :: entries
  requireCheck (entries.length == 11 && entries.eraseDups.length == entries.length &&
    ["вэмаурам","лэсу","сивэри","сивэас"].all entries.contains) "care coverage"
  let doctor := Operator.agent.form "вэма"
  requireCheck (previous.contains "ур" && doctor == "вэма" ++ "ур" &&
    canSplit (Std.HashSet.ofList (previous ++ newForms)) doctor false)
    "care: review the boundary between the verb and ур"
  let facility := Operator.location.form "вэма"
  let localNoun := fun w => w == pad || (newForms.contains w && !verbs.contains w &&
    w != Morphology.affectionateForm pad) || ObjectLocations.canonical w
  let [whereQ,place,ask,yes] := turns | throw (IO.userError "care dialogue")
  let some fact := ObjectLocations.recover localNoun [whereQ] place
    | throw (IO.userError "missing medical place")
  requireCheck (fact.full == [doctor,"ри","ин",facility] && part.contains (String.intercalate " " fact.full) &&
    ask == [doctor,"сум",pad,"эм"] && yes == ["ла"]) "care dialogue"
  let pilot ← IO.FS.readFile "../Корпус/Бенчмарк PUD.md"
  let [_,excerpt] := pilot.splitOn "### Позиция 101" | throw (IO.userError "pilot 101")
  let some quoted := (excerpt.splitOn "`")[3]? | throw (IO.userError "missing quote")
  let [intro,denial,rest] := quoted.splitOn ". " | throw (IO.userError "pilot segments")
  let [group,speaker] := rest.splitOn "», " | throw (IO.userError "pilot attribution")
  let some tools := dailyForm "ко" ["-ас","-ам"] | throw (IO.userError "tools")
  let doctors := Operator.plural.form doctor
  let injection := Operator.stateProcess.form "сивэ"
  requireCheck (intro == "«том ри " ++ tools && denial == doctors ++ " ли сум том" &&
    speaker == "‹Mailis› мит ло ка." && (quoted.splitOn " ").length == 19) "pilot frame"
  let some pair := GroupRestriction.parse localNoun (group.splitOn " ")
    | throw (IO.userError "missing common focus")
  requireCheck (pair.holder == .neutralPlural && pair.first == pad && pair.second == injection &&
    pair.words true == group.splitOn " " && withoutSoundLength pair.holder.word == Syntax.Person.neutral.word &&
    withoutSoundLength pair.holder.clearWord != Syntax.Person.neutral.word) "care referent or item"
  let groups := [((intro.drop 1).toString.splitOn " "),denial.splitOn " ",group.splitOn " ",["мит","ло","ка"]]
  requireCheck (wordCost groups.flatten == 27 && (groups ++ turns).all (fun ws =>
    ws.all (fun w => stock.contains w || entries.contains w) && (unwantedResemblance ws).isNone))
    "care words or cost"
  let sample := ["и","сум","тэ","ил","на","вус","эт","бу"]
  let ownership ← IO.FS.readFile "../Обладание и передача.md"
  requireCheck (ownership.contains (String.intercalate " " sample) &&
    GroupRestriction.parse ObjectLocations.canonical sample == some ⟨.speaker,"ил","вус"⟩)
    "supplies sample"
  for bad in [["и","сум","ил","на","вус","бу"],["и","сум","тэ","ил","бу","на","вус","эт"],
      ["и","сум","тэ","ил","на","ил","эт","бу"],["и","сум","тэ","ил","эу","вус","эт","бу"],
      ["и","сум","тэ","ил","на","мо","эт","бу"],sample ++ ["бу"],sample.dropLast] do
    requireCheck (GroupRestriction.parse localNoun bad).isNone s!"unsupported common focus {bad}"
  IO.println s!"Care: {newForms.length} trial forms, {entries.length} glossary entries, {previous.length} prior forms, PUD 101"

/- These proposals stay outside Morphology.nouns and the active parser.
   Check families together, including the effect on previously intact words. -/
private def checkBreakfast : IO Unit := do
  let doc ← IO.FS.readFile "../Деривация.md"
  let [_, tail] := doc.splitOn "### За столом" | throw (IO.userError "missing breakfast")
  let part := (tail.splitOn "### ").headD ""
  let mut roots := []
  let mut turns := []
  for line in part.splitOn "\n" do
    if line.startsWith "| " && line.contains "`" then
      let ["", _, _, base, plural, address, _, ""] := (line.splitOn "|").map (·.trimAscii.toString)
        | throw (IO.userError line)
      let n := ((base.drop 1).dropEnd 1).toString
      let quote := fun (s : String) => "`" ++ s ++ "`"
      requireCheck (base == quote n && plural == quote (n ++ Morphology.pluralSuffix) &&
        address == quote (Morphology.affectionateForm n)) line
      roots := n :: roots
    if line.startsWith "> **`" then
      let some text := (line.splitOn "`")[1]? | throw (IO.userError line)
      turns := turns ++ [((text.dropEnd 1).toString.replace "," "").splitOn " "]
  let existing := Morphology.reservedForms.eraseDups ++ DialogueTrial.proposed
  let nouns := roots.flatMap fun n => [n, n ++ Morphology.pluralSuffix, Morphology.affectionateForm n]
  let adj := "мэлэ"
  let degree := Morphology.superlative adj
  let quality := adj ++ Morphology.qualitySuffix
  let family := nouns ++ [adj, degree, quality, quality ++ Morphology.pluralSuffix,
    adj ++ Morphology.mannerSuffix]
  requireCheck (roots.length == 8 && family.all (fun w => hasSyllableShape w && fitsRepeatMarks w &&
    (unwantedResemblance [w]).isNone)) "breakfast forms"
  for loss in [false, true] do
    let norm := if loss then withoutSoundLength else id
    let old := Std.HashSet.ofList (existing.map norm)
    let extended := Std.HashSet.ofList ((existing ++ family).map norm)
    let distinct := if loss then family.erase degree else family
    requireCheck (extended.size == old.size + distinct.length &&
      ((norm adj == norm degree) == loss)) "breakfast collision"
    requireCheck (!canSplit extended (norm adj) loss && !canSplit extended (norm degree) loss)
      "unexpected split in the tactile adjective"
    for n in roots do
      for w in [n, Morphology.affectionateForm n] do
        requireCheck (!canSplit extended (norm w) loss) s!"breakfast split {w}, loss={loss}"
      -- Every plural also has the lexical cut noun | ам. Keep that fact visible.
      let pl := norm (n ++ Morphology.pluralSuffix)
      requireCheck (canSplit extended pl loss && !canSplit (extended.erase (norm n)) pl loss)
        s!"plural cut without the noun: {n}"
    for w in old do
      if !canSplit old w loss then
        requireCheck (!canSplit extended w loss) s!"new cut in old word {w}, loss={loss}"
  let plural := "пува" ++ Morphology.pluralSuffix
  let tea := "нэпу"
  let first := ["том", "ри", adj, plural, "си", "‹France›"]
  let more := ["мо", "ролу", "ву", "том", "виу"]
  let drink := ["мо", "нум", tea]
  -- The quoted name and the relation to the country are outside this model.
  requireCheck (roots.contains "пува" && roots.contains tea &&
    part.contains ("`" ++ degree ++ " пува`") &&
    part.contains ("`" ++ String.intercalate ". " ([first,more,drink].map (String.intercalate " ")) ++ ".`"))
    "check the roll and tea example"
  for ws in [first.dropLast, more, drink] do
    requireCheck (ws.all (fun w => stock.contains w || family.contains w) &&
      (unwantedResemblance ws).isNone) s!"unavailable food expression {ws}"
  for (discarded, split) in [("мэна", ["мэн","а"]), ("поми", ["пом","и"]), ("пэлу", ["пэ","лу"])] do
    requireCheck (String.join split == discarded && split.all (fun w => stock.contains w || roots.contains w))
      s!"recheck tentative split: {discarded}"
  let [offer, yes, cup, onTable, spoon, bowl, passBread] := turns
    | throw (IO.userError "missing breakfast turns")
  for ws in turns do
    requireCheck (ws.all (fun w => stock.contains w || roots.contains w) &&
      (unwantedResemblance ws).isNone) s!"breakfast words {ws}"
  requireCheck (offer == ["ми","мупу","эм"] && yes == ["ла","малу"] &&
    passBread == ["мо","му","пом","куа","и"] &&
    sharedVowelBoundaries ["ми","пулэ","эм"] == [("пулэ","эм")]) "breakfast request"
  checkCare doc (existing ++ family)
  checkWhere roots cup onTable spoon bowl
  IO.println s!"Breakfast trial: {existing.length} previous forms, {family.length} candidates, {turns.length} lines"

open ModalReplies in
private def checkModalReplies : IO Unit := do
  let old : EmotionalReplies.Turn := ⟨7,8,2⟩
  let now : EmotionalReplies.Turn := ⟨8,7,2⟩
  let times := [Syntax.Time.implicit,.past,.present,.future]
  let neg := fun b => if b then ["ли"] else []
  let mut count := 0
  for op in [Modality.Operator.desire,.ability,.permission,.obligation,.attempt] do
    for outer in [false,true] do
      for inner in [false,true] do
        for above in times do
          for below in times do
            let mid := [op.word] ++ above.words ++ neg inner ++ ["бис"] ++ below.words
            for actor in [[],["а"]] do
              for marker in ["эм","лам","лим"] do
                let ws := actor ++ neg outer ++ mid ++ ["и",marker]
                let past := [(old,ws)]
                for answer in [Particles.Answer.confirm,.deny] do
                  let short := [answer.word]
                  let full := ["и"] ++ neg (if answer == .confirm then outer else !outer) ++ mid ++ ["а"]
                  let some c := expand past now false short | throw (IO.userError s!"unhandled {ws}")
                  requireCheck (c.render == full && compact past now false full == some short &&
                    wordCost short < wordCost full && written short < written full)
                    s!"modal scope changed {ws} {short} {c.render}"
                  for before in [true,false] do
                    let long := Thanks.line before full
                    let brief := Thanks.line before short
                    requireCheck (Thanks.shorten [(old,[ws])] now false long == some brief &&
                      Thanks.restore past now false brief == some long)
                      s!"misplaced thanks {ws} {brief}"
                  count := count + 1
  IO.println s!"Modal turns: {count} scope and time checks"
  requireCheck (count == 3840) "incomplete modal matrix"
  let water := ["ми","ил","эм"]
  let negative := "ли" :: water
  let refusal := [["малу"],["и","ли","ми","ил"]]
  let shorten := fun variants => Thanks.shorten [(old,variants)] now false refusal
  requireCheck (shorten [water, "а" :: water] == some [["малу"],["ли"]] &&
    shorten [negative] == some [["малу"],["ла"]] &&
    (shorten []).isNone && (shorten [water,negative]).isNone &&
    (shorten [water,["?"]]).isNone && (shorten [water,["ми","но","эм"]]).isNone)
    "gratitude cannot disambiguate a question"
  for bad in [[],[["малу"]],[["малу","ли"]],[["малу"],[]],[["малу"],["малу"]],
      [["ли"],["и","ми","нум"]],[["ли"],["малу"],["и","ми","нум"]],
      [["ла"],["ли"]],[["мали"],["ла"]],[["ла"],["малу","и","ми","нум"]]] do
    requireCheck ((Thanks.restore [(old,water)] now false bad).isNone &&
      (Thanks.shorten [(old,[water])] now false bad).isNone) s!"lost continuation {bad}"
  for (full,brief,n) in [(["и","ми","ил","малу"],["ла","малу"],5),
                         (refusal.flatten,["малу","ли"],6)] do
    requireCheck ((full.map syllableCount).sum == n && (brief.map syllableCount).sum == 3 &&
      (brief.map closedSyllableCount).sum == 0 && written brief < written full &&
      sharedVowelBoundaries full == [("ми","ил")] && sharedVowelBoundaries brief == [] &&
      (unwantedResemblance brief).isNone) s!"unexpected sound cost {brief}"
  let shared := ["ми","тэ","и","ри","тоу","эт","эм"]
  let history := [(old,shared)]
  let yes := ["ла"]
  for stale in [old,⟨8,7,3⟩,⟨9,7,2⟩,⟨8,9,2⟩] do
    requireCheck (expand history stale true yes).isNone "stale or different interlocutor"
  for past in [[],history ++ history,history ++ [(old,["?"])]] do
    requireCheck (expand past now true yes).isNone "unknown or multiple questions"
  for invalid in [[],["малэ"],["ла","ли"],["ла","малу"],["ла","ла"]] do
    requireCheck (expand history now true invalid).isNone "answer was not a single polarity word"
  requireCheck ((expand history now false yes).isNone &&
    (expand [(old,["ми","ри","воу","эм"])] now false yes).isNone &&
    (compact history now true ["и","ми","ри","тоу"]).isNone) "deictic or embedded subject lost"
  for bad in ["ми би имэ эм","ми би ии эм","авэ ми нум эм","ми эм","ми нум","ми тэ эт эм",
      "ми тэ и мэло тэ а ли роки эт эт эм","ми би и и эм","ми би и ла эм"] do
    requireCheck (expand [(old,bad.splitOn " ")] now true yes).isNone s!"unsupported {bad}"
  for (question,full) in [
      ("ми би сии эм","и ми би сии"),
      ("ми тэ и мил а эт эм","и ми тэ а мил и эт"),
      ("ми тэ и му ил куа а эт эм","и ми тэ а му ил куа и эт"),
      ("ми тэ и ли лип би а эт эм","и ми тэ а ли лип би и эт"),
      ("ми тэ и пи а на ли би а эт эм","и ми тэ а пи и на ли би и эт"),
      ("ми тэ и ри ув лик эн а эт эм","и ми тэ а ри ув лик эн и эт"),
      ("ми ув лик эн и там эм","и ми ув лик эн а там"),
      ("ми ри ин тив эм","и ми ри ин тив"),
      ("ми ролу ки лу ка эм","и ми ролу ки лу ка"),
      ("ми бис ло бис и эм","и ми бис ло бис а"),
      ("тиа ми тэ и роки лу эт эм","и тиа ми тэ а роки лу эт")] do
    let past := [(old,question.splitOn " ")]
    let target := full.splitOn " "
    requireCheck ((expand past now false yes).map Modality.Clause.render == some target &&
      compact past now false target == some yes) s!"role or scope in {question}"
  for wrong in ["и ми ки","и ли ми ки","и ми ли ки лу","и ми ли роки","и ми ки ка"] do
    requireCheck (compact [(old,["ми","ли","ки","эм"])] now false (wrong.splitOn " ")).isNone
      s!"lossy short answer {wrong}"

open ModalReplies in
private def checkModalTable : IO Unit := do
  let doc ← IO.FS.readFile "../Чувства и короткая речь.md"
  let [_,tail] := doc.splitOn "### Когда отвечаешь на «хочешь?»"
    | throw (IO.userError "missing modal answers")
  let mut count := 0
  for line in (tail.splitOn "\n#").headD "" |>.splitOn "\n" do
    if !line.startsWith "| `" then continue
    let ["",ask,pos,neg,""] := (line.splitOn "|").map (·.trimAscii.toString)
      | throw (IO.userError line)
    let ws ← wordsOf "modal" ask false
    let past : WarmTurns.History := [(⟨1,2,3⟩,ws)]
    let now : EmotionalReplies.Turn := ⟨2,1,3⟩
    for (a,cell) in [("ла",pos),("ли",neg)] do
      let full ← wordsOf "modal" cell false
      requireCheck (ask.endsWith "?`" && cell.endsWith ".`" &&
        (expand past now true [a]).map Modality.Clause.render == some full &&
        compact past now true full == some [a]) s!"table disagrees with modal scope: {line}"
      count := count + 1
  requireCheck (count == 10) "missing modal table answer"
  let modal ← IO.FS.readFile "../Модальность.md"
  for (ws,full) in [(["ли","лип","ки","эм"],["и","ли","лип","ки"]),
                   (["лип","ли","ки","эм"],["и","лип","ли","ки"])] do
    let turns : WarmTurns.History := [(⟨1,2,3⟩,ws)]
    requireCheck (modal.contains ("`" ++ String.intercalate " " ws ++ "?`") &&
      (expand turns ⟨2,1,3⟩ false ["ла"]).map Modality.Clause.render == some full &&
      (YesNoQuestions.parse ("а" :: ws.dropLast)).isNone) "missing neutral modal question marker"

open DesireSpeech ModalReplies in
private def checkHeardDesires (matches' : List (List String)) : IO Unit := do
  let old : EmotionalReplies.Turn := ⟨7,8,2⟩
  let now : EmotionalReplies.Turn := ⟨8,7,2⟩
  let hearing := fun b cut => matches'.filter (competes ⟨question b,cut⟩)
  requireCheck (matches'.length == 19 && matches'.all (fun ws => (readDesire ws).isSome))
    "recheck object hearing set"
  for v in ["би","пи","бис"] do
    let body := [v,"и"]
    let full := ["и","ми",v,"а"]
    let alone := question body
    let all := hearing body 0
    let separated := hearing body 2
    let plural := question [v,"имэ"]
    let agreement := fun variants => compactHeard [(old,variants)] now false full
    requireCheck (all.length == (if v == "бис" then 2 else 5) &&
      separated.length == 2 && separated.contains alone && separated.contains (question [v,"ии"]) &&
      hearing [v,"имэ"] 0 == [plural] && agreement [alone] == some ["ла"] &&
      (agreement all).isNone && (agreement separated).isNone &&
      (agreement [alone,["?"]]).isNone && (agreement [plural]).isNone &&
      (compactHeard [(old,[alone]),(old,[alone])] now false full).isNone)
      s!"lost distinction between singular and group with {v}"
    -- Only if both people consistently choose clear plurals can и
    -- be assumed to exclude ии. Keep every other competitor.
    let clear := fun ws => !(ws.contains "ии" || ws.contains "ээ")
    requireCheck (agreement (separated.filter clear) == some ["ла"] &&
      (agreement (all.filter clear)).isSome == (v == "бис"))
      s!"unexpected result under clear plurals {v}"
    if v == "бис" then continue
    let marked := hearing [v,"ас","и"] 0
    requireCheck (marked.length == 2 && (agreement marked).isNone &&
      agreement (marked.filter clear) == some ["ла"] &&
      agreement [alone,question [v,"ас","и"]] == some ["ла"])
      s!"the marker does not recover number {v}"

open DesireSpeech in
private def checkDesireSpeech : IO Unit := do
  let cases := [["пиур"],["пиурам"],["пи","ур"],["пи","урам"]] ++
    ["би","бис"].flatMap (fun v => [[v,"мон"],[v,"сим","мон"],[v,"мэли","мон"]])
  let deliveries := cases.flatMap (fun b => options b true)
  let keys := Std.HashSet.ofList (deliveries.map (fun d => ModalSpeech.profile d.words))
  let objectCases := ["би","пи","бис"].flatMap (fun v =>
    [[v,"и"],[v,"имэ"]] ++ if v == "бис" then [] else [[v,"ас","и"]])
  let objectKeys := Std.HashSet.ofList (objectCases.map (ModalSpeech.profile ∘ question))
  let objects := (ModalSpeech.nouns.flatMap (fun n =>
    [n] :: Morphology.adjectives.map (fun d => [d,n]))) ++
    ((Syntax.Person.all.flatMap (fun p => [p.word,p.clearWord])).eraseDups.map (fun w => [w]))
  -- Filter by the first necessary condition of competes. Do not drop a
  -- matching form merely because a parser does not support it.
  let mut rivals := []
  let mut objectRivals := []
  let mut count := 0
  for v in [""] ++ Morphology.verbs do
    for obj in [] :: objects do
      let bodies := if obj.isEmpty then (if v.isEmpty then [] else [[v],["тэ",v,"эт"]])
        else if v.isEmpty then [obj] else
          [v :: obj, v :: Voice.patientMarker :: obj, ["тэ",v] ++ obj ++ ["эт"]]
      for b in bodies do
        let ws := question b
        count := count + 1
        let key := ModalSpeech.profile ws
        if keys.contains key then rivals := ws :: rivals
        if objectKeys.contains key then objectRivals := ws :: objectRivals
  checkHeardDesires objectRivals
  requireCheck (count == 592055 && keys.size == 22 && rivals.length == 26 &&
    rivals.all (fun ws => (readDesire ws).isSome)) "desire rivals changed"
  for b in cases do
    let ws := question b
    let some c := readDesire ws | throw (IO.userError s!"missing reading {ws}")
    requireCheck (YesNoQuestions.parseAddressed none ws == none &&
      YesNoQuestions.parse ("а"::ws) == some ⟨.modal c,.neutral⟩ &&
      wordCost ("а"::ws) == wordCost ws + 1) s!"addressed question {ws}"
    let collide := b.length == 2 && b.head? == some "пи" || b.contains "сим"
    for pause in [false,true] do
      let chosen := recommend rivals b pause
      if b.length == 1 then
        requireCheck chosen.isNone s!"cannot pause inside {b}"
        continue
      let some d := chosen | throw (IO.userError s!"unresolved {b} {pause}")
      let expected := if collide && !pause then question (b.take 1 ++ ["ас"] ++ b.drop 1) else ws
      requireCheck (d.words == expected && d.suffix == (if collide && pause then b.length else 0)
        && safe rivals c d && wordCost d.words == wordCost ws + (if collide && !pause then 1 else 0))
        s!"unexpected delivery {d.words} {d.suffix} for {b}"
  for (x,y) in [(["пиур"],["пи","ур"]),(["пиурам"],["пи","урам"]),
      (["би","сим","мон"],["бис","сим","мон"])] do
    let some a := readDesire (question x) | throw (IO.userError "missing first reading")
    let some b := readDesire (question y) | throw (IO.userError "missing second reading")
    requireCheck (a.formula != b.formula && competes ⟨question x,0⟩ (question y))
      s!"lost ambiguous pair {x}, {y}"
  requireCheck ((recommend [] ["пи","ур"] true).isNone &&
    (recommend rivals ["неизвестно"] true).isNone) "unsupported desire"
  let clear := question ["би","мон"]
  let some heard := readDesire clear | throw (IO.userError "missing hearing question")
  let unknown := [String.join clear]
  requireCheck ((readDesire unknown).isNone && competes ⟨clear,0⟩ unknown &&
    !safe (unknown :: rivals) heard ⟨clear,0⟩) "unsupported rival cannot confirm meaning"
  IO.println s!"Desire: {count} surfaces, {rivals.length} rival questions, {keys.size} joined profiles"

def main : IO Unit := do
  checkModalTable
  checkModalReplies
  checkDesireSpeech
  checkBreakfast
  checkDailyWords
  let report ← IO.FS.readFile "../Ревизия языка.md"
  checkOvertOwners
  checkOwner report
  checkPermission report
  checkSpeechObjects report
  checkConversationModel
  checkWarmExamples
  checkClearFeelings
  checkEcho
  checkContexts
  checkNumberSpeech report
  checkHeardAnswers report
  checkFamilies
  checkDialogues report
  requireCheck (candidates.length == 2 * actions.length * Morphology.nouns.length &&
    !candidates.isEmpty && candidates.all (fun a => readFullName (fullName a) == some a))
    "missing candidates or invalid relative phrase"
  for reply in ["ла","ли"] do
    let bare := [reply, "а", "эм"]
    let marked := reply :: WarmTurns.prompt
    requireCheck (wordCost bare == wordCost marked && (sharedVowelBoundaries marked).isEmpty &&
      sharedVowelBoundaries bare == (if reply == "ла" then [("ла","а")] else []))
      s!"recheck boundary after {reply}"
  for root in ["лум", "вэл"] do checkTrialVerb root
  IO.println s!"{candidates.length} compounds per layout"
  for order in [.patientFirst, .verbFirst, .agentFirst] ++
      Lexicon.vowels.map (fun v => Order.linked (String.singleton v)) do
    checkOrder report order
