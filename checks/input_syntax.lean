import Laiu.Conversation
import Laiu.ObjectLocations
import Laiu.NominalDegreeTrial

/-! Test-only adapter. Compare actual typed roles, including the two scopes of
    negation, omission of the outer addressee and the modal controller. The
    browser has no access to this code or to the dialogue fixtures. -/
open Laiu EmotionalContent Syntax

private abbrev Words := List String
private abbrev Q := Option Particles.Question

private def participant (p : Modality.Participant) :=
  match p with
  | .person who => "person:" ++ who.word
  | .nominal n => "noun:" ++ String.intercalate " " n.words

private def role : Modality.Argument → String
  | .object p marked => (if marked then "ас:" else "object:") ++ participant p
  | .bound link marked => (if marked then "ас:" else "object:") ++ "link:" ++ link.word
  | .property p =>
    match p.degree, p.reference with
    | some .superlative, some r =>
      "property:" ++ Morphology.superlative p.adjective ++ "|reference:" ++ participant r
    | _, _ => "property:" ++ String.intercalate " " p.words
  | .location w => "location:" ++ w
  | .spatial rel p =>
    (match rel with
      | .direction => "goal:"
      | .source => "source:"
      | .location => "place:") ++ participant p
  | .transfer k p => (if k == .recipient then "recipient:" else "giver:") ++ participant p
  | .temporal _ => "outside"

private def fields (who verb : String) (q : Q := none) (neg := false) (t := Time.implicit)
    (args : Words := []) :=
  String.intercalate "|" ([who, if neg then "ли" else "", verb, String.join t.words,
    (q.map Particles.Question.word).getD ""] ++ args)

private def mods (phase : Phase) (result : Bool) :=
  phase.words.map ("phase:" ++ ·) ++ (if result then ["result:ка"] else [])

private def act (a : Modality.SimpleAction) (q : Q) :=
  fields a.subject.word a.verb.word q a.negative a.time
    ((if a.again then ["again:" ++ Repetitions.againWord] else []) ++ mods a.phase a.result ++
     (if a.continuing then ["continuing:" ++ a.verb.word] else []) ++ a.arguments.map role)

private def modal (c : Modality.Clause) (q : Q) : String := Id.run do
  let ⟨person,op,neg,phase,time,result,comp⟩ := c
  let header := fields person.word op.word q neg time (mods phase result)
  match op, comp with
  | .desire, .noun n => return header ++ "|object:" ++ participant (.nominal n)
  | _, .action (.simple a) => return header ++ "=" ++ act a none
  | _, .action (.grouped g) =>
    -- The lowered tree carries an effective clock. Compare the written one.
    let some (.simple a) := Modality.readAction g.subject (Frames.render g.frames) | return "outside"
    return header ++ (if g.subjectWritten then "/" else "/=") ++ act a none
  | _, .action (.embedded _) => return "outside"

private def simple (s : Statement) (q : Q) :=
  match s with
  | .simple a => act a q
  | .modal c => modal c q
  | _ => "outside"

private def nested (h : Header) (outer : Q) (s : Statement) (inner : Q) :=
  fields h.subject.word h.verb.word outer h.negative h.time (mods h.phase h.result) ++
    "/" ++ simple s inner

private def structureOf (s : Statement) (q : Q) :=
  match s with
  | .content h child => nested h q child none
  | .contentQuestion h child question => nested h q child (some question)
  | _ => simple s q

private def motion (p : Phrase) (q : Q) (front : Words := []) (last : Words := []) :=
  fields p.person.word p.travel.word q p.negative p.time
    (front ++ mods p.phase p.result ++ last ++ (Modality.spatialArguments p.spatial).map role)

private def copula (body : Words) (q : Q) : Option String := do
  let who :: tail := body | none
  guard (Voice.isParticipant who)
  let (holder, rest) ← match tail with
    | "ри" :: rest => some ([], rest)
    | w :: "ри" :: rest => do
      let _ ← Morphology.readNounForm who
      let p ← Possessives.parse [w]
      pure (["holder:" ++ p.word], rest)
    | _ => none
  let args ← (match rest with
    | [w] =>
      if let some p := readPerson w then some ["object:person:" ++ p.word]
      else if Modality.locationAdverbs.contains w then some ["location:" ++ w]
      else none
    | _ => none)
    <|> (do
      let [c] := CopularQuestions.candidates rest | none
      match c with
      | .inside place => pure ["place:noun:" ++ place.word]
      | .quality a => pure ["property:" ++ a]
      | .nominal n p =>
        pure (["object:" ++ participant (.nominal n)] ++ p.toList.map ("owner:" ++ ·.word)))
  return fields who "ри" q false .implicit (holder ++ args)

private def focus (xs : Words) (q : Q) : Option String := do
  if xs.getLast? == some Restriction.marker then
    if let some (.simple a) := EmotionalContent.parse xs.dropLast then
      if (Voice.readVerb a.verb.word).isSome then
        let [.object (.nominal _) false] := a.arguments | none
        return act a q ++ "|focus:item"
  let reading ← Restriction.parse xs
  let some scope := reading.scope | none
  let bare := xs.filter (· != Restriction.marker)
  let .simple a ← EmotionalContent.parse bare | none
  let key := match scope with
    | .actor => "actor" | .action => "action" | .source => "giver"
    | .recipient => "recipient" | .item => "item"
  return act a q ++ "|focus:" ++ key

private def details (body : Words) (q : Q) : Option String := do
  if let some d := DialogueDetails.readDetail body then
    match d with
    | .motion p speed => return motion p q [] ["pace:" ++ speed.word]
    | .remember p item holder =>
      return fields p.word "ро" q false .implicit ["object:noun:" ++ item.word, "owner:" ++ holder.word]
  if let some pace := body.getLast?.bind DialogueDetails.readPace then
    let .simple a ← EmotionalContent.parse body.dropLast | none
    guard (a.verb.word == "мит" && a.arguments.isEmpty)
    return act a q ++ "|pace:" ++ pace.word
  if let [p,v,n,h] := body then
    let .simple a ← EmotionalContent.parse [p,v,n] | none
    let [.object (.nominal _) false] := a.arguments | none
    guard (a.verb.word == "мэло")
    let owner ← Possessives.parse [h]
    return act a q ++ "|owner:" ++ owner.word
  none

private def ownedPlace (body : Words) (q : Q) : Option String := do
  let some holder := body.getLast?.bind fun w => Possessives.parse [w] | none
  let s ← EmotionalContent.parse body.dropLast
  let a ← match s with
    | .simple a => some a
    | .modal c => match c.complement with
      | .action (.simple a) => some a
      | _ => none
    | _ => none
  let some (.spatial _ (.nominal _)) := a.arguments.getLast? | none
  return simple s q ++ "|landmark:" ++ holder.word

private def specialQuestion (body : Words) (q : Q) : Option String := do
  let some marker := q | none
  let reading ← Conversation.explicit false (body ++ [marker.word])
  match reading with
  | .relative p v actor _ =>
    return fields p.word v.word q false .implicit ["object:noun:ир"] ++ "/#" ++
      fields "тэр" actor.verb.word none false .implicit ["object:noun:" ++ actor.patient]
  | .indirect p who _ =>
    return fields p.word "та" q ++ "/" ++ fields who.word "ри" none false .implicit ["ask:эмбо"]
  | _ => none

private def order (body : Words) : Option String := do
  let first :: "мо" :: rest := body | none
  let p ← readPerson first
  guard (p == .inclusive || (Directives.readAddressee first).isSome)
  if let some (.motion move pace) := DialogueDetails.readDetail (first :: rest) then
    guard (move.time != .past)
    return motion move none [] ["pace:" ++ pace.word]
  let .simple a ← EmotionalContent.parse (first :: rest) | none
  guard (a.time != .past)
  return act a none

/- Open slots are represented by their grammatical roles, never a recovered
   person or object. Use native readers for the closed predicate and compare
   both possible nominal substitutions for an object question. -/
private def objectGap (body : Words) (noun : String) : Option String := do
  let s ← EmotionalContent.parse (body ++ [noun])
  let text := simple s none
  let suffix := "|object:noun:" ++ noun
  guard (text.endsWith suffix)
  return (text.dropEnd suffix.length).toString

private def actorGap (body : Words) : Option String := do
  if let some (false, p, [noun]) := Voice.readPredicate body then
    let n ← Morphology.readNounForm noun
    return fields "" p.verb.word none p.negative p.time
      (mods p.phase p.result ++ ["object:noun:" ++ n.word])
  if let ["ри", "ин", w] := body then
    let place ← readPlace w
    return fields "" "ри" none false .implicit ["place:noun:" ++ place.word]
  if let [v] := body then
    guard (readContentVerb v == some .say)
    return fields "" v
  let [op,v] := body | none
  guard (Modality.readOperator op == some .desire && Morphology.verbs.contains v)
  return fields "" op ++ "=" ++ fields "" v

private def openQuestion (xs : Words) : Option String := do
  let ask :: rest := xs | none
  let label := fun gap fields => "open:" ++ gap ++ ":" ++ ask ++ ":" ++ fields
  if let some (a,b) := DialogueTrial.choices xs then
    return label "choice" (fields "" "" none false .implicit ["restrictor:эн " ++ a ++ " эла " ++ b])
  if let some (n,p,v) := DialogueTrial.selectFrom xs then
    return label "selection" (fields p.word v.word none false .implicit ["restrictor:эн " ++ n ++ Morphology.pluralSuffix])
  if let some v := DialogueTrial.askPair xs then
    return label "pair" (fields "" v.word none false .implicit ["object:gap:эмир"])
  if let some id := OpenQuestions.readIdentity xs then
    return label "identity" (fields id.person.word "ри" none false id.time)
  if let some t := ObjectLocations.readTopic Voice.isParticipant xs then
    return label "place" (fields t.subject "ри" none false t.time)
  if ask == "эмлу" then
    let .simple action ← EmotionalContent.parse rest | none
    return label "when" (act action none)
  if let some p := Syntax.parse rest then
    let gap ← match ask with
      | "эмкуа" => some "goal" | "эмэн" => some "source"
      | "эмбо" => some "place" | _ => none
    guard (p.spatial.isNone)
    return label gap (motion p none)
  match ask,rest with
  | "эмбо", [n,w,"ри"] =>
    let subject ← Morphology.readNounForm n
    let owner ← Possessives.parse [w]
    return label "place" (fields subject.word "ри" none false .implicit ["holder:" ++ owner.word])
  | "эмси", [subject,"ри",n] =>
    let (_, usage) ← Deixis.read subject
    guard (usage != .place)
    let obj ← Morphology.readNounForm n
    return label "owner" (fields subject "ри" none false .implicit ["object:noun:" ++ obj.word])
  | "эмир", _ => return label "actor" (← actorGap rest)
  | "эмас", ["ри",prep,n] =>
    let f ← ObjectLocations.readFull ObjectLocations.canonical ["ир","ри",prep,n]
    return label "subject" (fields "" "ри" none false .implicit ["place:noun:" ++ f.landmark])
  | "эмас", _ =>
    let base ← objectGap rest "ил"
    guard (objectGap rest "сок" == some base)
    return label "object" base
  | "эмки", n :: tail =>
    let ⟨stem,.singular⟩ ← Morphology.readNounForm n | none
    let tag := "counted:" ++ stem
    if let ["ри","ин",place] := tail then
      let inside ← readPlace place
      return label "countSubject" (fields "" "ри" none false .implicit [tag, "place:noun:" ++ inside.word])
    let .active actor item pred ← Voice.parse (tail ++ [n]) | none
    guard (item == n)
    return label "countObject" (fields actor pred.verb.word none false .implicit [tag])
  | _,_ => none

private def explicitReading (xs : Words) : Option String := do
  if let some a := PolarityAnswers.readAnswer xs then return "answer:" ++ a.word
  if let [w] := xs then
    if let some c := Particles.readCourtesy w then return "courtesy:" ++ c.word
  let ws := Pronouns.normalize xs
  -- In final position EmotionalContent also accepts the adverb as a
  -- temporal argument. Use the same typed motion projection at both edges.
  if let some timed := TemporalAdverbs.parse ws then
    guard ((timed.resolvedTime .present).isSome)
    let .at moment := timed.adverb | none
    let q := timed.body.question
    return (if q.isSome then "question:" else "statement:") ++
      motion timed.body.clause q ["moment:" ++ moment.word]
  match parseFinishedUtterance ws with
  | some (.assertion s) => return "statement:" ++ structureOf s none
  | some (.question s q) => return "question:" ++ structureOf s (some q)
  | none => pure ()
  if let some reading := order ws then return "directive:" ++ reading
  if let some result := openQuestion ws then return result
  let q := ws.getLast?.bind Particles.readQuestion
  let body := if q.isSome then ws.dropLast else ws
  let parsed ← copula body q <|> details body q <|> focus body q <|> specialQuestion body q <|>
    ownedPlace body q
  return (if q.isSome then "question:" else "statement:") ++ parsed

private def fragment (words : Words) : Option String := do
  if let [w] := words then
    if (readPerson (Pronouns.normalizeWord w)).isSome then return "person"
    if Modality.locationAdverbs.contains w then return "location"
    if (Deixis.read w).isSome then return "pointing"
    if (TemporalAdverbs.splitAdverb words).isSome then return "moment"
  let first :: tail := words | none
  if (NumberWords.parse [first]).isSome then
    if !tail.isEmpty then
      let phrase ← Morphology.readNounPhrase tail
      guard (phrase.noun.number == .singular)
    return "count"
  let core := if (Possessives.parse [words.getLast!]).isSome then words.dropLast else words
  if (Morphology.readNounPhrase core).isSome then return "noun"
  let _ ← ObjectLocations.readFull ObjectLocations.canonical (["ир","ри"] ++ core)
  return "place"

private def inspect : Words → Option String
  | "%" :: xs => do
    let r ← NominalDegreeTrial.parse xs
    let (degree, target) := match r.scope with
      | .place p => ("place", p.word)
      | .comparison d x =>
        let label := match d with
          | .more => "ув"
          | .less => "ов"
          | .equative => "нал"
          | .superlative => "max"
        (label, String.join x.words)
    return String.intercalate "|" [r.subject.word, degree, r.adjective, target,
      (r.question.map Particles.Question.word).getD ""]
  | "~" :: xs => (fragment xs).map ("fragment:" ++ ·)
  | ["!",w] => do
    guard ((Morphology.readAffectionateAddress [w]).isSome || (Particles.readCourtesy w).isSome)
    return "address:" ++ w
  | "@" :: xs => do
    if let some s := explicitReading xs then return s
    let restored := OpenQuestions.restore (some .one) xs
    if restored != xs then
      guard ((SpatialAnswers.readQuestion xs (some .one)).isSome)
      return ← explicitReading restored
    if xs.head? == some "мо" then return ← explicitReading ("а" :: xs)
    if let some r := Conversation.restore false (some .one) xs then
      return ← explicitReading r.render
    guard ((YesNoQuestions.parseAddressed (some .one) xs).isSome ||
           (DialogueDetails.parseAddressed (some .one) xs).isSome ||
           (EmotionalContent.parseAddressed (some .one) xs).isSome)
    return ← explicitReading ("а" :: xs)
  | xs => explicitReading xs

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println ((inspect (row.trimAscii.toString.splitOn " ")).getD "reject")
