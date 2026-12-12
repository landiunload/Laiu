import Laiu.Directives
import Laiu.Frames
import Laiu.Particles
import Laiu.Pronouns
import Laiu.Repetitions
import Laiu.TemporalAdverbs

namespace Laiu.Preference

open Directives

/-- A complete action already analysed in the speaker's frame of reference. -/
structure Action where
  first : String
  rest : List String
  deriving DecidableEq, Repr

def Action.words (action : Action) : List String := action.first :: action.rest

def short (address : Addressee) : List String := ["им", address.person.clearWord, "ми"]

def full (address : Addressee) (action : Action) : List String :=
  short address ++ ["тэ"] ++ action.words ++ ["эт"]

def named (address : Addressee) (action : Action) : List String :=
  short address ++ action.rest

def sharedFrame (address : Addressee) (action : Action) : List String :=
  short address ++ ["тэ"] ++ action.rest ++ ["эт"]

private def predicateBody (words : List String) : List String :=
  let (_, body) := Syntax.takeNegation words
  let (_, body) := Syntax.takeFlag Repetitions.againWord body
  (Syntax.takePhase body).2

private def startsPredicate (words : List String) : Bool :=
  (predicateBody words).head?.any Morphology.verbs.contains

private def startsSharedAction (words : List String) : Bool :=
  words.head? == some "тэ" || startsPredicate words

private def isSinglePredicate (words : List String) : Bool :=
  match predicateBody words with
  | verb :: rest =>
    let (_, continuing, afterRepeat) := Repetitions.splitContinuation verb rest
    let tail := if continuing then afterRepeat else (Syntax.takeFlag "ка" afterRepeat).2
    let predicateWords := ["тэ", "эт", "им", "ним", "мо", "ли", "тиа", "нэо", "ло", "лэ", "лу", "ка",
      Repetitions.againWord, Particles.Answer.word .confirm]
    Morphology.verbs.contains verb && tail.all fun word =>
      !Morphology.verbs.contains word && !predicateWords.contains word &&
        (Particles.readQuestion word).isNone && (Particles.readCourtesy word).isNone &&
        Morphology.reservedForms.contains word
  | [] => false

/-- A longer verb can sound like a shorter verb followed by another valid word,
    even when no sounds within either word are lengthened. -/
private def hasShiftableVerbBoundary (words : List String) : Bool :=
  (words.zip words.tail).any fun (verb, next) =>
    Morphology.verbs.contains verb && Morphology.verbs.any fun shorter =>
      match shorter.toList.isPrefixOf? verb.toList with
      | some (first :: suffix) => isSinglePredicate [shorter, String.ofList (first :: suffix) ++ next]
      | _ => false

private def actionOperands (words : List (List String)) :
    Option (Logic.Connector × List (List (List String))) := do
  let connectors : List Logic.Connector := words.filterMap fun item =>
    match item with
    | [word] => Logic.readConnector word
    | _ => none
  let [connector] := connectors.eraseDups | none
  let operands := words.splitOn [connector.word]
  if operands.any List.isEmpty then none else some (connector, operands)

private def isPlainOperand (words : List String) : Bool :=
  isSinglePredicate words && words.all (fun word => (Logic.readConnector word).isNone)

private def isBareAction (words : List String) : Bool :=
  isPlainOperand words && (predicateBody words).length == 1

private def timeInside (words : List String) (time : String) : Option (List String) := do
  let body := predicateBody words
  let verb :: tail := body | none
  if isPlainOperand words && (Syntax.takeTime [time]).1 != .implicit &&
      (Syntax.takeTime tail).1 == .implicit then
    let modifiers := words.take (words.length - body.length)
    some (modifiers ++ verb :: time :: tail)
  else none

private theorem predicateBody_splits (words : List String) :
    ∃ modifiers, words = modifiers ++ predicateBody words := by
  have flag (marker : String) (tokens : List String) :
      ∃ modifiers, tokens = modifiers ++ (Syntax.takeFlag marker tokens).2 := by
    cases tokens with
    | nil => exact ⟨[], rfl⟩
    | cons word rest =>
      simp only [Syntax.takeFlag]
      split
      · exact ⟨[word], rfl⟩
      · exact ⟨[], rfl⟩
  have phase (tokens : List String) : ∃ modifiers, tokens = modifiers ++ (Syntax.takePhase tokens).2 := by
    cases tokens with
    | nil => exact ⟨[], rfl⟩
    | cons word rest =>
      unfold Syntax.takePhase
      split
      · exact ⟨["тиа"], by assumption⟩
      · exact ⟨["нэо"], by assumption⟩
      · exact ⟨[], rfl⟩
  let afterNegation := (Syntax.takeNegation words).2
  let afterAgain := (Syntax.takeFlag Repetitions.againWord afterNegation).2
  let negation := List.replicate (Syntax.takeNegationCount words).1 "ли"
  have negative : words = negation ++ afterNegation := (Syntax.takeNegationCount_rejoin words).symm
  obtain ⟨repetition, repeated⟩ := flag Repetitions.againWord afterNegation
  obtain ⟨aspect, phased⟩ := phase afterAgain
  refine ⟨negation ++ repetition ++ aspect, ?_⟩
  change words = (negation ++ repetition ++ aspect) ++ (Syntax.takePhase afterAgain).2
  calc
    words = negation ++ afterNegation := negative
    _ = negation ++ (repetition ++ afterAgain) := congrArg (negation ++ ·) repeated
    _ = negation ++ (repetition ++ (aspect ++ (Syntax.takePhase afterAgain).2)) :=
      congrArg (fun tail => negation ++ (repetition ++ tail)) phased
    _ = (negation ++ repetition ++ aspect) ++ (Syntax.takePhase afterAgain).2 := by
      simp [List.append_assoc]

/-- Moving an outer time particle changes the token order only at the verb's time slot. -/
private theorem timeInside_preserves_predicate {words result : List String} {time : String}
    (read : timeInside words time = some result) :
    ∃ modifiers verb tail, words = modifiers ++ verb :: tail ∧ result = modifiers ++ verb :: time :: tail := by
  cases body : predicateBody words with
  | nil => simp [timeInside, body] at read
  | cons verb tail =>
    obtain ⟨modifiers, original⟩ := predicateBody_splits words
    rw [body] at original
    have takeModifiers : words.take (words.length - (verb :: tail).length) = modifiers := by
      rw [original, List.length_append, Nat.add_sub_cancel]
      simp
    simp only [timeInside, body] at read
    split at read
    · obtain rfl := Option.some.inj read
      exact ⟨modifiers, verb, tail, original, by rw [takeModifiers]⟩
    · contradiction

/-- Moving the time word to the predicate removes exactly the two surrounding frame markers. -/
private theorem timeInside_saves_frame {words result : List String} {time : String}
    (read : timeInside words time = some result) :
    result.length + 2 = (["тэ"] ++ words ++ ["эт", time]).length := by
  obtain ⟨modifiers, verb, tail, original, moved⟩ := timeInside_preserves_predicate read
  simp [original, moved]
  omega

private def unwrapTimedOperand (operand : List (List String)) : List String :=
  match operand with
  | ["тэ" :: words, [time]] => (timeInside words.dropLast time).getD operand.flatten
  | _ => operand.flatten

private def unwrapOperand (operand : List (List String)) : List String :=
  match operand with
  | ["тэ" :: words] => if isPlainOperand words.dropLast then words.dropLast else operand.flatten
  | _ => unwrapTimedOperand operand

private def squashPredicateNegation (words : List String) : List String :=
  if words.head? == some "ли" && startsPredicate words then Syntax.squashNegation words else words

private def squashOperandNegation (words : List String) : List String :=
  match words with
  | subject :: tail =>
    if (Syntax.readPerson (Pronouns.normalizeWord subject)).isSome ||
        (Morphology.readNounForm subject).isSome then
      subject :: squashPredicateNegation tail
    else squashPredicateNegation words
  | [] => []

/-- A frame around a single predicate is transparent only as a complete operand.
    A frame grouping several predicates keeps its original scope. -/
private def normalizeLevel (normalize : List String → List String) (words : List (List String)) : List String :=
  match actionOperands words with
  | none => normalize (unwrapTimedOperand words)
  | some (connector, operands) =>
    [connector.word].intercalate (operands.map (normalize ∘ unwrapOperand))

private def normalizeFrame (words : List String) : Option (List String) := do
  let body ← Frames.parse words
  let normalize := if words.count "ли" < 2 then id else squashOperandNegation
  return Frames.rewriteLevels (normalizeLevel normalize) body

def Action.isExplicit (action : Action) : Bool :=
  !startsSharedAction action.words && normalizeFrame action.words == some action.words

def parse (reference : Option Action) : List String → Option (Addressee × Action)
  | ["им", listener, "ми"] => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    let action ← reference
    return (address, action)
  | "им" :: listener :: "ми" :: "тэ" :: written => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    if written.getLast? != some "эт" then none else
      let body ← normalizeFrame written.dropLast
      let first :: rest := body | none
      some (address, if startsSharedAction body then ⟨address.person.word, body⟩ else ⟨first, rest⟩)
  | "им" :: listener :: "ми" :: predicate@(_ :: _) => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    if (predicateBody predicate).head? != some "ми" && isSinglePredicate predicate then
      some (address, ⟨address.person.word, Syntax.squashNegation predicate⟩)
    else none
  | _ => none

/-- Action content decoded after a modal verb whose controller is already known. -/
structure SharedAction where
  action : Action
  subjectWritten : Bool
  framed : Bool
  deriving DecidableEq, Repr

/-- Read the action governed by a modal verb when its subject is already known.
    Record whether an inner subject and a frame were explicitly written. -/
def readSharedAction (subject : Syntax.Person) (words : List String) : Option SharedAction := do
  match words with
  | "тэ" :: written =>
    if written.getLast? != some "эт" then none else
      let body ← normalizeFrame written.dropLast
      let first :: rest := body | none
      if startsSharedAction body then
        some ⟨⟨subject.word, body⟩, false, true⟩
      else
        some ⟨⟨first, rest⟩, true, true⟩
  | predicate@(_ :: _) =>
    if (predicateBody predicate).head? != some "ми" && isSinglePredicate predicate then
      some ⟨⟨subject.word, Syntax.squashNegation predicate⟩, false, false⟩
    else none
  | [] => none

/-- Before an э-initial boundary, a lexical stem ending in л can sound
    like a shorter verb with the present marker лэ. -/
private def soundsLikePresent (verb following : String) : Bool :=
  let sounds := verb.toList
  following.toList.head? == some 'э' && sounds.getLast? == some 'л' && Morphology.verbs.contains verb &&
    Morphology.verbs.contains (String.ofList sounds.dropLast)

private def hasPresentBoundaryInChain (words : List String) : Bool :=
  words.any (fun word => (Logic.readConnector word).isSome) &&
    (words.zip (words.tail ++ ["эт"])).any fun (word, following) =>
      (following == "эт" || (Logic.readConnector following).isSome) && soundsLikePresent word following

/-- A continuing verb with an explicit time may have the same sound profile
    as the discrete repetition marker followed by the verb. Use the existing
    shared frame for that continuing reading, not a new particle or lexical exception. -/
private def continuationSoundsLikeAgain (words : List String) : Bool :=
  let (_, body) := Syntax.takeNegation words
  match body with
  | verb :: rest =>
    let (time, continuing, _) := Repetitions.splitContinuation verb rest
    continuing &&
      Phonology.withoutSoundLength (String.join (verb :: time.words)) ==
        Phonology.withoutSoundLength Repetitions.againWord
  | [] => false

private def clearWithSharedSubject (reference : Option Action) (address : Addressee)
    (wanted : Action) (candidate : List String) : Bool :=
  let explicit := full address wanted
  wanted.first == address.person.word && !wanted.rest.isEmpty &&
    (Phonology.sharedVowelBoundaries candidate).length ≤ (Phonology.sharedVowelBoundaries explicit).length &&
    (Phonology.sharedConsonantBoundaries candidate).isEmpty && !hasShiftableVerbBoundary wanted.rest &&
    !hasPresentBoundaryInChain wanted.rest &&
    !(candidate == named address wanted && continuationSoundsLikeAgain wanted.rest) &&
    (Phonology.unwantedResemblance candidate).isNone && parse reference candidate == some (address, wanted)

private def markOperand (words : List String) (following : String) : List String :=
  if isPlainOperand words && (!(Phonology.sharedConsonantBoundaries words).isEmpty ||
      hasShiftableVerbBoundary words || words.getLast?.any (soundsLikePresent · following)) then
    if words.getLast? == some "лэ" && isBareAction words.dropLast then
      "тэ" :: (words.dropLast ++ ["эт", "лэ"])
    else "тэ" :: (words ++ ["эт"])
  else words

private def isActionOperand (operand : List (List String)) : Bool :=
  match operand with
  | ["тэ" :: framed] => startsSharedAction framed.dropLast
  | _ => isPlainOperand operand.flatten

private def markLevel (words : List (List String)) : List String :=
  match actionOperands words with
  | none => words.flatten
  | some (connector, operands) =>
    if operands.all isActionOperand then
      let boundaries := List.replicate (operands.length - 1) connector.word ++ ["эт"]
      let marked := (operands.zip boundaries).map fun (operand, following) => markOperand operand.flatten following
      [connector.word].intercalate marked
    else words.flatten

private def localFrames (address : Addressee) (wanted : Action) : Option (List String) := do
  if wanted.first != address.person.word then none else
    let body ← Frames.parse wanted.rest
    let marked := Frames.rewriteLevels markLevel body
    if marked == wanted.rest then none else
      let spoken := match marked with
        | "тэ" :: "тэ" :: _ => wanted.first :: marked
        | _ => marked
      some (short address ++ ["тэ"] ++ spoken ++ ["эт"])

private def clearWithLocalFrames (reference : Option Action) (address : Addressee) (wanted : Action) :
    Option (List String) := do
  let candidate ← localFrames address wanted
  let explicit := full address wanted
  if (Phonology.sharedVowelBoundaries candidate).length ≤ (Phonology.sharedVowelBoundaries explicit).length &&
      (Phonology.sharedConsonantBoundaries candidate).length ≤ (Phonology.sharedConsonantBoundaries explicit).length &&
      (Phonology.unwantedResemblance candidate).isNone && parse reference candidate == some (address, wanted)
  then some candidate else none

def compact (reference : Option Action) (address : Addressee) (wanted : Action) : List String :=
  if reference = some wanted then short address
  else if clearWithSharedSubject reference address wanted (named address wanted) then named address wanted
  else if clearWithSharedSubject reference address wanted (sharedFrame address wanted) then sharedFrame address wanted
  else (clearWithLocalFrames reference address wanted).getD (full address wanted)

private def writtenTime (word : String) : Option Logic.Tense := (Syntax.takeTime [word]).1.written

private def removableTime (words : List String) : Option (Syntax.Time × List String) := do
  let body := predicateBody words
  let verb :: rest := body | none
  let (time, after) := Syntax.takeTime rest
  let written ← time.written
  let adverbTimes := words.filterMap fun word =>
    (TemporalAdverbs.splitAdverb [word]).bind (fun (adverb, _) => adverb.tense)
  if adverbTimes.all (· == written) then
    return (time, words.take (words.length - body.length) ++ verb :: after)
  else none

private def shareFrameTime (parent : Logic.Tense) (outside : Option Logic.Connector)
    (frame : List String) : Option (List String) := do
  if frame.countP (fun word => (writtenTime word).any (· != parent)) < 2 then none else
  let inside ← Frames.parse (frame.drop 1).dropLast
  let (connector, operands) ← actionOperands (Frames.chunks inside)
  if outside == some connector && connector != .one then none else
  let timed ← operands.mapM fun operand => do
    let words := operand.flatten
    if isPlainOperand words then removableTime words else none
  let (time, first) :: (nextTime, second) :: rest := timed | none
  if time.written != some parent && nextTime == time && rest.all (fun action => action.1 == time) then
    let body := [connector.word].intercalate (first :: second :: rest.map Prod.snd)
    return "тэ" :: (body ++ "эт" :: time.words)
  else none

private def withoutInheritedParticle (fallback : Logic.Tense) (outside : Option Logic.Connector)
    (operand : List (List String)) : Option (List String) := do
  match operand with
  | [frame@("тэ" :: _)] => return (shareFrameTime fallback outside frame).getD frame
  | [frame@("тэ" :: body), [word]] =>
    let time ← writtenTime word
    return if time == fallback && startsSharedAction body.dropLast then
      (shareFrameTime fallback outside frame).getD frame
    else operand.flatten
  | _ =>
    let words := operand.flatten
    if !isPlainOperand words then none else
      match removableTime words with
      | some (time, shorter) => return if time.written == some fallback then shorter else words
      | none => return words

private def shortenTimeLevel (fallback : Logic.Tense) (words : List (List String)) : Option (List String) :=
  match actionOperands words with
  | none => withoutInheritedParticle fallback none words
  | some (connector, operands) =>
    ([connector.word].intercalate ·) <$> operands.mapM (withoutInheritedParticle fallback (some connector))

private def dependentTimeScope (fallback : Logic.Tense) (inside following : Frames.Segment) :
    Option Logic.Tense :=
  if !startsSharedAction (Frames.render inside) then none else
    some (match following with
      | .word word _ => (writtenTime word.token).getD fallback
      | _ => fallback)

private theorem dependent_scope_uses_written_time (parent time : Logic.Tense)
    (inside rest : Frames.Segment) (word : Frames.Word)
    (dependent : startsSharedAction (Frames.render inside) = true) (written : writtenTime word.token = some time) :
    dependentTimeScope parent inside (.word word rest) = some time := by
  simp [dependentTimeScope, dependent, written]

private theorem omitting_repeated_frame_time_keeps_scope (parent : Logic.Tense)
    (inside rest : Frames.Segment) (word : Frames.Word) (repeated : writtenTime word.token = some parent) :
    dependentTimeScope parent inside (.word word rest) = dependentTimeScope parent inside .empty := by
  simp [dependentTimeScope, repeated]

/-- A dependent group uses its stated time or inherits from its enclosing scope. -/
def normalizeTime (fallback : Logic.Tense) (address : Addressee) (action : Action) : Action :=
  let framed := action.rest.contains "тэ"
  let relevant := action.rest.any fun word => (writtenTime word).any (fun time => framed || time == fallback)
  if action.first != address.person.word || !relevant then action else
    let normalized := (Frames.parse action.rest).bind
      (Frames.rewriteLevelsIn shortenTimeLevel dependentTimeScope fallback)
    { action with rest := normalized.getD action.rest }

private def mergeSameConnector (connector : Logic.Connector) (operand : List (List String)) :
    List String :=
  let collapsed : Option (List String) := do
    let ["тэ" :: framed] := operand | none
    let inside ← Frames.parse framed.dropLast
    let (inner, operands) ← actionOperands (Frames.chunks inside)
    if inner == connector && operands.all isActionOperand then
      some framed.dropLast
    else none
  collapsed.getD (unwrapOperand operand)

private def mergeActionLevel (mergeConnectives : Bool) (words : List (List String)) : List String :=
  match words with
  | ["тэ" :: framed] =>
    let body := framed.dropLast
    let dependent := match (Frames.parse body).bind (actionOperands ∘ Frames.chunks) with
      | some (_, operands) => operands.all isActionOperand
      | none => isPlainOperand body
    if dependent then body else words.flatten
  | _ =>
    match actionOperands words with
    | some (connector, operands) =>
      let merge := if mergeConnectives && connector != .one && operands.all isActionOperand then
        mergeSameConnector connector else unwrapOperand
      [connector.word].intercalate (operands.map merge)
    | none => unwrapTimedOperand words

private def rewriteGroups (mergeConnectives : Bool) (address : Addressee) (action : Action) : Action :=
  if action.first != address.person.word || !action.rest.contains "тэ" then action else
    let dependent := startsSharedAction ∘ Frames.render
    let merged := (Frames.parse action.rest).bind
      (Frames.rewriteLevels? (some ∘ mergeActionLevel mergeConnectives) dependent)
    { action with rest := merged.getD action.rest }

/-- Remove a duplicate scope and merge equal nonexclusive connectives within a dependent scope. -/
def normalizeGroups (address : Addressee) (action : Action) : Action := rewriteGroups true address action

private def expandTimeRun (outside : Option Logic.Connector) (operand : List (List String)) :
    Option (List String) := do
  let ["тэ" :: framed, [word]] := operand | none
  let _ ← writtenTime word
  let inside ← Frames.parse framed.dropLast
  let (connector, actions) ← actionOperands (Frames.chunks inside)
  if connector == .one || outside.any (· != connector) || actions.length < 4 then none else
    let timed ← actions.mapM fun action => do
      let explicit ← timeInside action.flatten word
      let _ ← removableTime explicit
      return explicit
    return [connector.word].intercalate timed

private def expandTimeRunsLevel (words : List (List String)) : List String :=
  match actionOperands words with
  | none => (expandTimeRun none words).getD words.flatten
  | some (connector, operands) =>
    [connector.word].intercalate (operands.map fun operand =>
      (expandTimeRun (some connector) operand).getD operand.flatten)

private def expandTimeRuns (address : Addressee) (action : Action) : Action :=
  if action.first != address.person.word ||
      !(action.rest.zip action.rest.tail).any (fun (last, next) => last == "эт" && (writtenTime next).isSome)
    then action else
    let decoded := (Frames.parse action.rest).bind
      (Frames.rewriteLevels? (some ∘ expandTimeRunsLevel) (startsSharedAction ∘ Frames.render))
    { action with rest := decoded.getD action.rest }

def normalizeAt (fallback : Logic.Tense) (address : Addressee) (action : Action) : Action :=
  -- Remove duplicate wrappers before deciding which groups carry their own time.
  let unwrapped := rewriteGroups false address action
  expandTimeRuns address (normalizeGroups address (normalizeTime fallback address unwrapped))

private def packTimeRunsLevel (parent : Logic.Tense) (words : List (List String)) : List String :=
  match actionOperands words with
  | some (connector, operands) =>
    if connector == .one || !(operands.all isActionOperand) then words.flatten else
      let runs : List (Option Syntax.Time × List (List String × List String)) :=
        operands.foldr (fun operand following =>
          let written := operand.flatten
          let movable := if isPlainOperand written then (removableTime written).filter
            (fun (time, _) => time.written != some parent) else none
          let key := movable.map Prod.fst
          let spellings := (written, (movable.map Prod.snd).getD written)
          match following with
          | (next, actions) :: rest =>
            if next == key then (key, spellings :: actions) :: rest else (key, [spellings]) :: following
          | [] => [(key, [spellings])]) []
      let pieces := runs.map fun (time, actions) =>
        match time with
        | some common =>
          if actions.length ≥ 4 then
            "тэ" :: ([connector.word].intercalate (actions.map Prod.snd) ++ "эт" :: common.words)
          else [connector.word].intercalate (actions.map Prod.fst)
        | none => [connector.word].intercalate (actions.map Prod.fst)
      [connector.word].intercalate pieces
  | none => words.flatten

private def packTimeRuns (fallback : Logic.Tense) (address : Addressee) (action : Action) : Action :=
  if action.first != address.person.word || action.rest.countP (fun word => (writtenTime word).isSome) < 4 then action else
    let packed := (Frames.parse action.rest).bind
      (Frames.rewriteLevelsIn (fun time => some ∘ packTimeRunsLevel time) dependentTimeScope fallback)
    { action with rest := packed.getD action.rest }

def parseAt (fallback : Logic.Tense) (reference : Option Action) (words : List String) :
    Option (Addressee × Action) :=
  (parse reference words).map fun (address, action) => (address, normalizeAt fallback address action)

def repeatedFrameTriples (words : List String) : Nat :=
  ((words.zip words.tail).zip (words.drop 2)).countP fun ((first, middle), last) =>
    first == middle && middle == last && (first == "тэ" || first == "эт")

/-- Try the marked words from right to left so accepted deletions do not shift pending positions. -/
private def omitIndividualTimes (clear : List String → Bool) (words : List String) : List String :=
  words.zipIdx.foldr (fun (token, index) current =>
    if (writtenTime token).isNone then current else
      let candidate := current.eraseIdx index
      if clear candidate then candidate else current) words

private def preferScopedForm (clear : List String → Bool) (context : Option Action)
    (address : Addressee) (resolved packed : Action) : List String :=
  let flat := compact context address resolved
  if packed == resolved then flat else
    let framed := compact none address packed
    if clear framed && (framed.length < flat.length || !clear flat) then framed else flat

/-- Merge redundant groups and omit inherited time when the shorter reading preserves meaning and sound boundaries. -/
def compactAt (fallback : Logic.Tense) (reference : Option Action) (address : Addressee)
    (wanted : Action) : List String :=
  let baseline := compact reference address wanted
  let resolved := normalizeAt fallback address wanted
  let context := reference.map (normalizeAt fallback address)
  let packed := packTimeRuns fallback address resolved
  if resolved == wanted && context == reference && packed == resolved then baseline else
    let admissible (candidate : List String) :=
      (Phonology.sharedVowelBoundaries candidate).length ≤ (Phonology.sharedVowelBoundaries baseline).length &&
        (Phonology.sharedConsonantBoundaries candidate).length ≤
          (Phonology.sharedConsonantBoundaries baseline).length &&
        repeatedFrameTriples candidate ≤ repeatedFrameTriples baseline &&
        (Phonology.unwantedResemblance candidate).isNone &&
        parseAt fallback reference candidate == some (address, resolved)
    let shortened := preferScopedForm admissible context address resolved packed
    if shortened.length < baseline.length && admissible shortened then shortened else
      let selective := omitIndividualTimes admissible baseline
      if selective.length < baseline.length && admissible selective then selective else baseline

private theorem read_clear_addressee (address : Addressee) :
    readAddressee (Pronouns.normalizeWord address.person.clearWord) = some address := by
  cases address <;> decide

theorem parse_short (reference : Option Action) (address : Addressee) :
    parse reference (short address) = reference.map fun action => (address, action) := by
  cases reference <;> simp [short, parse, read_clear_addressee]

theorem parse_full (reference : Option Action) (address : Addressee) (action : Action)
    (explicit : action.isExplicit) :
    parse reference (full address action) = some (address, action) := by
  simp [Action.isExplicit] at explicit
  rcases action with ⟨first, rest⟩
  have last : (first :: (rest ++ ["эт"])).getLast? = some "эт" := List.getLast?_concat (l := first :: rest)
  have body : (first :: (rest ++ ["эт"])).dropLast = first :: rest := List.dropLast_concat (l₁ := first :: rest)
  change startsSharedAction (first :: rest) = false ∧
    normalizeFrame (first :: rest) = some (first :: rest) at explicit
  simp [full, short, Action.words, parse, read_clear_addressee, last, body, explicit.1, explicit.2]

private theorem clear_local_frames_recovers (reference : Option Action) (address : Addressee)
    (wanted : Action) {words : List String} (accepted : clearWithLocalFrames reference address wanted = some words) :
    parse reference words = some (address, wanted) := by
  obtain ⟨candidate, _, chosen⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at chosen
  split at chosen
  · rename_i clear
    obtain rfl := Option.some.inj chosen
    simp at clear
    exact clear.2
  · contradiction

private theorem parse_starts_with_im (reference : Option Action) {words : List String}
    {decoded : Addressee × Action} (accepted : parse reference words = some decoded) :
    words.head? = some "им" := by
  unfold parse at accepted
  split at accepted <;> first | rfl | contradiction

theorem compact_preserves_preference (reference : Option Action) (address : Addressee)
    (wanted : Action) (explicit : wanted.isExplicit) :
    parse reference (compact reference address wanted) = some (address, wanted) := by
  by_cases same : reference = some wanted
  · simp [compact, same, parse_short]
  · simp only [compact, same, ↓reduceIte]
    split
    · rename_i clear
      simp [clearWithSharedSubject] at clear
      exact clear.2
    · split
      · rename_i clear
        simp [clearWithSharedSubject] at clear
        exact clear.2
      · cases isolated : clearWithLocalFrames reference address wanted with
        | none => exact parse_full reference address wanted explicit
        | some words => exact clear_local_frames_recovers reference address wanted isolated

theorem compact_at_preserves_preference (fallback : Logic.Tense) (reference : Option Action)
    (address : Addressee) (wanted : Action) (explicit : wanted.isExplicit) :
    parseAt fallback reference (compactAt fallback reference address wanted) =
      some (address, normalizeAt fallback address wanted) := by
  dsimp only [compactAt]
  split
  · simp [parseAt, compact_preserves_preference reference address wanted explicit]
  · split
    · rename_i accepted
      simp at accepted
      exact accepted.2.2
    · split
      · rename_i accepted
        simp at accepted
        exact accepted.2.2
      · simp [parseAt, compact_preserves_preference reference address wanted explicit]

theorem compact_at_no_longer (fallback : Logic.Tense) (reference : Option Action)
    (address : Addressee) (wanted : Action) :
    (compactAt fallback reference address wanted).length ≤ (compact reference address wanted).length := by
  dsimp only [compactAt]
  split
  · exact Nat.le_refl _
  · split
    · rename_i accepted
      simp at accepted
      omega
    · split
      · rename_i accepted
        simp at accepted
        omega
      · exact Nat.le_refl _

theorem compact_at_no_more_frame_triples (fallback : Logic.Tense) (reference : Option Action)
    (address : Addressee) (wanted : Action) :
    repeatedFrameTriples (compactAt fallback reference address wanted) ≤
      repeatedFrameTriples (compact reference address wanted) := by
  dsimp only [compactAt]
  split
  · exact Nat.le_refl _
  · split
    · rename_i accepted
      simp at accepted
      omega
    · split
      · rename_i accepted
        simp at accepted
        omega
      · exact Nat.le_refl _

theorem compact_first_word (reference : Option Action) (address : Addressee) (wanted : Action) :
    (compact reference address wanted).head? = some "им" := by
  by_cases same : reference = some wanted
  · simp [compact, same, short]
  · by_cases plain : clearWithSharedSubject reference address wanted (named address wanted)
    · simp only [compact, same, plain, ↓reduceIte]
      rfl
    · by_cases framed : clearWithSharedSubject reference address wanted (sharedFrame address wanted)
      · simp only [compact, same, plain, framed, ↓reduceIte]
        rfl
      · simp only [compact, same, plain, framed, ↓reduceIte]
        cases isolated : clearWithLocalFrames reference address wanted with
        | none => rfl
        | some words => exact parse_starts_with_im _ (clear_local_frames_recovers _ _ _ isolated)

theorem other_subject_keeps_frame (reference : Option Action) (address : Addressee) (wanted : Action)
    (different : reference ≠ some wanted) (other : wanted.first ≠ address.person.word) :
    compact reference address wanted = full address wanted := by
  simp [compact, different, clearWithSharedSubject, clearWithLocalFrames, localFrames, other]

theorem naming_predicate_saves_three (address : Addressee) (action : Action) :
    (named address action).length + 3 = (full address action).length := by
  simp [named, full, short, Action.words]

theorem sharing_subject_saves_one (address : Addressee) (action : Action) :
    (sharedFrame address action).length + 1 = (full address action).length := by
  simp [sharedFrame, full, Action.words]
  omega

theorem cannot_shorten_to_a_different_action (reference : Option Action) (address : Addressee)
    (wanted : Action) (different : reference ≠ some wanted) :
    parse reference (short address) ≠ some (address, wanted) := by
  cases reference <;> simp_all [parse_short]

theorem different_action_stays_named (reference : Option Action) (address : Addressee)
    (wanted : Action) (different : reference ≠ some wanted) (explicit : wanted.isExplicit) :
    compact reference address wanted ≠ short address := by
  intro dropped
  have recovered := compact_preserves_preference reference address wanted explicit
  rw [dropped] at recovered
  exact cannot_shorten_to_a_different_action reference address wanted different recovered

theorem words_saved (address : Addressee) (action : Action) :
    (short address).length + action.words.length + 2 = (full address action).length := by
  simp [full, short]
  omega

example : parse (some ⟨"ила", ["ки", "лу"]⟩) ["им", "авэ", "ми"] =
    some (.polite, ⟨"ила", ["ки", "лу"]⟩) := by decide
example : compact (some ⟨"и", ["му", "ил", "куа", "а"]⟩) .one ⟨"а", ["нум"]⟩ =
    ["им", "а", "ми", "нум"] := by decide
example : parse none ["им", "а", "ми", "ву", "на", "нум"] = none := by decide
example : parse none ["им", "а", "ми", "и", "нум"] = none := by decide
example : parse none ["им", "а", "ми", "нум", "лу", "ло"] = none := by decide
example : parse none ["им", "а", "ми", "тэ", "ву", "на", "нум", "эт"] =
    some (.one, ⟨"а", ["ву", "на", "нум"]⟩) := by decide
example : parse none ["им", "а", "ми", "тэ", "ву", "на", "о", "нум", "эт"] =
    some (.one, ⟨"а", ["ву", "на", "о", "нум"]⟩) := by decide
example : parse none ["им", "а", "ми", "ми", "ло"] = none := by decide
example : compact none .one ⟨"а", ["ми", "ло"]⟩ = ["им", "а", "ми", "тэ", "ми", "ло", "эт"] := by decide
example : parse none ["им", "а", "ми", "тэ", "ву", "на", "тэ", "нум", "эт"] = none := by decide
example : compact none .one ⟨"а", ["мил", "ло"]⟩ = full .one ⟨"а", ["мил", "ло"]⟩ := by decide
example : compact none .one ⟨"а", ["мил", "о"]⟩ = full .one ⟨"а", ["мил", "о"]⟩ := by decide
set_option maxRecDepth 2500 in
example : compact none .one ⟨"а", ["ми", "ло", "на", "мил", "ло"]⟩ =
    ["им", "а", "ми", "тэ", "ми", "ло", "на", "тэ", "мил", "ло", "эт", "эт"] := by decide
set_option maxRecDepth 2500 in
example : parse none ["им", "а", "ми", "тэ", "тэ", "мил", "ло", "эт", "на", "ми", "ло", "эт"] =
    some (.one, ⟨"а", ["мил", "ло", "на", "ми", "ло"]⟩) := by decide
example : parse none ["им", "а", "ми", "тэ", "ву", "на", "тэ", "нум", "эу", "но", "эт", "эт"] =
    some (.one, ⟨"а", ["ву", "на", "тэ", "нум", "эу", "но", "эт"]⟩) := by decide
set_option maxRecDepth 2000 in
example : compact none .one ⟨"а", ["мил", "ас", "о"]⟩ = ["им", "а", "ми", "мил", "ас", "о"] := by decide


-- With the expanded vocabulary, future continuation and discrete repetition
-- must not be assigned the same compact sound profile.
example :
    compactAt .present none .one ⟨"а", ["ро", "лу", "ро"]⟩ =
      ["им", "а", "ми", "тэ", "ро", "лу", "ро", "эт"] := by decide
example :
    compactAt .present none .one ⟨"а", ["ролу", "ро"]⟩ =
      ["им", "а", "ми", "ролу", "ро"] := by decide
example :
    Phonology.withoutSoundLength (String.join
      (compactAt .present none .one ⟨"а", ["ро", "лу", "ро"]⟩)) ≠
    Phonology.withoutSoundLength (String.join
      (compactAt .present none .one ⟨"а", ["ролу", "ро"]⟩)) := by decide

end Laiu.Preference
