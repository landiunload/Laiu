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
  let (_, body) := Syntax.takeFlag "ли" words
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
      Repetitions.againWord]
    Morphology.verbs.contains verb && tail.all fun word =>
      !Morphology.verbs.contains word && !predicateWords.contains word &&
        (Particles.readQuestion word).isNone && Morphology.reservedForms.contains word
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

private def unwrapOperand (operand : List (List String)) : List String :=
  match operand with
  | ["тэ" :: words] => if isPlainOperand words.dropLast then words.dropLast else operand.flatten
  | ["тэ" :: words, [time]] =>
    if (Syntax.takeTime [time]).1 != .implicit && isBareAction words.dropLast then
      words.dropLast ++ [time]
    else operand.flatten
  | _ => operand.flatten

/-- A frame around a single predicate is transparent only as a complete operand.
    A frame grouping several predicates keeps its original scope. -/
private def normalizeLevel (words : List (List String)) : List String :=
  match actionOperands words with
  | none => words.flatten
  | some (connector, operands) => [connector.word].intercalate (operands.map unwrapOperand)

private def normalizeFrame (words : List String) : Option (List String) := do
  let body ← Frames.parse words
  return Frames.rewriteLevels normalizeLevel body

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
      some (address, ⟨address.person.word, predicate⟩)
    else none
  | _ => none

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

private def clearWithSharedSubject (reference : Option Action) (address : Addressee)
    (wanted : Action) (candidate : List String) : Bool :=
  let explicit := full address wanted
  wanted.first == address.person.word && !wanted.rest.isEmpty &&
    (Phonology.sharedVowelBoundaries candidate).length ≤ (Phonology.sharedVowelBoundaries explicit).length &&
    (Phonology.sharedConsonantBoundaries candidate).isEmpty && !hasShiftableVerbBoundary wanted.rest &&
    !hasPresentBoundaryInChain wanted.rest &&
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

private def rewriteActionLevel (rewrite : List String → List String)
    (words : List (List String)) : Option (List String) :=
  let operand (chunks : List (List String)) :=
    let tokens := chunks.flatten
    match chunks with
    | ["тэ" :: _] => some tokens
    | _ => if isPlainOperand tokens then some (rewrite tokens) else none
  match actionOperands words with
  | none => operand words
  | some (connector, operands) =>
    ([connector.word].intercalate ·) <$> operands.mapM operand

private def rewriteDependentActions (address : Addressee) (action : Action)
    (rewrite : List String → List String) : Action :=
  if action.first != address.person.word then action else
    let dependent := startsSharedAction ∘ Frames.render
    let rewritten := (Frames.parse action.rest).bind (Frames.rewriteLevels? (rewriteActionLevel rewrite) dependent)
    { action with rest := rewritten.getD action.rest }

private def agreesWithAdverbs (fallback : Logic.Tense) (words : List String) : Bool :=
  let adverbTimes := words.filterMap fun word =>
    (TemporalAdverbs.splitAdverb [word]).bind (fun (adverb, _) => adverb.tense)
  adverbTimes.all (· == fallback)

private def withoutInheritedParticle (fallback : Logic.Tense) (words : List String) : List String :=
  match predicateBody words with
  | verb :: rest =>
    let (time, after) := Syntax.takeTime rest
    if time.written == some fallback && agreesWithAdverbs fallback words then
      let modifiers := words.take (words.length - (verb :: rest).length)
      modifiers ++ verb :: after
    else words
  | [] => words

/-- Only a chain of the addressee's dependent actions shares the modal anchor.
    A group with a separate subject keeps its own temporal interpretation. -/
def normalizeTime (fallback : Logic.Tense) (address : Addressee) (action : Action) : Action :=
  let repeated := action.rest.any fun word => (Syntax.takeTime [word]).1.written == some fallback
  if repeated then rewriteDependentActions address action (withoutInheritedParticle fallback) else action

def parseAt (fallback : Logic.Tense) (reference : Option Action) (words : List String) :
    Option (Addressee × Action) :=
  (parse reference words).map fun (address, action) => (address, normalizeTime fallback address action)

def repeatedFrameTriples (words : List String) : Nat :=
  ((words.zip words.tail).zip (words.drop 2)).countP fun ((first, middle), last) =>
    first == middle && middle == last && (first == "тэ" || first == "эт")

private def timeWord : Logic.Tense → String
  | .past => "ло"
  | .present => "лэ"
  | .future => "лу"

private def blurredRepeat (first second : String) : Bool :=
  first == second && (Phonology.unwantedResemblance [first, second]).isSome

private def separateContinuations (fallback : Logic.Tense) (address : Addressee)
    (action : Action) : Action :=
  if !(action.rest.zip action.rest.tail).any (fun (first, second) => blurredRepeat first second) then action else
  rewriteDependentActions address action fun words =>
    match predicateBody words with
    | verb :: repeated :: remaining =>
      if blurredRepeat verb repeated && agreesWithAdverbs fallback words then
        let modifiers := words.take (words.length - (remaining.length + 2))
        modifiers ++ (verb :: timeWord fallback :: repeated :: remaining)
      else words
    | _ => words

/-- Try the marked words from right to left so accepted deletions do not shift pending positions. -/
private def omitIndividualTimes (word : String) (clear : List String → Bool)
    (words : List String) : List String :=
  words.zipIdx.foldr (fun (token, index) current =>
    if token != word then current else
      let candidate := current.eraseIdx index
      if clear candidate then candidate else current) words

/-- Use only when the modal time is known and emphasis is unnecessary.
    A longer form is allowed when it removes a checked unwanted resemblance. -/
def compactAt (fallback : Logic.Tense) (reference : Option Action) (address : Addressee)
    (wanted : Action) : List String :=
  let baseline := compact reference address wanted
  let resolved := normalizeTime fallback address wanted
  let context := reference.map (normalizeTime fallback address)
  let clear := separateContinuations fallback address resolved
  if resolved == wanted && context == reference && clear == wanted then baseline else
    let spokenContext := reference.map (separateContinuations fallback address ∘ normalizeTime fallback address)
    let shortened := compact spokenContext address clear
    let admissible (candidate : List String) :=
      (Phonology.sharedVowelBoundaries candidate).length ≤ (Phonology.sharedVowelBoundaries baseline).length &&
        (Phonology.sharedConsonantBoundaries candidate).length ≤
          (Phonology.sharedConsonantBoundaries baseline).length &&
        repeatedFrameTriples candidate ≤ repeatedFrameTriples baseline &&
        (Phonology.unwantedResemblance candidate).isNone &&
        parseAt fallback reference candidate == some (address, resolved)
    let improves (candidate : List String) :=
      candidate.length < baseline.length || (Phonology.unwantedResemblance baseline).isSome
    if improves shortened && admissible shortened then shortened else
      let repaired := separateContinuations fallback address wanted
      let start := compact reference address repaired
      let selective := omitIndividualTimes (timeWord fallback) admissible start
      if improves selective && admissible selective then selective else baseline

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
      some (address, normalizeTime fallback address wanted) := by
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
    (address : Addressee) (wanted : Action)
    (clear : Phonology.unwantedResemblance (compact reference address wanted) = none) :
    (compactAt fallback reference address wanted).length ≤ (compact reference address wanted).length := by
  dsimp only [compactAt]
  split
  · exact Nat.le_refl _
  · split
    · rename_i accepted
      simp [clear] at accepted
      omega
    · split
      · rename_i accepted
        simp [clear] at accepted
        omega
      · exact Nat.le_refl _

theorem compact_at_longer_repairs_resemblance (fallback : Logic.Tense) (reference : Option Action)
    (address : Addressee) (wanted : Action)
    (longer : (compact reference address wanted).length < (compactAt fallback reference address wanted).length) :
    (Phonology.unwantedResemblance (compact reference address wanted)).isSome = true ∧
      Phonology.unwantedResemblance (compactAt fallback reference address wanted) = none := by
  dsimp only [compactAt] at longer ⊢
  split at longer <;> rename_i shape <;> simp only [shape, ite_true] <;> try omega
  split at longer <;> rename_i chosen <;> simp only [chosen, ite_true]
  · simp at chosen
    exact ⟨chosen.1.resolve_left (by omega), chosen.2.1.2⟩
  · split at longer <;> rename_i chosen <;> simp only [chosen, ite_true] <;> try omega
    simp at chosen
    exact ⟨chosen.1.resolve_left (by omega), chosen.2.1.2⟩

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

end Laiu.Preference
