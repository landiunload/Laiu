import Laiu.CompoundExperiment
import Laiu.DialogueDetails
import Laiu.EmotionalReplies

/-! Isolated proposals. No extension of the stock lexicon or its parsers. -/
namespace Laiu.DialogueTrial

open Morphology Syntax Particles CompoundExperiment

inductive Day where
  | yesterday | today | tomorrow
  deriving DecidableEq, Repr

def Day.ending : Day → String
  | .yesterday => "ло"
  | .today => "лэ"
  | .tomorrow => "лу"

def Day.word (d : Day) := "тум" ++ d.ending

def days := [Day.yesterday, .today, .tomorrow]

def readDay (s : String) := days.find? (fun d => d.word == s)

def Day.atDate (d : Day) (anchor : Int) : Int :=
  match d with
  | .yesterday => anchor - 1
  | .today => anchor
  | .tomorrow => anchor + 1

theorem read_day (d : Day) : readDay d.word = some d := by cases d <;> decide

theorem date_distinct (d e : Day) (anchor : Int) :
    d.atDate anchor = e.atDate anchor ↔ d = e := by
  cases d <;> cases e <;> simp [Day.atDate] <;> omega

def alreadyHere : List String → Option (Person × String × Question)
  | ["мэс", subject, "ри", place, marker] => do
    if (Deixis.read place).map Prod.snd != some .place then none
    return (← readPerson subject, place, ← readQuestion marker)
  | _ => none

/-- In a polite request for a repeat, the object must be explicit. -/
def repeatRequest : List String → Option Deixis.Distance
  | ["малэ", "мо", "ролу", "мит", object] => do
    let (distance, .one) ← Deixis.read object | none
    return distance
  | _ => none

example : alreadyHere ["мэс","а","ри","то","эм"] = none ∧
    repeatRequest ["малэ","мо","ролу","мит"] = none ∧
    repeatRequest ["малэ","мо","ролу","мит","тоу"] = none := by decide

inductive Contact where
  | waitFor | help | hug
  deriving DecidableEq, Repr

def Contact.word : Contact → String
  | .waitFor => "тун"
  | .help => "пум"
  | .hug => "вэл"

def contacts := [Contact.waitFor, .help, .hug]

def readContact (w : String) := contacts.find? (fun c => c.word == w)

def trialNouns := ["мэра", "мэми", "пур", "тум"]
def trialVerbs := contacts.map Contact.word
def trialAdjective := "вэн"
def standalone := ["лав", "нэн", "лан", "рэв", "лэм", "мэс", "малэ"]

def proposed : List String :=
  (trialVerbs.flatMap verbFamily) ++
  (trialNouns.flatMap fun n => [n, n ++ pluralSuffix, affectionateForm n]) ++
  [trialAdjective, trialAdjective ++ qualitySuffix, trialAdjective ++ qualitySuffix ++ pluralSuffix,
   trialAdjective ++ mannerSuffix, superlative trialAdjective] ++ standalone ++ days.map Day.word

/-- Production and recovery of a two-person action. The implicit actor only
    has a value when the addressee is one known individual. -/
structure Action where
  who : Person
  verb : Contact
  future : Bool
  whom : Person
  deriving DecidableEq, Repr

def Action.body (a : Action) : List String :=
  [a.verb.word] ++ (if a.future then ["лу"] else []) ++ [a.whom.word]

def readAction (who : Person) (ws : List String) : Option Action := do
  let v :: tail := ws | none
  let verb ← readContact v
  let (future, obj) ← match tail with
    | [o] => some (false, o)
    | ["лу", o] => some (true, o)
    | _ => none
  let whom ← readPerson obj
  if who == whom && (who == .speaker || who == .listener) then none
  return ⟨who, verb, future, whom⟩

def ask (short : Bool) (a : Action) : List String :=
  (if short && a.who == .listener then [] else [a.who.word]) ++ a.body ++ ["эм"]

def parseAsk (active : Option Directives.Addressee) (words : List String) : Option Action := do
  if words.getLast? != some "эм" then none
  let first :: tail := words.dropLast | none
  if let some who := readPerson first then readAction who tail
  else if active == some .one then readAction .listener (first :: tail)
  else none

theorem listener_question (v : Contact) (f : Bool) (o : Person) (h : o ≠ .listener) :
    let a : Action := ⟨.listener, v, f, o⟩
    parseAsk (some .one) (ask true a) = some a ∧
    parseAsk none (ask false a) = some a ∧
    parseAsk none (ask true a) = none ∧
    (ask true a).length + 1 = (ask false a).length := by
  have diff : (.listener : Person) ≠ o := Ne.symm h
  have verb : readContact v.word = some v := by cases v <;> decide
  have noPerson : readPerson v.word = none := by cases v <;> decide
  cases f <;> simp [ask, Action.body, parseAsk, readAction, readPerson_word,
    noPerson, verb, diff]

/-- Restrict alternatives to a single quality, keeping both choices accessible. -/
def choices (ws : List String) : Option (String × String) := do
  let ["эмас", "эн", first, "эла", second] := ws | none
  if first == second || !adjectives.contains first || !adjectives.contains second then none
  return (first, second)

def selectFrom (ws : List String) : Option (String × Person × Voice.Verb) := do
  let ["эмас", "эн", group, subject, action] := ws | none
  let ⟨stem, .plural⟩ ← readNounForm group | none
  let who ← readPerson subject <|> readClearPerson subject
  let verb ← Voice.readVerb action
  return (stem, who, verb)

theorem selectFrom_clear (group action : String) (p : Person) :
    selectFrom ["эмас", "эн", group, p.clearWord, action] =
      selectFrom ["эмас", "эн", group, p.word, action] := by
  have same : (readPerson p.clearWord <|> readClearPerson p.clearWord) =
      (readPerson p.word <|> readClearPerson p.word) := by cases p <;> decide
  simp only [selectFrom, same]

/-- An ordered pair question denotes a relation, not a claim of reciprocity. -/
def askPair : List String → Option Voice.Verb
  | ["эмир", action, "эмир"] => Voice.readVerb action
  | _ => none

/-- The two gaps are independent. Changing their fillers can change the answer. -/
def orderedAnswers {α : Type} (people : List α) (r : α → α → Bool) : List (α × α) :=
  people.flatMap fun x => (people.filter (r x)).map fun y => (x, y)

theorem ordered_answers_spec {α : Type} (people : List α) (r : α → α → Bool) (x y : α) :
    (x, y) ∈ orderedAnswers people r ↔ x ∈ people ∧ y ∈ people ∧ r x y = true := by
  simp [orderedAnswers, and_assoc]
  constructor
  · rintro ⟨a, ha, b, hb, yes, rfl, rfl⟩
    exact ⟨ha, hb, yes⟩
  · rintro ⟨hx, hy, yes⟩
    exact ⟨x, hx, y, hy, yes, rfl, rfl⟩

example : orderedAnswers [true, false] (fun x y => x && !y) = [(true, false)] := by decide

inductive Role where
  | beside | behind | companion | until | topic | recipient
  deriving DecidableEq, Repr

def Role.word : Role → String
  | .beside => "лав"
  | .behind => "нэн"
  | .companion => "лан"
  | .until => "рэв"
  | .topic => "лэм"
  | .recipient => "куа"

def roles := [Role.beside, .behind, .companion, .until, .topic, .recipient]

def readRoles : List String → Option (List (Role × String))
  | [] => some []
  | rel :: obj :: rest => do
    let role ← roles.find? (fun r => r.word == rel)
    if (readPerson obj).isNone && (readNounForm obj).isNone && !trialNouns.contains obj then none
    let tail ← readRoles rest
    if tail.any (fun p => p.1 == role) then none
    return (role, obj) :: tail
  | _ => none

def placeQuestion : List String → Option (Person × Person × Question)
  | [p, "та", "тэ", "эмбо", q, "ри", "эт", marker] => do
    return (← readPerson p, ← readPerson q, ← readQuestion marker)
  | _ => none

theorem place_question_preserves_roles (subject target : Person) (q : Question) :
    placeQuestion [subject.word, "та", "тэ", "эмбо", target.word, "ри", "эт", q.word] =
      some (subject, target, q) := by
  simp [placeQuestion, readPerson_word, read_question_word]

example : readRoles ["лан", "и", "лан", "а"] = none ∧
    readRoles ["нэн"] = none ∧ readRoles ["лав", "арун"] = none ∧
    placeQuestion ["и", "та", "тэ", "эмбо", "а", "ри", "эм"] = none := by decide

/-- A wish names a recipient. Only a reply to the sole previous listener-directed
    wish can reuse the content. The new recipient is interpreted in the new turn. -/
structure Wish where
  quality : String
  theme : String
  deriving DecidableEq, Repr

def Wish.words (w : Wish) : List String :=
  [w.quality, w.theme ++ pluralSuffix, "куа", "а"]

def readWish : List String → Option Wish
  | [adj, noun, "куа", "а"] => do
    let [base] := (nouns ++ trialNouns).filter (fun n => n ++ pluralSuffix == noun) | none
    if !adjectives.contains adj then none
    return ⟨adj, base⟩
  | _ => none

open EmotionalReplies in
def echo (pending : List (Turn × Wish)) (now : Turn) (ws : List String) :
    Option (Wish × Nat) := do
  let [(turn, w)] := pending | none
  if !now.reverses turn || ws != ["на", "куа", "а"] then none
  return (w, now.listener)

open EmotionalReplies in
theorem echo_changes_recipient (a b : Turn) (w : Wish) (ok : b.reverses a = true) :
    echo [(a, w)] b ["на", "куа", "а"] = some (w, a.speaker) ∧ a.speaker ≠ a.listener := by
  obtain ⟨different, _, receives, _⟩ := reversed_roles ok
  simp [echo, ok, receives, different]

example : choices ["эмас", "эн", "пар", "эла", "пар"] = none ∧
    choices ["эмас", "эн", "пар", "эу", "нар"] = none ∧
    selectFrom ["эмас", "эн", "ари", "а", "пи"] = none ∧
    parseAsk (some .group) ["тун", "лу", "и", "эм"] = none ∧
    parseAsk (some .one) ["и", "вэл", "и", "эм"] = none := by decide

/-- Recompute reachability at each boundary. After normalization the last
    sound of the preceding word can also be the first of the next word.
    Every step consumes a new sound. Repeating a sound with zero progress
    never makes a previously unreachable end position reachable. -/
def canSplit (stockWords : Std.HashSet String) (word : String) (loss : Bool) : Bool := Id.run do
  let chars := word.toList
  let mut reachable := #[true]
  for stop in [1:chars.length+1] do
    let mut found := false
    for start in [0:stop] do
      if start == 0 && stop == chars.length then continue
      if !reachable[start]! && !(loss && start + 1 < stop && reachable[start+1]!) then continue
      if stockWords.contains (String.ofList ((chars.take stop).drop start)) then
        found := true
        break
    reachable := reachable.push found
  return reachable.back!

/-- Optional speech experiment for a *closed* relative phrase. Peers must
    include all candidate spellings, including ones that are unsafe to emit. -/
def shorten (vocab peers : Std.HashSet String) (link : String) (a : Actor) : Option String :=
  let w := encode (.linked link) a
  let heard := Phonology.withoutSoundLength w
  if Phonology.vowelBeats link == 1 && peers.contains heard &&
      !vocab.contains heard && !canSplit peers heard true &&
      decode (.linked link) w == some a then some w else none

theorem saving_has_reading {vocab peers : Std.HashSet String} {link w : String} {a : Actor}
    (h : shorten vocab peers link a = some w) :
    decode (.linked link) w = some a ∧
    ((fullName a).map Phonology.vowelBeats).sum = Phonology.vowelBeats w + 2 ∧
    canSplit peers (Phonology.withoutSoundLength w) true = false := by
  simp only [shorten] at h
  split at h
  · rename_i valid
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at valid
    obtain ⟨⟨⟨⟨one, _⟩, _⟩, noSplit⟩, read⟩ := valid
    exact ⟨read, linked_saves_two a link one, noSplit⟩
  · contradiction

theorem shortened_singular {vocab peers : Std.HashSet String} {link w n : String}
    {verb : Voice.Verb} (h : shorten vocab peers link ⟨n, verb, .singular⟩ = some w)
    {other : Actor} (inside : other ∈ candidates) (spelling : encode (.linked link) other = w)
    {α : Type} (m : Model α) (x : α) :
    other.number = .singular ∧ (meaning m other.patient other.verb x ↔ relative m verb n x) :=
  singular_decode (saving_has_reading h).1 inside spelling m x

end Laiu.DialogueTrial
