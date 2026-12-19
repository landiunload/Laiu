import Laiu.Phonology

/-! Affirmative answers to "where is X?" with a single nominal subject.
    The noun test is a parameter so a trial lexicon never enters the canon. -/
namespace Laiu.ObjectLocations

open Syntax

abbrev Words := List String

structure Topic where
  subject : String
  time : Time
  deriving DecidableEq, Repr

inductive Position where
  | inside | onTop | above | below
  deriving DecidableEq, Repr

def Position.word : Position → String
  | .inside => "ин"
  | .onTop => "ба"
  | .above => "бо"
  | .below => "ни"

structure Fact where
  topic : Topic
  position : Position
  landmark : String
  deriving DecidableEq, Repr

def Topic.ask (q : Topic) : Words := ["эмбо", q.subject, "ри"] ++ q.time.words

def Fact.full (f : Fact) : Words :=
  [f.topic.subject, "ри"] ++ f.topic.time.words ++ [f.position.word, f.landmark]

def Fact.short (f : Fact) : Words :=
  if f.position = .inside then [f.landmark] else [f.position.word, f.landmark]

abbrev NounTest := String → Bool

def canonical : NounTest := fun w => (Morphology.readNounForm w).isSome

def readTopic (noun : NounTest) : Words → Option Topic
  | "эмбо" :: n :: "ри" :: rest =>
    let (t, tail) := takeTime rest
    if noun n && tail.isEmpty then some ⟨n,t⟩ else none
  | _ => none

private def position : String → Option Position
  | "ин" => some .inside
  | "ба" => some .onTop
  | "бо" => some .above
  | "ни" => some .below
  | _ => none

private def locate (noun : NounTest) (q : Topic) (p l : String) : Option Fact := do
  guard (noun l)
  return ⟨q, ← position p, l⟩

def readFull (noun : NounTest) : Words → Option Fact
  | n :: "ри" :: rest => do
    guard (noun n)
    let (t, tail) := takeTime rest
    let [p,l] := tail | none
    locate noun ⟨n,t⟩ p l
  | _ => none

/-- An unsupported open question is a reason to keep the full answer.
    Filtering it out could manufacture uniqueness. -/
def context (noun : NounTest) : List Words → Option Topic
  | [] => none
  | first :: rest => do
    let q ← readTopic noun first
    guard (rest.all fun words => readTopic noun words == some q)
    return q

def recover (noun : NounTest) (questions : List Words) (answer : Words) : Option Fact := do
  let q ← context noun questions
  match answer with
  | [l] => locate noun q "ин" l
  | [p,l] => locate noun q p l
  | _ => none

def compact (noun : NounTest) (questions : List Words) (words : Words) : Words :=
  match readFull noun words with
  | none => words
  | some f => if context noun questions = some f.topic then f.short else words

theorem read_question (noun : NounTest) (q : Topic) (ok : noun q.subject = true) :
    readTopic noun q.ask = some q := by
  obtain ⟨n,t⟩ := q
  cases t <;> simp_all [Topic.ask, readTopic, takeTime, Time.words]

theorem read_full (noun : NounTest) (f : Fact) (s : noun f.topic.subject = true)
    (l : noun f.landmark = true) : readFull noun f.full = some f := by
  obtain ⟨⟨n,t⟩,p,b⟩ := f
  cases t <;> cases p <;>
    simp_all [readFull, Fact.full, Time.words, takeTime, locate, position, Position.word, guard]

theorem context_unanimous {noun : NounTest} {qs : List Words} {q : Topic}
    (h : context noun qs = some q) {w : Words} (inside : w ∈ qs) :
    readTopic noun w = some q := by
  cases qs with
  | nil => simp at inside
  | cons a rest =>
    simp [context, Option.bind_eq_some_iff, guard] at h
    rcases h with ⟨hr, agree⟩
    rcases List.mem_cons.mp inside with rfl | member
    · exact hr
    · exact agree w member

theorem recover_short {noun : NounTest} {qs : List Words} (f : Fact)
    (active : context noun qs = some f.topic) (l : noun f.landmark = true) :
    recover noun qs f.short = some f := by
  obtain ⟨q,p,b⟩ := f
  cases p <;> simp_all [recover, Fact.short, Position.word, locate, position, guard]

/-- Every changed answer has *two successful* parses of the same fact.
    This covers arbitrary input, including malformed long answers. -/
theorem compact_sound {noun : NounTest} {qs : List Words} {ws : Words}
    (changed : compact noun qs ws ≠ ws) :
    ∃ f, readFull noun ws = some f ∧ recover noun qs (compact noun qs ws) = some f := by
  unfold compact at *
  split at changed
  · contradiction
  next f parsed =>
    split at changed
    next active =>
      refine ⟨f, parsed, ?_⟩
      rw [ite_eq_left active]
      apply recover_short f active
      unfold readFull at parsed
      split at parsed
      · simp [Option.bind_eq_some_iff, guard] at parsed
        obtain ⟨_, parsed⟩ := parsed
        split at parsed
        · simp [locate, Option.bind_eq_some_iff, guard] at parsed
          obtain ⟨ok, _, _, rfl⟩ := parsed
          exact ok
        · contradiction
      · contradiction
    · contradiction

/-- No one-word answer can assert contact, height or depth. -/
theorem bare_inside {noun : NounTest} {qs : List Words} {w : String} {f : Fact}
    (h : recover noun qs [w] = some f) : f.position = .inside := by
  simp [recover, locate, position, guard, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

/-- Only for standalone assertions, with no inherited tense or contrastive focus. -/
def Fact.meaning (f : Fact) : String × Logic.Tense × Position × String :=
  (f.topic.subject, f.topic.time.resolved, f.position, f.landmark)

def Fact.explicitTime (f : Fact) : Fact :=
  if f.topic.time = .implicit then {f with topic.time := .present} else f

theorem explicit_time_meaning (f : Fact) : f.explicitTime.meaning = f.meaning := by
  obtain ⟨⟨n,t⟩,p,b⟩ := f
  cases t <;> rfl

def heard (ws : Words) : String := Phonology.withoutSoundLength (String.join ws)

/-- In the short-answer inventory each sound key must be checked against
    *both* the marked and the bare answers, including their longer variants. -/
def Fact.marked (f : Fact) : Words := [f.position.word, f.landmark]

def proposals (f : Fact) : List Words := [f.short, f.marked, f.full, f.explicitTime.full]

def interpret (noun : NounTest) (qs : List Words) (answer : Words) : Option Fact :=
  if answer.length ≤ 2 then recover noun qs answer else readFull noun answer

/-- The supplied index records all competing interpretations in the tested inventory.
    An absent entry or an unsupported parse cannot establish a safe shortening. -/
abbrev Index := Std.HashMap String (List Fact)

def unique (index : Index) (ws : Words) (f : Fact) : Bool :=
  match index[heard ws]? with
  | some (first :: rest) => first.meaning == f.meaning && rest.all (·.meaning == f.meaning)
  | _ => false

def suggest (noun : NounTest) (qs : List Words) (index : Index) (f : Fact) : Option Words :=
  (proposals f).find? fun ws =>
    unique index ws f && match interpret noun qs ws with
      | some r => r.meaning == f.meaning
      | none => false

theorem unique_agrees {index : Index} {ws : Words} {f r : Fact} {readings : List Fact}
    (ok : unique index ws f = true) (atKey : index[heard ws]? = some readings)
    (member : r ∈ readings) : r.meaning = f.meaning := by
  cases readings with
  | nil => simp at member
  | cons first rest =>
    simp [unique, atKey] at ok
    rcases List.mem_cons.mp member with rfl | inside
    · exact ok.1
    · exact ok.2 r inside

theorem suggest_sound {noun : NounTest} {qs : List Words} {index : Index} {f : Fact}
    {ws : Words} (ok : suggest noun qs index f = some ws) :
    unique index ws f = true ∧
      ∃ r, interpret noun qs ws = some r ∧ r.meaning = f.meaning := by
  unfold suggest at ok
  have h := List.find?_some ok
  cases parsed : interpret noun qs ws with
  | none => simp [parsed] at h
  | some r =>
    simp [parsed] at h
    exact ⟨h.1, r, rfl, h.2⟩

end Laiu.ObjectLocations
