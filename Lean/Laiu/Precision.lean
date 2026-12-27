import Laiu.NumberWords
import Laiu.RepeatScopeTrial

/-! Compact statements with independent condition, source, possibility, continuation
and calendar reference. The nouns тумо and тэпоум come from the PUD vocabulary. -/
namespace Laiu.Precision

open Syntax (Person Time readPerson readClearPerson)
open RepeatScopeTrial (Action Frame readAction)

abbrev Words := List String
abbrev Year := {n : Nat // 0 < n ∧ n < 10000}

inductive Distance where
  | near | far
  deriving DecidableEq, Repr

inductive Anchor where
  | absent | point (side : Distance) | named (year : Year)
  deriving DecidableEq, Repr

def Anchor.words : Anchor → Words
  | .absent => []
  | .point .near => ["ин","то","тумо"]
  | .point .far => ["ин","во","тумо"]
  | .named y => ["ин","ит"] ++ NumberWords.spell y.val ++ ["тумо"]

def readAnchor : Words → Option Anchor
  | [] => some .absent
  | ["ин","то","тумо"] => some (.point .near)
  | ["ин","во","тумо"] => some (.point .far)
  | "ин" :: "ит" :: tail => do
    guard (tail.getLast? = some "тумо")
    let n ← NumberWords.parse tail.dropLast
    if h : 0 < n ∧ n < 10000 then some (.named ⟨n,h⟩) else none
  | _ => none

theorem read_anchor (a : Anchor) : readAnchor a.words = some a := by
  match a with
  | .absent | .point .near | .point .far => rfl
  | .named y => simp [Anchor.words, readAnchor, NumberWords.parse_spell, y.property, guard]

/-- Supply both interlocutors' shared candidates for each side, without guessing
from the tense or from the order in which years were mentioned. -/
abbrev Context := Distance → List Year

def unique (ys : List Year) : Option Year :=
  match ys.eraseDups with
  | [y] => some y
  | _ => none

/-- Outer none means unresolved. Inner none means no year was specified. -/
def resolve (ctx : Context) : Anchor → Option (Option Year)
  | .absent => some none
  | .named y => some (some y)
  | .point d => (unique (ctx d)).map some

def refer (ctx : Context) (side : Distance) (y : Year) : Anchor :=
  if unique (ctx side) = some y then .point side else .named y

theorem refer_recovers (ctx : Context) (d : Distance) (y : Year) :
    resolve ctx (refer ctx d y) = some (some y) := by
  unfold refer
  split <;> simp_all [resolve]

/-- A bare action states something different from a duty to perform it. -/
inductive Clause where
  | simple (who : Person) (verb : Action) (time : Time)
  | modal (frame : Frame)
  deriving DecidableEq, Repr

def Clause.words : Clause → Words
  | .simple p a t => p.word :: a.word :: t.words
  | .modal f => f.render

def readClause (ws : Words) : Option Clause :=
  (RepeatScopeTrial.parse ws).map Clause.modal <|> (do
    let subj :: verb :: tail := ws | none
    let p ← readPerson subj <|> readClearPerson subj
    let (t, []) := Syntax.takeTime tail | none
    return .simple p (← readAction verb) t)

theorem read_clause (c : Clause) : readClause c.words = some c := by
  cases c with
  | modal f => simp [Clause.words, readClause, RepeatScopeTrial.parse_render]
  | simple p a t =>
    have h : Modality.readOperator a.word = none := by cases a <;> rfl
    have act : readAction a.word = some a := by cases a <;> rfl
    have time : Syntax.takeTime t.words = (t, []) := by cases t <;> rfl
    simp [Clause.words, readClause, RepeatScopeTrial.parse, Syntax.readPerson_word, h, act, time]

structure Message where
  condition : Option Clause
  estimate : Bool
  possible : Bool
  claim : Clause
  year : Anchor
  deriving DecidableEq, Repr

def Message.words (m : Message) : Words :=
  let main := m.claim.words ++ m.year.words
  let body := if m.possible then "эли" :: main else main
  let report := if m.estimate then "мэн" :: "тэпоум" :: "," :: body else body
  match m.condition with
  | none => report
  | some c => "им" :: (c.words ++ "," :: report)

private def cut (mark : String) : Words → Words × Words
  | [] => ([], [])
  | h :: t =>
    if h = mark then ([], h :: t) else
      let (xs, ys) := cut mark t
      (h :: xs, ys)

private theorem before (mark : String) (xs ys : Words) (fresh : mark ∉ xs)
    (boundary : ys = [] ∨ ys.head? = some mark) :
    cut mark (xs ++ ys) = (xs,ys) := by
  induction xs with
  | nil => cases ys <;> simp_all [cut]
  | cons h t ih => simp_all [cut] <;> exact Ne.symm fresh.1

private theorem clean (c : Clause) (mark : String)
    (tag : mark ∈ ["ин", ",", "им", "эли", "мэн"]) : mark ∉ c.words := by
  have person (p : Person) : p.word ∉ ["ин", ",", "им", "эли", "мэн"] := by cases p <;> decide
  have verb (a : Action) : a.word ∉ ["ин", ",", "им", "эли", "мэн"] := by cases a <;> decide
  have op (o : Modality.Operator) : o.word ∉ ["ин", ",", "им", "эли", "мэн"] := by cases o <;> decide
  have time (t : Time) : mark ∉ t.words := by
    cases t <;> simp [Time.words] <;> rintro rfl <;> contradiction
  have safe {x : String} (h : x ∉ ["ин", ",", "им", "эли", "мэн"]) : mark ≠ x := by
    rintro rfl
    exact h tag
  cases c with
  | simple p a t => simp [Clause.words, safe (person p), safe (verb a), time]
  | modal f =>
    rcases f with ⟨p,o,t,a,s⟩
    cases s <;> simp [Clause.words, RepeatScopeTrial.Frame.render, RepeatScopeTrial.body,
      safe (person p), safe (op o), safe (verb a), time]

private def readMain (cond : Option Clause) (estimate possible : Bool) (ws : Words) :
    Option Message := do
  let (body, date) := cut "ин" ws
  return ⟨cond, estimate, possible, ← readClause body, ← readAnchor date⟩

private def readForce (cond : Option Clause) (estimate : Bool) (ws : Words) :=
  if ws.head? = some "эли" then readMain cond estimate true ws.tail
  else readMain cond estimate false ws

private def readSource (cond : Option Clause) (ws : Words) : Option Message := do
  if ws.head? = some "мэн" then
    let "тэпоум" :: "," :: rest := ws.tail | none
    readForce cond true rest
  else readForce cond false ws

def parse (ws : Words) : Option Message := do
  if ws.head? = some "им" then
    let (given, "," :: after) := cut "," ws.tail | none
    readSource (some (← readClause given)) after
  else readSource none ws

private theorem first (c : Clause) (y : Anchor) (mark : String)
    (tag : mark ∈ ["им", "эли", "мэн"]) : (c.words ++ y.words).head? ≠ some mark := by
  intro h
  have notEmpty : c.words ≠ [] := by cases c <;> simp [Clause.words, RepeatScopeTrial.Frame.render]
  have no := clean c mark (by simp_all)
  cases eq : c.words with
  | nil => exact notEmpty eq
  | cons a t => simp_all

theorem parse_words (m : Message) : parse m.words = some m := by
  rcases m with ⟨given, e, p, c, y⟩
  have bound : y.words = [] ∨ y.words.head? = some "ин" := by
    match y with
    | .absent => exact .inl rfl
    | .point .near | .point .far | .named _ => exact .inr rfl
  have body := before "ин" c.words y.words (clean c _ (by decide)) bound
  have split (a : Clause) (xs : Words) :
      cut "," (a.words ++ "," :: xs) = (a.words, "," :: xs) :=
    before "," _ _ (clean a _ (by decide)) (.inr rfl)
  have noIf := first c y "им" (by decide)
  have noMay := first c y "эли" (by decide)
  have noEstimate := first c y "мэн" (by decide)
  cases given <;> cases e <;> cases p <;>
    simp [-List.head?_append, Message.words, parse, readSource, readForce, readMain, split, body, read_clause,
      read_anchor, noIf, noMay, noEstimate]

theorem unambiguous : Function.Injective Message.words := by
  intro a b eq
  simpa only [parse_words, Option.some.injEq] using congrArg parse eq

/-- Make the year self-contained for a new conversation, without changing
the guard, source, force or predicate. An unresolved pointer never disappears. -/
def expand (ctx : Context) (ws : Words) : Option Message := do
  let m ← parse ws
  let y ← resolve ctx m.year
  return { m with year := match y with
    | none => .absent
    | some n => .named n }

theorem transfer (ctx : Context) (m : Message) (d : Distance) (y : Year) :
    expand ctx { m with year := refer ctx d y }.words = some { m with year := .named y } := by
  simp [expand, parse_words, refer_recovers]

theorem stable_after_transfer {ctx : Context} {ws : Words} {m : Message}
    (ok : expand ctx ws = some m) (next : Context) :
    expand next m.words = some m := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases y <;> cases h <;> simp [expand, parse_words, resolve]

/-- Conservative extraction for a listener. A direct claim is an assertion
by the speaker, not a certificate that the reported event actually happened. -/
def assertedAction (m : Message) : Option (Person × Action × Time × Anchor) :=
  match m with
  | ⟨none, false, false, .simple p a t, y⟩ => some (p,a,t,y)
  | _ => none

theorem no_promotion {ctx : Context} {ws : Words} {m : Message}
    (ok : expand ctx ws = some m) {p a t y}
    (claim : assertedAction m = some (p,a,t,y)) :
    ∃ original, parse ws = some ⟨none,false,false,.simple p a t,original⟩ := by
  obtain ⟨⟨given, e, may, body, date⟩, src, h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  cases given <;> cases e <;> cases may <;> cases body <;>
    simp_all [assertedAction]

private def twoDistant : Context
  | .far => [⟨2024,by decide⟩, ⟨2025,by decide⟩]
  | .near => [⟨2026,by decide⟩]

example : expand twoDistant ["о","ки","ло","ин","во","тумо"] = none := by decide
example : (parse ["им","о","ки","ло",",","эли","и","тил","лу","тил","киран"]).isSome ∧
    parse ["им","о","ки","ло"] = none ∧
    parse ["эли","и","тил","тил","лу","киран"] = none := by decide

end Laiu.Precision
