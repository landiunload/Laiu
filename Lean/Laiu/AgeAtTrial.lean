import Laiu.Pronouns
import Laiu.NumberWords

/-! Опыт. Сколько полных лет прошло к событию, сколько человек прожил
    за всю жизнь и сколько времени провёл в доме — разные вопросы. -/
namespace Laiu.AgeAtTrial

open Syntax Morphology
abbrev Words := List String

inductive Scope where
  | bare | atEvent | livedBy | fromBirth | lifetime | residence
  deriving DecidableEq, Repr

structure Reading where
  who : Person
  scope : Scope
  years : Nat
  deriving DecidableEq, Repr

def Reading.render (r : Reading) : Words :=
  let person := r.who.word
  let owner := possessiveForm r.who
  let age := ["мэс","то","рукул"]
  let total := ["мэту","си","тумоам"]
  let since := total ++ ["эн","викисри",owner,"лурос"]
  let lead := match r.scope with
    | .bare => [person,"вэри","ло"]
    | .atEvent => age ++ [person,"вэри","ло"]
    | .livedBy => age ++ total ++ ["си","вэрири",owner,"ри","ло"]
    | .fromBirth => since ++ ["то","рукул","ри","ло"]
    | .lifetime => since ++ ["вэлори",owner,"ри"]
    | .residence => [person,"вэри","ло","ин","то","там"]
  lead ++ NumberWords.spell r.years ++ ["тумо"]

private def decode (ws : Words) : Option Reading := do
  let (who, scope, tail) ← match ws with
    | p :: "вэри" :: "ло" :: "ин" :: "то" :: "там" :: xs =>
      pure (← readPerson p, Scope.residence, xs)
    | p :: "вэри" :: "ло" :: xs => pure (← readPerson p, Scope.bare, xs)
    | "мэс" :: "то" :: "рукул" :: p :: "вэри" :: "ло" :: xs =>
      pure (← readPerson p, Scope.atEvent, xs)
    | "мэс" :: "то" :: "рукул" :: "мэту" :: "си" :: "тумоам" ::
          "си" :: "вэрири" :: p :: "ри" :: "ло" :: xs =>
      pure (← Possessives.parse [p], Scope.livedBy, xs)
    | "мэту" :: "си" :: "тумоам" :: "эн" :: "викисри" :: p :: "лурос" :: rest =>
      let who ← Possessives.parse [p]
      match rest with
      | "то" :: "рукул" :: "ри" :: "ло" :: xs => pure (who, Scope.fromBirth, xs)
      | "вэлори" :: q :: "ри" :: xs =>
        guard (p == q)
        pure (who, Scope.lifetime, xs)
      | _ => none
    | _ => none
  guard ([Person.speaker,.listener,.man,.woman,.neutral,.polite].contains who)
  guard (tail.getLast? == some "тумо")
  return ⟨who,scope,← NumberWords.parse tail.dropLast⟩

def parse (ws : Words) : Option Reading := do
  let normalized := Pronouns.normalize ws
  let r ← decode normalized
  if r.render = normalized then some r else none

theorem faithful {ws : Words} {r : Reading} (ok : parse ws = some r) :
    r.render = Pronouns.normalize ws ∧ NumberWords.parse (NumberWords.spell r.years) = some r.years := by
  obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  exact ⟨by assumption, NumberWords.parse_spell _⟩

/-- Точки — начала месяцев на единой шкале. История полна до now,
    отсутствие даты смерти означает жизнь на эту дату. Если история
    неизвестна или местоимение имеет несколько кандидатов, их не склеиваем. -/
structure Life where
  birth : Nat
  death : Option Nat
  home : List (Nat × Nat)

structure Scene where
  now : Nat
  resolve : Person → List Life
  events : List Nat

def interval (start stop : Nat) : Option Nat :=
  if start ≤ stop then some ((stop - start) / 12) else none

/-- Попытка назвать возраст предполагает, что в этот момент человек жив.
    Явное расстояние от рождения само по себе этого не предполагает. -/
def measure (scope : Scope) (s : Scene) (life : Life) : Option Nat := do
  guard (life.birth ≤ s.now)
  if let some d := life.death then guard (life.birth < d && d ≤ s.now)
  let last := life.death.getD s.now
  match scope with
  | .bare => none
  | .lifetime => interval life.birth (← life.death)
  | .residence =>
    let [(a,b)] := life.home | none
    guard (life.birth ≤ a && a < b && b ≤ last)
    interval a b
  | .atEvent | .livedBy | .fromBirth =>
    let [t] := s.events | none
    guard (life.birth ≤ t && t < s.now)
    if scope == .atEvent then guard (t < last)
    interval life.birth (if scope == .livedBy then min t last else t)

def evaluate (ws : Words) (s : Scene) : Option Bool := do
  let r ← parse ws
  let [life] := s.resolve r.who | none
  return (← measure r.scope s life) == r.years

theorem age_requires_life {ws s p n answer}
    (read : parse ws = some ⟨p,.atEvent,n⟩) (ok : evaluate ws s = some answer) :
    ∃ life t, s.resolve p = [life] ∧ s.events = [t] ∧ life.birth ≤ t ∧
      t < s.now ∧ t < life.death.getD s.now ∧ answer = ((t - life.birth) / 12 == n) := by
  simp [evaluate, read] at ok
  split at ok <;> try contradiction
  rename_i life found
  refine ⟨life, ?_⟩
  cases events : s.events with
  | nil => cases death : life.death <;> simp [measure, events, death, guard] at ok
  | cons t ts =>
    cases ts with
    | cons => cases death : life.death <;> simp [measure, events, death, guard] at ok
    | nil =>
      refine ⟨t, found, rfl, ?_⟩
      cases death : life.death <;> simp [measure, events, death, interval, guard] at ok
      all_goals repeat' split at ok <;> simp_all [failure]

private def alive : Life := ⟨5,none,[(125,149)]⟩
private def scene (l : Life) : Scene := ⟨1100,fun p => if p == .woman then [l] else [],[1013]⟩
private def check (text : String) (s : Scene) := evaluate (text.splitOn " ") s
private def short := "мэс то рукул о вэри ло оким оти тумо"
private def byTime := "мэс то рукул мэту си тумоам си вэрири суло ри ло оким оти тумо"
private def elapsed := "мэту си тумоам эн викисри суло лурос то рукул ри ло оким оти тумо"
private def entire := "мэту си тумоам эн викисри суло лурос вэлори суло ри оким оти тумо"
private def home := "о вэри ло ин то там кити тумо"

#guard check "о вэри ло оким оти тумо" (scene alive) == none
#guard check short (scene alive) == some true
#guard check short {scene alive with events := [1012]} == some false
#guard check short {scene alive with events := []} == none
#guard check short {scene alive with events := [1012,1013]} == none
#guard check short {scene alive with resolve := fun _ => [alive,alive]} == none
#guard check short {scene alive with events := [4]} == none
#guard check short {scene alive with events := [1100]} == none
#guard check byTime (scene alive) == some true
#guard check elapsed (scene alive) == some true
#guard check entire (scene alive) == none
#guard check home (scene alive) == some true
#guard check home (scene {alive with home := [(125,149),(210,520)]}) == none
#guard check "о вэри ло ин то там оким оти тумо" (scene alive) == some false

private def after := scene {alive with death := some 1030}
private def before := scene {alive with death := some 1007}
#guard check short after == some true
#guard check entire after == some false
#guard check short before == none
#guard check elapsed before == some true
#guard check byTime before == some false
#guard check entire (scene {alive with death := some 1013}) == some true
#guard check short (scene {alive with death := some 1013}) == none

#guard ["мэту си тумоам эн викисри суло лурос вэлори сулу ри оким оти тумо",
        "мэс то рукул о вэри ло оким оким тумо",
        "мэс то рукул о вэри ло оким оти тум",
        "вэну суло ри ло оким оти тумо",
        "оо вэри ло оким оти тумо"].all (fun s => (parse (s.splitOn " ")).isNone)

end Laiu.AgeAtTrial
