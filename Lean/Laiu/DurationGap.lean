import Laiu.Modality
import Laiu.NumberWords
import Laiu.Phonology

/-! Опыт. Отсчёт ведётся от явно названного начала второго действия.
    Число внутри сообщения об ожидании измеряет его длительность.
    Число перед рэв задаёт отступ только при названной границе ожидания. -/
namespace Laiu.DurationGap

open Syntax
abbrev Words := List String

inductive UnitName where
  | minutes | hours
  deriving DecidableEq, Repr

def UnitName.word : UnitName → String
  | .minutes => "тилис"
  | .hours => "томис"

structure Measure where
  number : Nat
  unit : UnitName
  deriving DecidableEq, Repr

def Measure.minutes (m : Measure) :=
  match m.unit with
  | .minutes => m.number
  | .hours => m.number * 60

def Measure.render (m : Measure) := NumberWords.spell m.number ++ [m.unit.word]

private def readMeasure (xs : Words) : Option Measure := do
  let unit ← match xs.getLast? with
    | some "томис" => some UnitName.hours
    | some "тилис" => some UnitName.minutes
    | _ => none
  let n ← NumberWords.parse xs.dropLast
  return ⟨n, unit⟩

inductive Activity where
  | walk | sleep
  deriving DecidableEq, Repr

def Activity.word : Activity → String
  | .walk => "ки"
  | .sleep => "но"

inductive Scope where
  | durationBefore | durationUntil | startGap | stopGap
  deriving DecidableEq, Repr

def Scope.phase : Scope → Phase
  | .startGap => .starts
  | .stopGap => .stops
  | _ => .neutral

structure Reading where
  waiter : Person
  expected : Person
  actor : Person
  activity : Activity
  scope : Scope
  measure : Measure
  deriving DecidableEq, Repr

def Reading.anchor (r : Reading) : Words :=
  [r.actor.word,"тиа",r.activity.word,"ло"]

def Reading.render (r : Reading) : Words :=
  let anchor := ["тэ"] ++ r.anchor ++ ["эт"]
  let main := [r.waiter.word] ++ r.scope.phase.words ++ ["тун","ло",r.expected.word]
  match r.scope with
  | .durationBefore => ["рэв"] ++ anchor ++ main ++ r.measure.render
  | .durationUntil => ["лурос"] ++ anchor ++ main ++ r.measure.render
  | .startGap | .stopGap => r.measure.render ++ ["рэв"] ++ anchor ++ main

private def readAnchor (xs : Words) : Option (Person × Activity) := do
  let subject :: body := xs | none
  let actor ← readPerson subject
  let .simple action ← Modality.readAction actor body | none
  let kind ← match action.verb.word with
    | "ки" => some Activity.walk
    | "но" => some Activity.sleep
    | _ => none
  return (actor,kind)

private def decompose (xs : Words) : Option Reading := do
  let initial := xs.takeWhile (· != "тэ")
  let marker ← initial.getLast?
  let .frame inner main ← Frames.parse (xs.drop initial.length) | none
  let (actor,kind) ← readAnchor (Frames.render inner)
  let subject :: tail := Frames.render main | none
  let waiter ← readPerson subject
  let (phase, tail) := takePhase tail
  let "тун" :: "ло" :: obj :: rest := tail | none
  let expected ← readPerson obj
  let (scope, amount) ← match marker, phase, initial.dropLast, rest with
    | "рэв", .neutral, [], after => some (Scope.durationBefore, after)
    | "лурос", .neutral, [], after => some (Scope.durationUntil, after)
    | "рэв", .starts, before, [] => some (Scope.startGap, before)
    | "рэв", .stops, before, [] => some (Scope.stopGap, before)
    | _, _, _, _ => none
  return ⟨waiter,expected,actor,kind,scope,← readMeasure amount⟩

/-- Отбрасывается любой непереданный признак, включая иное время,
    отрицание, иной ориентир и неназванную границу при отступе. -/
def parse (ws : Words) : Option Reading := do
  let normalized := Pronouns.normalize ws
  let r ← decompose normalized
  if r.render = normalized ∧ 0 < r.measure.number then some r else none

theorem recovered {ws : Words} {r : Reading} (ok : parse ws = some r) :
    r.render = Pronouns.normalize ws ∧ 0 < r.measure.minutes ∧
    NumberWords.parse r.measure.render.dropLast = some r.measure.number := by
  obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  rename_i checked
  obtain rfl := Option.some.inj h
  refine ⟨checked.1, ?_, ?_⟩
  · have positive := checked.2
    cases u : v.measure.unit <;> simp [Measure.minutes,u] <;> omega
  · simp [Measure.render, NumberWords.parse_spell]

/-- Весь эпизод ожидания и названный отрезок в нём. В рамке отступа
    отрезок не запрашивается, берётся непосредственно начало или конец. -/
structure Window where
  start : Nat
  finish : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

structure Scene where
  wait : Person → Person → Window
  began : Person → Activity → Nat

def fits (scope : Scope) (n : Nat) (w : Window) (anchor : Nat) : Bool :=
  let measured := w.start ≤ w.left && w.left + n == w.right && w.right ≤ w.finish
  w.start < w.finish && match scope with
    | .durationBefore => measured && w.right ≤ anchor
    | .durationUntil => measured && w.right == anchor
    | .startGap => w.start + n == anchor
    | .stopGap => w.finish + n == anchor

def Reading.holds (r : Reading) (s : Scene) : Bool :=
  fits r.scope r.measure.minutes (s.wait r.waiter r.expected) (s.began r.actor r.activity)

def evaluate (ws : Words) (s : Scene) : Option Bool :=
  (parse ws).map fun r => r.holds s

theorem interpretation {ws : Words} {r : Reading} (ok : parse ws = some r) (s : Scene) :
    evaluate ws s = some true ↔
      fits r.scope r.measure.minutes (s.wait r.waiter r.expected) (s.began r.actor r.activity) := by
  simp [evaluate, ok, Reading.holds]

def exampleScene (left right anchor : Nat) (extra : Nat := 0) : Scene :=
  ⟨fun _ _ => ⟨left,right + extra,left,right⟩, fun _ _ => anchor⟩

/-- Произвольный зазор, включая нулевой, совместим с первой рамкой. -/
theorem arbitrary_delay {ws : Words} {r : Reading} (ok : parse ws = some r)
    (duration : r.scope = .durationBefore) (left delay : Nat) :
    evaluate ws (exampleScene left (left + r.measure.minutes)
      (left + r.measure.minutes + delay)) = some true := by
  rw [interpretation ok]
  have positive := (recovered ok).2.1
  simp [exampleScene, duration, fits, positive]

/-- Лурос фиксирует правый край названного отрезка, даже если
    действительное ожидание продолжалось ещё extra минут. -/
theorem until_is_exact {ws : Words} {r : Reading} (ok : parse ws = some r)
    (untilAnchor : r.scope = .durationUntil) (left delay extra : Nat) :
    evaluate ws (exampleScene left (left + r.measure.minutes)
      (left + r.measure.minutes + delay) extra) = some true ↔ delay = 0 := by
  rw [interpretation ok]
  have positive := (recovered ok).2.1
  simp [exampleScene, untilAnchor, fits]
  intro _
  apply decide_eq_true
  omega

/-- Любая положительная длительность остаётся возможной при обоих отступах.
    При отступе от начала ожидание может закончиться даже после ориентира. -/
theorem arbitrary_length {ws : Words} {r : Reading} (ok : parse ws = some r)
    (gap : r.scope = .startGap ∨ r.scope = .stopGap)
    (left length : Nat) (positive : 0 < length) :
    let right := left + length
    let edge := if r.scope = .startGap then left else right
    evaluate ws (exampleScene left right (edge + r.measure.minutes)) = some true := by
  simp only
  rw [interpretation ok]
  rcases gap with h | h <;> simp [exampleScene, fits, h, positive]

private def a := "рэв тэ у тиа ки ло эт и тун ло а кити томис".splitOn " "
private def b := "кити томис рэв тэ у тиа ки ло эт и тиа тун ло а".splitOn " "
private def c := "лурос тэ о тиа но ло эт и тун ло а коти тилис".splitOn " "
private def d := "коти тилис рэв тэ о тиа но ло эт и нэо тун ло а".splitOn " "

#guard decide (
  parse a = some ⟨.speaker,.listener,.man,.walk,.durationBefore,⟨2,.hours⟩⟩ ∧
  parse b = some ⟨.speaker,.listener,.man,.walk,.startGap,⟨2,.hours⟩⟩ ∧
  parse c = some ⟨.speaker,.listener,.woman,.sleep,.durationUntil,⟨3,.minutes⟩⟩ ∧
  parse d = some ⟨.speaker,.listener,.woman,.sleep,.stopGap,⟨3,.minutes⟩⟩)

#guard decide (
  evaluate a (exampleScene 0 120 180) = some true ∧
  evaluate a (exampleScene 0 120 120) = some true ∧
  evaluate a (exampleScene 0 120 119) = some false ∧
  evaluate b (exampleScene 0 45 120) = some true ∧
  evaluate b (exampleScene 0 160 120) = some true ∧
  evaluate b (exampleScene 0 120 180) = some false ∧
  evaluate c (exampleScene 0 3 3) = some true ∧
  evaluate c (exampleScene 0 3 3 5) = some true ∧
  evaluate c (exampleScene 0 3 4) = some false ∧
  evaluate d (exampleScene 0 10 13) = some true ∧
  evaluate d (exampleScene 0 10 13 1) = some false)

private def differentPeople : Scene where
  wait := fun waiter obj =>
    if waiter == .speaker && obj == .listener then ⟨0,120,0,120⟩ else ⟨0,30,0,30⟩
  began := fun who event => if who == .man && event == .walk then 150 else 60

#guard decide (
  evaluate a differentPeople = some true ∧
  evaluate ("рэв тэ у тиа ки ло эт а тун ло и кити томис".splitOn " ") differentPeople =
    some false ∧
  evaluate ("рэв тэ о тиа ки ло эт и тун ло а кити томис".splitOn " ") differentPeople =
    some false)

-- Соседство меры с рэв в исходном порядке не позволяет выбрать область.
-- Без указания границы одно положение числа не даёт отступа.
#guard ["и тун ло а кити томис рэв тэ у тиа ки ло эт",
        "кити томис рэв тэ у тиа ки ло эт и тун ло а",
        "кити томис лурос тэ у тиа ки ло эт и тиа тун ло а",
        "рэв тэ у тиа ки ло эт и тиа тун ло а кити томис",
        "рэв тэ у тиа ки ло эт и тун ло а нэ томис",
        "рэв тэ у тиа ки ло эт и тун ло а кати катим томис",
        "рэв тэ у ки ло эт и тун ло а кити томис"].all fun s =>
    (parse (s.splitOn " ")).isNone

end Laiu.DurationGap
