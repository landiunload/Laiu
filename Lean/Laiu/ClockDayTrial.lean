import Laiu.DurationGap

/-! Опыт. Отдельная запись часов в пределах суток. Отсутствие минут
    не задаёт точную минуту. Часовые пояса и календарь не выводятся. -/
namespace Laiu.ClockDayTrial

open DurationGap (UnitName)
abbrev Words := List String

structure Reading where
  hour : Fin 24
  minute : Option (Fin 60)
  deriving DecidableEq, Repr

private def hr := UnitName.hours.word
private def minWord := UnitName.minutes.word

/-- Короткую запись рассматриваем лишь в отдельном поле времени.
    Однословная запись минут может быть началом двусловной. -/
def Reading.render (r : Reading) (short : Bool := false) : Words :=
  ["ин"] ++ NumberWords.spell r.hour.val ++ [hr] ++
    match r.minute with
    | none => []
    | some m =>
      let ms := NumberWords.spell m.val
      if short && ms.length == 2 then ms else ms ++ [minWord]

private def bounded (limit : Nat) (ws : Words) : Option (Fin limit) := do
  let n ← NumberWords.parse ws
  if h : n < limit then some ⟨n,h⟩ else none

private def decode (ws : Words) : Option Reading := do
  let "ин" :: body := ws | none
  let [hs, tail] := body.splitOn hr | none
  let h ← bounded 24 hs
  if tail.isEmpty then return ⟨h,none⟩
  let ms := if tail.getLast? == some minWord then tail.dropLast else tail
  return ⟨h, some (← bounded 60 ms)⟩

def parse (ws : Words) (allowShort : Bool := false) : Option Reading := do
  let r ← decode ws
  if ws = r.render ∨ (allowShort = true ∧ ws = r.render true) then some r else none

theorem surface {ws : Words} {allowShort : Bool} {r : Reading}
    (ok : parse ws allowShort = some r) :
    ws = r.render ∨ (allowShort = true ∧ ws = r.render true) := by
  obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  rename_i checked
  obtain rfl := Option.some.inj h
  exact checked

/-- Возможная минута от начала суток, пока известен только час. -/
def Reading.contains (r : Reading) (n : Nat) : Prop :=
  n / 60 = r.hour.val ∧ ∀ m ∈ r.minute, n % 60 = m.val

def exact (ws : Words) (allowShort : Bool := false) : Option Nat := do
  let r ← parse ws allowShort
  let m ← r.minute
  return r.hour.val * 60 + m.val

theorem omitted {ws : Words} {b : Bool} {h : Fin 24}
    (ok : parse ws b = some ⟨h, none⟩) :
    exact ws b = none ∧ ∀ m : Fin 60, (Reading.mk h none).contains (h.val * 60 + m.val) := by
  simp [exact, ok, Reading.contains]
  intro m
  omega

theorem unique {ws : Words} {b : Bool} {h : Fin 24} {m : Fin 60}
    (ok : parse ws b = some ⟨h, some m⟩) (n : Nat) :
    exact ws b = some n ↔ (Reading.mk h (some m)).contains n := by
  simp [exact, ok, Reading.contains]
  omega

/-- У обеих границ полная запись. Даты согласуются вне фразы.
    Отказ при неизвестном дне, равных или убывающих отметках одних суток. -/
inductive Day where
  | same | next
  deriving DecidableEq

def elapsed (ws : Words) (untilDay : Option Day) : Option Nat := do
  let day ← untilDay
  let "эн" :: body := ws | none
  let [a,b] := body.splitOn "лурос" | none
  let start ← exact ("ин" :: a)
  let stop ← exact ("ин" :: b)
  let finish := stop + (if day == .next then 1440 else 0)
  guard (start < finish)
  return finish - start

private def midnight := "эн китим коти томис отом ати тилис лурос нэ томис нэ тилис".splitOn " "
#guard elapsed midnight none == none
#guard elapsed midnight (some .same) == none
#guard elapsed midnight (some .next) == some 1
#guard exact ("ин китим коти томис отим ото тилис".splitOn " ") == some 1425
#guard exact ("ин китим коти томис отим ото".splitOn " ") == none
#guard exact ("ин китим коти томис отим ото".splitOn " ") true == some 1425
#guard exact ("ин китим коти томис отим".splitOn " ") true == none
#guard exact ("ин китим коти томис".splitOn " ") true == none
#guard exact ("ин китим коти томис нэ тилис".splitOn " ") == some 1380

end Laiu.ClockDayTrial
