import Laiu.Possessives

/-! EXPR · Эксперимент. Владелец роли и тот, кому она дорога, независимы.
    Чтение «куа» проверяется только внутри этой рамки. -/
namespace Laiu.ValueRolesTrial
open Syntax (Person readPerson readClearPerson)
open Morphology (possessiveForm clearPossessiveForm)

abbrev Words := List String

inductive Role where
  | helper | traveller
  deriving DecidableEq, Repr

def Role.word : Role → String
  | .helper => "пумэвэ"
  | .traveller => "киэвэ"

structure Judgment where
  role : Role
  owner : Person
  valuer : Option Person
  deriving DecidableEq, Repr

private def readRole : String → Option Role
  | "пумэвэ" => some .helper
  | "киэвэ" => some .traveller
  | _ => none

private def readValuer : Words → Option (Option Person)
  | [] => some none
  | ["куа", who] => some <$> (readPerson who <|> readClearPerson who)
  | "ин" :: "вим" :: owner => some <$> Possessives.parse owner
  | _ => none

private def assemble (head : String) (owner tail : Words) : Option Judgment := do
  return ⟨← readRole head, ← Possessives.parse owner, ← readValuer tail⟩

def parse : Words → Option Judgment
  | h :: a :: b :: "ри" :: "мэли" :: tail => assemble h [a,b] tail
  | h :: a :: "ри" :: "мэли" :: tail => assemble h [a] tail
  | _ => none

def toLine (words : Words) : String :=
  match parse words with
  | some j => String.intercalate " " [j.role.word, j.owner.word, (j.valuer.map Person.word).getD "?"]
  | none => "-"

structure Form where
  short : Bool
  clear : Bool

def Form.person (f : Form) (p : Person) : String := if f.clear then p.clearWord else p.word

def Form.owner (f : Form) (p : Person) : Words :=
  if f.short then [if f.clear then clearPossessiveForm p else possessiveForm p]
  else ["си", f.person p]

private def tailWords (heart : Bool) (f : Form) : Option Person → Words
  | none => []
  | some p => if heart then ["ин", "вим"] ++ f.owner p else ["куа", f.person p]

def render (heart : Bool) (first last : Form) (j : Judgment) : Words :=
  j.role.word :: (first.owner j.owner ++ ["ри", "мэли"] ++ tailWords heart last j.valuer)

private theorem read_owner (f : Form) (p : Person) :
    Possessives.parse (f.owner p) = some p := by
  rcases f with ⟨s,c⟩
  cases s <;> cases c <;> cases p <;> decide

private theorem read_person (f : Form) (p : Person) :
    (readPerson (f.person p) <|> readClearPerson (f.person p)) = some p := by
  unfold Form.person
  split <;> cases p <;> decide

private theorem read_tail (heart : Bool) (f : Form) (v : Option Person) :
    readValuer (tailWords heart f v) = some v := by
  cases v with
  | none => rfl
  | some p => cases heart <;> simp [tailWords, readValuer, read_owner, read_person]

theorem parse_render (heart : Bool) (first last : Form) (j : Judgment) :
    parse (render heart first last j) = some j := by
  have splitOwner : parse (render heart first last j) =
      assemble j.role.word (first.owner j.owner) (tailWords heart last j.valuer) := by
    rcases first with ⟨s,c⟩
    cases s <;> rfl
  have role : readRole j.role.word = some j.role := by cases j.role <;> rfl
  rw [splitOwner]
  simp [assemble, role, read_owner, read_tail]

/-- Совместимость с распределением ролей в сцене. Если чувство не привязано
    к лицу, сохраняются все варианты, включая самого владельца. -/
def admits (words : Words) (role : Role) (owner valuer : Person) : Prop :=
  ∃ j, parse words = some j ∧ j.role = role ∧ j.owner = owner ∧
    (j.valuer = none ∨ j.valuer = some valuer)

theorem admits_render (heart : Bool) (first last : Form) (j : Judgment)
    (role : Role) (owner valuer : Person) :
    admits (render heart first last j) role owner valuer ↔
      j.role = role ∧ j.owner = owner ∧ (j.valuer = none ∨ j.valuer = some valuer) := by
  simp [admits, parse_render]

example : toLine ["пумэвэ","сули","ри","мэли"] = "пумэвэ и ?" := by decide
example : toLine ["пумэвэ","сули","ри","мэли","куа","а"] = "пумэвэ и а" := by decide
example : toLine ["пумэвэ","сули","ри","мэли","ин","вим","сула"] = "пумэвэ и а" := by decide
example : toLine ["киэвэ","си","имэ","ри","мэли","ин","вим","си","авэ"] = "киэвэ ии ааа" := by decide
example : parse ["пумэвэ","сули","ри","мэли","куа"] = none := by decide
example : parse ["пумэвэ","сули","ри","мэли","куа","сула"] = none := by decide
example : parse ["киэвэ","сули","ри","мэли","ин","вим","а"] = none := by decide
example : parse ["пумэвэ","сули","ри","мэли","куа","и","куа","а"] = none := by decide
example : parse ["киэвэ","си","ри","мэли"] = none := by decide
example : parse ["киэвэ","сули","ри","мэли","куа","а","ин","вим","сули"] = none := by decide
example : parse ["и","му","ил","куа","а"] = none := by decide

end Laiu.ValueRolesTrial
