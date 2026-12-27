import Laiu.NumberWords
import Std.Data.String.ToNat

/- Each block in the written expression is either a list of rank words or
   one decimal token. The lexer preserves па between consecutive blocks.
   Names, ordinals and noun inflection are outside this integer codec. -/
namespace Laiu.WrittenNumbers
open NumberWords

inductive Block where
  | words (terms : List String)
  | digits (text : String)
  deriving Repr, DecidableEq

def cost (terms : List String) : Nat := (terms.map String.length).sum

def Block.length : Block → Nat
  | .words terms => cost terms
  | .digits text => text.length

def printBlock (n : Nat) : Block :=
  if n.repr.length < cost (spell n) then .digits n.repr else .words (spell n)

theorem no_extra_marks (n : Nat) : (printBlock n).length ≤ cost (spell n) := by
  unfold printBlock
  split
  · exact Nat.le_of_lt (by assumption)
  · exact Nat.le_refl _

def readBlock : Block → Option Nat
  | .words terms => do
    let n ← parse terms
    if n < Numbers.radix then some n else none
  | .digits text => do
    let n ← text.toNat?
    if n.repr = text ∧ n < Numbers.radix then some n else none

theorem read_print_block (n : Nat) (bound : n < Numbers.radix) :
    readBlock (printBlock n) = some n := by
  unfold printBlock
  split <;> simp [readBlock, Nat.toNat?_repr, parse_spell, bound]

def write (n : Nat) := (Numbers.encode n).map printBlock

def read (blocks : List Block) : Option Nat := do
  let values ← blocks.mapM readBlock
  let n := Numbers.decode values
  if Numbers.encode n = values then some n else none

theorem read_write (n : Nat) : read (write n) = some n := by
  have aux (values : List Nat) (h : ∀ v ∈ values, v < Numbers.radix) :
      (values.map printBlock).mapM readBlock = some values := by
    induction values with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.forall_mem_cons] at h
        simp [List.mapM_cons, read_print_block hd h.1, ih h.2]
  simp [read, write, aux _ (Numbers.encode_blocks_bounded n), Numbers.decode_encode]

theorem unique (n m : Nat) (same : write n = write m) : n = m := by
  simpa only [read_write, Option.some.injEq] using congrArg read same

/-- Starting with the actual rank words, reconstruct the entire oral form.
    All intermediate blocks are checked, including internal zero blocks. -/
theorem restore_speech (terms : List String) (n : Nat) (accepted : parse terms = some n) :
    (read (write n)).map spell = some terms := by
  rw [read_write, Option.map_some, spell_parse accepted]

#guard write 24005 == [.digits "24005"]
#guard write 1000000 == [.words ["катили"]]
#guard write 10000000 == [.digits "1", .digits "0"]
#guard read [.digits "1", .digits "0", .digits "7"] == some 100000000000007
#guard read [.digits "07"] == none
#guard read [.digits "10000000"] == none
#guard read [.digits "0", .digits "1"] == none
#guard read [.words ["кити", "китим"]] == none
#guard read [] == none

end Laiu.WrittenNumbers
