import Laiu.PolarityAnswers
import Laiu.Morphology

/-! A direct object in a two-person dialogue. Read a single explicit
    эмас question, including an optional negative, tense, and ordered
    complements. Only the question changes viewpoint. The respondent's
    own noun phrase (including a possessor) is inserted verbatim.

    This fragment covers nine transitive verbs, simple noun phrases and
    explicit participants. Focus, coordination, quotations, implied
    subjects and multiple questions require their own analyses. -/
namespace Laiu.ObjectSlot

open Syntax
abbrev Words := List String

structure Frame where
  lead : Words
  links : Words
  deriving DecidableEq, Repr

def person (w : String) : Option Person :=
  readPerson w <|> readClearPerson w

private def possessor (w : String) : Option Person :=
  Person.all.find? fun p => Morphology.possessiveForm p == w || Morphology.clearPossessiveForm p == w

def shift (w : String) : Option String := do
  let plain := person w
  let some p := plain <|> possessor w | return w
  let q ← PolarityAnswers.replyPerson p
  if p == q then return w
  return if plain.isSome then q.word else Morphology.possessiveForm q

/-- An explicit or clear personal word and its possessive follow the
    same person map. Unresolved groups block the whole frame. -/
theorem personal_word (p : Person) (clear owner : Bool) :
    let form := fun s => if owner then Morphology.possessivePrefix ++ s else s
    let w := if clear then p.clearWord else p.word
    shift (form w) = (PolarityAnswers.replyPerson p).map fun q =>
      form (if p == q then w else q.word) := by
  cases p <;> cases clear <;> cases owner <;> decide

def Frame.reply (f : Frame) : Option Frame := do
  return ⟨← f.lead.mapM shift, ← f.links.mapM shift⟩

def Frame.fill (f : Frame) (obj : Words) := f.lead ++ (obj ++ f.links)

def Frame.middle (f : Frame) (line : Words) : Words :=
  let rest := line.drop f.lead.length
  rest.take (rest.length - f.links.length)

theorem frame_unchanged (f : Frame) (obj : Words) :
    (f.fill obj).take f.lead.length = f.lead ∧
    ((f.fill obj).drop f.lead.length).drop obj.length = f.links := by
  simp only [Frame.fill, List.take_left, List.drop_left, and_self]

theorem object_unchanged (f : Frame) (obj : Words) : f.middle (f.fill obj) = obj := by
  simp [Frame.middle, Frame.fill]

private theorem shifted {xs ys : Words} (ok : xs.mapM shift = some ys) :
    ys.length = xs.length ∧ ∀ i : Nat, ys[i]? = xs[i]?.bind shift := by
  induction xs generalizing ys with
  | nil =>
    simp at ok
    subst ys
    simp
  | cons x xs ih =>
    cases h : shift x with
    | none => simp [h] at ok
    | some y =>
      cases t : xs.mapM shift with
      | none => simp [h, t] at ok
      | some zs =>
        simp [h, t] at ok
        subst ys
        obtain ⟨len, atPos⟩ := ih t
        exact ⟨by simp [len], fun i => by cases i <;> simp [h, atPos]⟩

/-- The subject changes in place. Every carried argument moves right by
    exactly the length of the inserted phrase, including multiword objects.
    Positions are measured from the unshifted question after removing эмас. -/
theorem position {f g : Frame} (ok : f.reply = some g) (obj : Words) :
    (∀ i : Nat, i < f.lead.length → (g.fill obj)[i]? = f.lead[i]?.bind shift) ∧
    ∀ j : Nat, (g.fill obj)[f.lead.length + obj.length + j]? = f.links[j]?.bind shift := by
  cases a : f.lead.mapM shift with
  | none => simp [Frame.reply, a] at ok
  | some xs =>
    cases b : f.links.mapM shift with
    | none => simp [Frame.reply, a, b] at ok
    | some ys =>
      simp [Frame.reply, a, b] at ok
      subst g
      obtain ⟨len, atHead⟩ := shifted a
      obtain ⟨_, atLink⟩ := shifted b
      constructor
      · intro i hi
        exact (List.getElem?_append_left (by simpa [len] using hi : i < xs.length)).trans (atHead i)
      · intro j
        change (xs ++ (obj ++ ys))[f.lead.length + obj.length + j]? = _
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp only [show f.lead.length + obj.length + j - xs.length - obj.length = j by omega]
        exact atLink j

private def noun (w : String) : Bool :=
  Morphology.nouns.contains w || ["нэпу", "пува", "вэви"].contains w

private def adjective (w : String) : Bool := Morphology.adjectives.contains w || w == "мулом"

private def owner (w : String) : Bool :=
  (possessor w).isSome

private def nominal (words : Words) : Bool :=
  let rest := words.drop (if words.head?.any Morphology.digits.contains then 1 else 0)
  let rest := rest.drop (if rest.head?.any adjective then 1 else 0)
  match rest with
  | [n] => noun n
  | [n, p] => noun n && owner p
  | _ => false

private def place (words : Words) : Bool :=
  match words with
  | [] => true
  | marker :: rest =>
    ["ин", "ба", "бо", "ни", "лав", "нэн", "бэпул", "сапэр", "синэс"].contains marker &&
      (nominal rest || (rest.length == 1 && rest.head?.any (person · |>.isSome)))

private def transfer (v : String) : Bool := v == "му" || v == "кэ"

private def argument (marker : String) : Words → Words
  | m :: w :: rest => if m == marker && ((person w).isSome || noun w) then rest else m :: w :: rest
  | rest => rest

/-- The predicate and time delimit the head independently of the answer.
    A transfer can name a source, a recipient or both before the location. -/
def parse : Words → Option Frame
  | "эмас" :: who :: rest => do
    guard (person who).isSome
    let (neg, predicate) := takeNegation rest
    let verb :: rest := predicate | none
    guard (transfer verb || ["пи","би","бис","нум","ву","ко","сум"].contains verb)
    let (time, links) := takeTime rest
    let site := if transfer verb then argument "куа" (argument "эн" links) else links
    guard (place site)
    return ⟨[who] ++ (if neg then ["ли"] else []) ++ [verb] ++ time.words, links⟩
  | _ => none

def Frame.accepts (f : Frame) (obj : Words) : Bool :=
  match obj with
  | [p] => noun p || ((person p).isSome && f.lead.any (["пи","би","бис"].contains ·) &&
      !((p == "и" || p == "а") && f.lead.head? == some p))
  | _ => nominal obj

def recover (q obj : Words) : Option Words := do
  let f ← (← parse q).reply
  if f.accepts obj then some (f.fill obj) else none

/-- Reject any alteration of the carried frame, even when the new middle
    alone would make a valid short answer. -/
def extract (q line : Words) : Option Words := do
  let f ← (← parse q).reply
  let item := f.middle line
  if f.accepts item && f.fill item == line then some item else none

theorem inverse (q obj line : Words) :
    recover q obj = some line ↔ extract q line = some obj := by
  cases h : parse q with
  | none => simp [recover, extract, h]
  | some f =>
    cases r : f.reply with
    | none => simp [recover, extract, h, r]
    | some g =>
      simp [recover, extract, h, r]
      constructor
      · rintro ⟨valid, rfl⟩
        simp [object_unchanged, valid]
      · rintro ⟨⟨valid, full⟩, rfl⟩
        exact ⟨valid, full⟩

end Laiu.ObjectSlot
