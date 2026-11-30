import Laiu.Phonology

namespace Laiu.Pronunciation

def inventory : List (Char × List Char) :=
  [('а', ['a']), ('э', ['ɛ', 'e']), ('и', ['i']), ('о', ['o']), ('у', ['u']),
   ('п', ['p']), ('б', ['b']), ('т', ['t']), ('к', ['k']), ('в', ['v']),
   ('с', ['s']), ('м', ['m']), ('н', ['n']), ('р', ['r', 'ɾ']), ('л', ['l'])]

def phones (letter : Char) : List Char :=
  ((inventory.find? fun entry => entry.1 == letter).map Prod.snd).getD []

def decodePhone (sound : Char) : Option Char :=
  (inventory.find? fun entry => entry.2.contains sound).map Prod.fst

/-- Input has one sound per segment slot. Repeated slots carry quantity;
    the transcription here omits stress, syllable marks and word boundaries. -/
def decode (sounds : List Char) : Option (List Char) := sounds.mapM decodePhone

def Matches : List Char → List Char → Prop
  | [], [] => True
  | letter :: letters, sound :: sounds => sound ∈ phones letter ∧ Matches letters sounds
  | _, _ => False

theorem inventory_covers_canon :
    inventory.map Prod.fst = Lexicon.vowels ++ Phonology.consonants := by decide

private theorem reversible_inventory :
    (inventory.all fun (letter, readings) =>
      readings.all fun sound => decodePhone sound == some letter) = true := by decide

theorem decode_phone (letter sound : Char) (allowed : sound ∈ phones letter) :
    decodePhone sound = some letter := by
  unfold phones at allowed
  cases found : inventory.find? (fun entry => entry.1 == letter) with
  | none => simp [found] at allowed
  | some entry =>
    obtain ⟨written, readings⟩ := entry
    have written_eq : written = letter := by
      simpa using List.find?_some found
    have inside := List.mem_of_find?_eq_some found
    have valid := List.all_eq_true.mp reversible_inventory (written, readings) inside
    have sound_allowed : sound ∈ readings := by simpa [found] using allowed
    have decoded := List.all_eq_true.mp valid sound sound_allowed
    simpa [written_eq] using decoded

theorem recover (letters sounds : List Char) (allowed : Matches letters sounds) :
    decode sounds = some letters := by
  induction letters generalizing sounds with
  | nil => cases sounds <;> simp_all [Matches, decode]
  | cons letter letters ih =>
    cases sounds with
    | nil => contradiction
    | cons sound sounds =>
      obtain ⟨first, rest⟩ := allowed
      have tail := ih sounds rest
      unfold decode at tail ⊢
      simp [List.mapM_cons, decode_phone letter sound first, tail]

theorem different_spellings_have_disjoint_readings
    (first second sounds : List Char)
    (left : Matches first sounds) (right : Matches second sounds) : first = second :=
  Option.some.inj ((recover first sounds left).symm.trans (recover second sounds right))

#guard decode "mɛli".toList == some "мэли".toList
#guard decode "meli".toList == some "мэли".toList
#guard decode "aɾi".toList == decode "ari".toList
#guard decode "e".toList == some ['э']
#guard decode "ee".toList == some ['э', 'э']
#guard decode "maja".toList == none
#guard decode "dana".toList == none
#guard decode "ʃ".toList == none

end Laiu.Pronunciation
