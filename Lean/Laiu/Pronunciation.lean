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

/-- Visual forms for auxiliary phones in international transcriptions. -/
inductive ExtendedSound where
  | d | g | z | f | sh | zh | velarNasal | j | w | englishR | palatalNasal | softSh | softZh | y | oe
  | uvularR | theta | eth | retroflexSh | retroflexZh | retroflexT | retroflexD | retroflexR
  | glottalStop | h | x | velarFricative | ash | openO | openOe | laxI | laxU | schwa | centralI
  | phi | beta | backUnroundedU | backA
  deriving DecidableEq, BEq, Repr

def ExtendedSound.ipa : ExtendedSound → Char
  | .d => 'd'
  | .g => 'ɡ'
  | .z => 'z'
  | .f => 'f'
  | .sh => 'ʃ'
  | .zh => 'ʒ'
  | .velarNasal => 'ŋ'
  | .j => 'j'
  | .w => 'w'
  | .englishR => 'ɹ'
  | .palatalNasal => 'ɲ'
  | .softSh => 'ɕ'
  | .softZh => 'ʑ'
  | .y => 'y'
  | .oe => 'ø'
  | .uvularR => 'ʁ'
  | .theta => 'θ'
  | .eth => 'ð'
  | .retroflexSh => 'ʂ'
  | .retroflexZh => 'ʐ'
  | .retroflexT => 'ʈ'
  | .retroflexD => 'ɖ'
  | .retroflexR => 'ɻ'
  | .glottalStop => 'ʔ'
  | .h => 'h'
  | .x => 'x'
  | .velarFricative => 'ɣ'
  | .ash => 'æ'
  | .openO => 'ɔ'
  | .openOe => 'œ'
  | .laxI => 'ɪ'
  | .laxU => 'ʊ'
  | .schwa => 'ə'
  | .centralI => 'ɨ'
  | .phi => 'ɸ'
  | .beta => 'β'
  | .backUnroundedU => 'ɯ'
  | .backA => 'ɑ'

def readExtended (sound : Char) : Option ExtendedSound :=
  ([.d, .g, .z, .f, .sh, .zh, .velarNasal, .j, .w, .englishR, .palatalNasal, .softSh, .softZh, .y, .oe,
    .uvularR, .theta, .eth, .retroflexSh, .retroflexZh, .retroflexT, .retroflexD, .retroflexR,
    .glottalStop, .h, .x, .velarFricative, .ash, .openO, .openOe, .laxI, .laxU, .schwa, .centralI,
    .phi, .beta, .backUnroundedU, .backA] :
   List ExtendedSound).find? fun letter => letter.ipa == sound

theorem read_extended_ipa (letter : ExtendedSound) : readExtended letter.ipa = some letter := by
  cases letter <;> decide

theorem extended_ipa_distinguishes (left right : ExtendedSound) (same : left.ipa = right.ipa) : left = right := by
  have decoded := congrArg readExtended same
  rw [read_extended_ipa, read_extended_ipa] at decoded
  exact Option.some.inj decoded

theorem extended_ipa_outside_core (letter : ExtendedSound) : decodePhone letter.ipa = none := by
  cases letter <;> decide

/-- In name transcriptions each IPA code point keeps its own reading.
    The core aliases remain admissible in Laiu words. -/
def nameVariants : List (Char × Char) := [('e', 'ɛ'), ('ɾ', 'r')]

theorem name_variants_are_core (sound base : Char) (variant : (sound, base) ∈ nameVariants) :
    sound ≠ base ∧ decodePhone sound = decodePhone base :=
  have fits : nameVariants.all (fun (sound, base) =>
    sound != base && decodePhone sound == decodePhone base) = true := by decide
  by simpa using List.all_eq_true.mp fits (sound, base) variant

/-- These combinations have compact glyphs when the IPA text contains a tie bar. -/
inductive ExtendedAffricate where
  | ts | dz | tsh | dzh | tSoftSh | dSoftZh | tRetroSh | dRetroZh
  deriving DecidableEq, BEq, Repr

def ExtendedAffricate.parts : ExtendedAffricate → Char × Char
  | .ts => ('t', 's')
  | .dz => ('d', ExtendedSound.z.ipa)
  | .tsh => ('t', ExtendedSound.sh.ipa)
  | .dzh => ('d', ExtendedSound.zh.ipa)
  | .tSoftSh => ('t', ExtendedSound.softSh.ipa)
  | .dSoftZh => ('d', ExtendedSound.softZh.ipa)
  | .tRetroSh => (ExtendedSound.retroflexT.ipa, ExtendedSound.retroflexSh.ipa)
  | .dRetroZh => (ExtendedSound.retroflexD.ipa, ExtendedSound.retroflexZh.ipa)

def ExtendedAffricate.ipa (letter : ExtendedAffricate) (tieBelow : Bool) : List Char :=
  let (first, last) := letter.parts
  [first, if tieBelow then '͜' else '͡', last]

def readExtendedAffricate : List Char → Option ExtendedAffricate
  | [first, tie, last] =>
    if tie == '͡' || tie == '͜' then
      ([.ts, .dz, .tsh, .dzh, .tSoftSh, .dSoftZh, .tRetroSh, .dRetroZh] : List ExtendedAffricate).find?
        fun letter => letter.parts == (first, last)
    else none
  | _ => none

theorem read_extended_affricate (letter : ExtendedAffricate) (tieBelow : Bool) :
    readExtendedAffricate (letter.ipa tieBelow) = some letter := by
  cases letter <;> cases tieBelow <;> decide

theorem extended_affricates_distinguish (first second : ExtendedAffricate) (firstBelow secondBelow : Bool)
    (same : first.ipa firstBelow = second.ipa secondBelow) : first = second := by
  have decoded := congrArg readExtendedAffricate same
  rw [read_extended_affricate, read_extended_affricate] at decoded
  exact Option.some.inj decoded

theorem extended_affricate_requires_tie (first last : Char) :
    readExtendedAffricate [first, last] = none := rfl

/-- The optional source spelling comes before the final bracketed transcription. -/
def foreignName (original sounds : List Char) : List Char :=
  let name := if original.isEmpty then [] else original ++ [' ']
  '‹' :: (name ++ '[' :: (sounds ++ [']', '›']))

def readForeignName : List Char → Option (List Char × List Char)
  | '‹' :: content =>
    match content.reverse with
    | '›' :: ']' :: rest =>
      let sounds := rest.takeWhile (· != '[')
      match rest.dropWhile (· != '[') with
      | ['['] => some ([], sounds.reverse)
      | '[' :: ' ' :: name => some (name.reverse, sounds.reverse)
      | _ => none
    | _ => none
  | _ => none

private theorem split_foreign_sound (sounds tail : List Char) (separate : '[' ∉ sounds) :
    ((sounds ++ '[' :: tail).takeWhile (· != '['),
      (sounds ++ '[' :: tail).dropWhile (· != '[')) = (sounds, '[' :: tail) := by
  induction sounds with
  | nil => simp
  | cons head rest ih =>
    have different : head ≠ '[' := fun same => separate (same ▸ List.mem_cons_self ..)
    have tailSeparate : '[' ∉ rest := fun inside => separate (List.mem_cons_of_mem _ inside)
    have split := Prod.mk.inj (ih tailSeparate)
    simp [different, split.1, split.2]

theorem read_foreign_name (original sounds : List Char) (separate : '[' ∉ sounds) :
    readForeignName (foreignName original sounds) = some (original, sounds) := by
  have reversible : '[' ∉ sounds.reverse := by simpa using separate
  cases original with
  | nil =>
    have split := Prod.mk.inj (split_foreign_sound sounds.reverse [] reversible)
    simp [foreignName, readForeignName, List.reverse_append, List.reverse_cons, split.1, split.2]
  | cons head rest =>
    have split := Prod.mk.inj (split_foreign_sound sounds.reverse (' ' :: (head :: rest).reverse) reversible)
    simp only [List.reverse_cons] at split
    simp [foreignName, readForeignName, List.reverse_append, List.reverse_cons, List.append_assoc,
      split.1, split.2]

theorem foreign_name_preserves_distinctions (first second left right : List Char)
    (leftSeparate : '[' ∉ left) (rightSeparate : '[' ∉ right)
    (same : foreignName first left = foreignName second right) : first = second ∧ left = right := by
  have decoded := congrArg readForeignName same
  simpa [read_foreign_name first left leftSeparate, read_foreign_name second right rightSeparate] using decoded

#guard readForeignName "‹Майя [ˈmaja]›".toList == some ("Майя".toList, "ˈmaja".toList)
#guard readForeignName "‹林 [lin˧˥]›".toList == some ("林".toList, "lin˧˥".toList)
#guard readForeignName "‹[t͡ʃɑ̃ː]›".toList == some ([], "t͡ʃɑ̃ː".toList)
#guard readForeignName "‹Name [alt] [naːm]›".toList == some ("Name [alt]".toList, "naːm".toList)
#guard readForeignName "‹Matthew [ˈmæθ.juː]›".toList == some ("Matthew".toList, "ˈmæθ.juː".toList)
#guard readForeignName "‹ふ [ɸɯ]›".toList == some ("ふ".toList, "ɸɯ".toList)
#guard readForeignName "‹[ʈ͡ʂʰɑŋ˥]›".toList == some ([], "ʈ͡ʂʰɑŋ˥".toList)

#guard decode "mɛli".toList == some "мэли".toList
#guard decode "meli".toList == some "мэли".toList
#guard decode "aɾi".toList == decode "ari".toList
#guard decode "e".toList == some ['э']
#guard decode "ee".toList == some ['э', 'э']
#guard decode "maja".toList == none
#guard decode "dana".toList == none
#guard decode "ʃ".toList == none

end Laiu.Pronunciation
