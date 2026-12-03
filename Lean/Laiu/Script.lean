import Laiu.Phonology

namespace Laiu.Script

inductive Repeat where
  | single | double | triple
  deriving BEq, DecidableEq, Repr

structure Glyph where
  sound : Char
  count : Repeat
  deriving BEq, DecidableEq, Repr

private def Glyph.sounds (glyph : Glyph) : List Char :=
  match glyph.count with
  | .single => [glyph.sound]
  | .double => [glyph.sound, glyph.sound]
  | .triple => [glyph.sound, glyph.sound, glyph.sound]

private def addSound (sound : Char) : List Glyph → List Glyph
  | ⟨first, .single⟩ :: rest =>
    if sound = first then ⟨first, .double⟩ :: rest else ⟨sound, .single⟩ :: ⟨first, .single⟩ :: rest
  | ⟨first, .double⟩ :: rest =>
    if sound = first then ⟨first, .triple⟩ :: rest else ⟨sound, .single⟩ :: ⟨first, .double⟩ :: rest
  | glyphs => ⟨sound, .single⟩ :: glyphs

private def pack (sounds : List Char) : List Glyph := sounds.foldr addSound []

private def unpack (glyphs : List Glyph) : List Char := glyphs.flatMap Glyph.sounds

private theorem unpack_addSound (sound : Char) (glyphs : List Glyph) :
    unpack (addSound sound glyphs) = sound :: unpack glyphs := by
  cases glyphs with
  | nil => rfl
  | cons glyph rest =>
    rcases glyph with ⟨first, count⟩
    cases count <;> by_cases same : sound = first <;> simp [same, addSound, unpack, Glyph.sounds]

private theorem unpack_pack (sounds : List Char) : unpack (pack sounds) = sounds := by
  induction sounds with
  | nil => rfl
  | cons first rest ih =>
    change unpack (addSound first (pack rest)) = first :: rest
    rw [unpack_addSound, ih]

def encode (word : String) : Option (List Glyph) :=
  if Phonology.hasSyllableShape word && Phonology.fitsRepeatMarks word then
    some (pack word.toList)
  else none

def decode (glyphs : List Glyph) : Option String :=
  let word := String.ofList (unpack glyphs)
  if encode word = some glyphs then some word else none

theorem decode_encode {word : String} {glyphs : List Glyph} (encoded : encode word = some glyphs) :
    decode glyphs = some word := by
  unfold encode at encoded
  split at encoded
  · cases encoded
    simp [decode, unpack_pack, encode, *]
  · contradiction

theorem encode_decode {word : String} {glyphs : List Glyph} (decoded : decode glyphs = some word) :
    encode word = some glyphs := by
  simp only [decode] at decoded
  split at decoded <;> simp_all

theorem legal_word_has_writing (word : String) (syllable : Phonology.hasSyllableShape word = true)
    (repeats : Phonology.fitsRepeatMarks word = true) : ∃ glyphs, encode word = some glyphs := by
  simp [encode, syllable, repeats]

theorem inventory_has_lossless_writing (word : String) (known : word ∈ Morphology.reservedForms) :
    ∃ glyphs, encode word = some glyphs ∧ decode glyphs = some word := by
  obtain ⟨glyphs, written⟩ := legal_word_has_writing word
    (List.all_eq_true.mp Phonology.checked_forms_follow_sound_inventory_and_syllable_shape word known)
    (List.all_eq_true.mp Phonology.checked_forms_fit_available_repeat_marks word known)
  exact ⟨glyphs, written, decode_encode written⟩

#guard encode "киив" == some [⟨'к', .single⟩, ⟨'и', .double⟩, ⟨'в', .single⟩]
#guard encode "арри" == some [⟨'а', .single⟩, ⟨'р', .double⟩, ⟨'и', .single⟩]
#guard encode "ииии" == none
#guard decode [⟨'и', .single⟩, ⟨'и', .single⟩] == none
#guard decode [⟨'и', .triple⟩] == some "иии"

inductive Ligature where
  | ki | li | em | ve | lu
  deriving BEq, DecidableEq, Repr

def Ligature.glyphs : Ligature → List Glyph
  | .ki => [⟨'к', .single⟩, ⟨'и', .single⟩]
  | .li => [⟨'л', .single⟩, ⟨'и', .single⟩]
  | .em => [⟨'э', .single⟩, ⟨'м', .single⟩]
  | .ve => [⟨'в', .single⟩, ⟨'э', .single⟩]
  | .lu => [⟨'л', .single⟩, ⟨'у', .single⟩]

inductive CompactGlyph where
  | basic (glyph : Glyph)
  | joined (pair : Ligature)
  deriving BEq, DecidableEq, Repr

private def CompactGlyph.expand : CompactGlyph → List Glyph
  | .basic glyph => [glyph]
  | .joined pair => pair.glyphs

private def joinPair : Glyph → Glyph → Option Ligature
  | ⟨'к', .single⟩, ⟨'и', .single⟩ => some .ki
  | ⟨'л', .single⟩, ⟨'и', .single⟩ => some .li
  | ⟨'э', .single⟩, ⟨'м', .single⟩ => some .em
  | ⟨'в', .single⟩, ⟨'э', .single⟩ => some .ve
  | ⟨'л', .single⟩, ⟨'у', .single⟩ => some .lu
  | _, _ => none

private theorem joined_pair_glyphs {first second : Glyph} {pair : Ligature}
    (joined : joinPair first second = some pair) : pair.glyphs = [first, second] := by
  unfold joinPair at joined
  split at joined <;> cases joined <;> rfl

def compactGlyphs : List Glyph → List CompactGlyph
  | first :: second :: rest =>
    match joinPair first second with
    | some pair => .joined pair :: compactGlyphs rest
    | none => .basic first :: compactGlyphs (second :: rest)
  | [] => []
  | [glyph] => [.basic glyph]

def expandGlyphs (glyphs : List CompactGlyph) : List Glyph := glyphs.flatMap CompactGlyph.expand

theorem expand_compactGlyphs (glyphs : List Glyph) : expandGlyphs (compactGlyphs glyphs) = glyphs := by
  fun_induction compactGlyphs glyphs <;>
    simp_all [expandGlyphs, CompactGlyph.expand]
  case case1 first second rest pair joined ih =>
    rw [joined_pair_glyphs joined]
    rfl

theorem compactGlyphs_never_add_signs (glyphs : List Glyph) :
    (compactGlyphs glyphs).length ≤ glyphs.length := by
  fun_induction compactGlyphs glyphs <;> simp_all <;> omega

private theorem compact_prefix_length (first : Glyph) (rest : List Glyph) :
    (compactGlyphs rest).length ≤ (compactGlyphs (first :: rest)).length ∧
    (compactGlyphs (first :: rest)).length ≤ (compactGlyphs rest).length + 1 := by
  induction rest generalizing first with
  | nil => simp [compactGlyphs]
  | cons second tail ih =>
    cases pair : joinPair first second with
    | none => simp [compactGlyphs, pair]
    | some pair =>
      have bounds := ih second
      simp only [compactGlyphs, pair, List.length_cons]
      omega

theorem compactGlyphs_minimal (alternative : List CompactGlyph) :
    (compactGlyphs (expandGlyphs alternative)).length ≤ alternative.length := by
  induction alternative with
  | nil => decide
  | cons head tail ih =>
    cases head with
    | basic glyph =>
      have bound := (compact_prefix_length glyph (expandGlyphs tail)).2
      change (compactGlyphs (glyph :: expandGlyphs tail)).length ≤ tail.length + 1
      omega
    | joined pair =>
      change (compactGlyphs (pair.glyphs ++ expandGlyphs tail)).length ≤ tail.length + 1
      cases pair <;> simp [Ligature.glyphs, compactGlyphs, joinPair, ih]

def encodeCompact (word : String) : Option (List CompactGlyph) :=
  (encode word).map compactGlyphs

def decodeCompact (glyphs : List CompactGlyph) : Option String := decode (expandGlyphs glyphs)

theorem decode_encodeCompact {word : String} {glyphs : List CompactGlyph}
    (encoded : encodeCompact word = some glyphs) : decodeCompact glyphs = some word := by
  obtain ⟨plain, written, rfl⟩ := Option.map_eq_some_iff.mp encoded
  simp [decodeCompact, expand_compactGlyphs, decode_encode written]

theorem inventory_has_lossless_compact_writing (word : String) (known : word ∈ Morphology.reservedForms) :
    ∃ glyphs, encodeCompact word = some glyphs ∧ decodeCompact glyphs = some word := by
  obtain ⟨plain, written, _⟩ := inventory_has_lossless_writing word known
  have compact : encodeCompact word = some (compactGlyphs plain) := by
    simp [encodeCompact, written]
  exact ⟨_, compact, decode_encodeCompact compact⟩

#guard encodeCompact "эмли" == some [.joined .em, .joined .li]
#guard encodeCompact "кии" == some [.basic ⟨'к', .single⟩, .basic ⟨'и', .double⟩]
#guard encodeCompact "кки" == none
#guard decodeCompact [.joined .ki] == some "ки"
#guard encodeCompact "вэм" == some [.joined .ve, .basic ⟨'м', .single⟩]
#guard encodeCompact "вээ" == some [.basic ⟨'в', .single⟩, .basic ⟨'э', .double⟩]
#guard encodeCompact "киэвэ" == some [.joined .ki, .basic ⟨'э', .single⟩, .joined .ve]
#guard encodeCompact "лулу" == some [.joined .lu, .joined .lu]
#guard encodeCompact "луу" == some [.basic ⟨'л', .single⟩, .basic ⟨'у', .double⟩]
#guard decodeCompact [.joined .lu] == some "лу"

end Laiu.Script
