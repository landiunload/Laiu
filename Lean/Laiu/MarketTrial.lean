import Laiu.Syntax

/-! Эксперимент. Четыре фразы от первого лица о прошлом.
    «Аспекты глагола», «Грамматика» и Корпус/pud-terms.tsv.
    Пробные слова PUD остаются в пределах этого модуля. -/
namespace Laiu.MarketTrial

open Syntax

inductive Item where
  | bond | share
  deriving DecidableEq, Repr

def Item.word : Item → String
  | .bond => "мирэк"
  | .share => "мурак"

private def readItem : String → Option Item
  | "мирэк" => some .bond
  | "мурак" => some .share
  | _ => none

structure Reading where
  item : Item
  /-- Наличие «ка» в сообщении. Исход события задаётся отдельно. -/
  result : Bool
  deriving DecidableEq, Repr

def Reading.words (r : Reading) : List String :=
  [Person.speaker.word, "мукос"] ++ Time.past.words ++
    (if r.result then ["ка"] else []) ++ [r.item.word]

def Reading.render (r : Reading) : String := String.intercalate " " r.words ++ "."

def parseWords : List String → Option Reading
  | who :: "мукос" :: tail =>
    match readPerson who, takeTime tail with
    | some .speaker, (.past, rest) =>
      match takeFlag "ка" rest with
      | (result, [noun]) => (readItem noun).map fun item => ⟨item, result⟩
      | _ => none
    | _, _ => none
  | _ => none

private def fields (s : String) (sep : Char) := (s.toList.splitOn sep).map String.ofList

/-- Одна фраза с конечной точкой и одиночными пробелами между словами. -/
def parse (text : String) : Option Reading :=
  match fields text '.' with
  | [body,""] => parseWords (fields body ' ')
  | _ => none

theorem parse_render (r : Reading) : parse r.render = some r := by
  obtain ⟨item, result⟩ := r
  cases item <;> cases result <;> decide

private theorem rejoin (s : String) (sep : Char) :
    String.intercalate (String.singleton sep) (fields s sep) = s := by
  apply String.toList_inj.mp
  simp [fields, List.intercalate_splitOn, Function.comp_def]

private theorem words_rejoin {ws : List String} {r : Reading}
    (ok : parseWords ws = some r) : r.words = ws := by
  unfold parseWords at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i who tail _ _ rest person time _ result noun flag
  obtain ⟨item, nounRead, rfl⟩ := Option.map_eq_some_iff.mp ok
  have name : item.word = noun := by
    unfold readItem at nounRead
    split at nounRead <;> simp at nounRead
    all_goals subst item; rfl
  have timed : Time.past.words ++ rest = tail := by
    unfold takeTime at time
    split at time <;> simp at time
    subst rest
    rfl
  have marked : (if result then ["ка"] else []) ++ [noun] = rest := by
    cases rest with
    | nil => simp [takeFlag] at flag
    | cons hd tl =>
      by_cases h : hd = "ка" <;> simp [takeFlag, h] at flag <;> grind
  simp only [Reading.words, readPerson_rejoin person, name, List.append_assoc,
    List.cons_append, List.nil_append, marked, timed]

/-- Обратное направление охватывает любой принятый текст, включая пунктуацию. -/
theorem render_parse {text : String} {r : Reading} (ok : parse text = some r) :
    r.render = text := by
  unfold parse at ok
  split at ok <;> try contradiction
  rename_i body line
  have whole := rejoin text '.'
  rw [line] at whole
  unfold Reading.render
  rw [words_rejoin ok, show " " = String.singleton ' ' from rfl, rejoin]
  simpa using whole

/-- Для каждого предмета рассматриваем один прошлый эпизод говорящего.
    none — процесса не было, some b — процесс был, b указывает на его успех. -/
abbrev World := Item → Option Bool

def Reading.holds (r : Reading) (w : World) : Bool :=
  match w r.item with
  | none => false
  | some success => !r.result || success

/-- Отказ разбора отличим от ложной фразы. -/
def evaluate (text : String) (w : World) : Option Bool :=
  (parse text).map fun r => r.holds w

theorem plain_iff (i : Item) (w : World) :
    evaluate (Reading.mk i false).render w = some true ↔ (w i).isSome := by
  cases h : w i <;> simp [evaluate, parse_render, Reading.holds, h]

theorem marked_iff (i : Item) (w : World) :
    evaluate (Reading.mk i true).render w = some true ↔ w i = some true := by
  cases h : w i <;> simp [evaluate, parse_render, Reading.holds, h]

theorem marked_implies_plain (i : Item) (w : World)
    (ok : evaluate (Reading.mk i true).render w = some true) :
    evaluate (Reading.mk i false).render w = some true := by
  rw [marked_iff] at ok
  rw [plain_iff, ok]
  rfl

/-- Обычная форма совместима с обоими исходами. Обратная импликация
    опровергается в мире с процессом без успешного завершения. -/
theorem both_outcomes (i : Item) (success : Bool) :
    ∃ w : World, w i = some success ∧
      evaluate (Reading.mk i false).render w = some true ∧
      evaluate (Reading.mk i true).render w = some success := by
  refine ⟨fun j => if j = i then some success else none, ?_⟩
  simp [evaluate, parse_render, Reading.holds]

/-- Для любых двух принятых строк об одном предмете переход от «продавал»
    к «продал» может сделать истинное утверждение ложным. -/
theorem strict_entailment {plain marked : String} {i : Item}
    (p : parse plain = some ⟨i,false⟩) (m : parse marked = some ⟨i,true⟩) :
    (∀ w, evaluate marked w = some true → evaluate plain w = some true) ∧
    (∃ w, evaluate plain w = some true ∧ evaluate marked w = some false) := by
  rw [← render_parse p, ← render_parse m]
  obtain ⟨w, _, yes, no⟩ := both_outcomes i false
  exact ⟨marked_implies_plain i, w, yes, no⟩

/-- Из продажи одного предмета не следует, что говорящий продавал и другой. -/
theorem separate_items (i j : Item) (different : i ≠ j) :
    ∃ w, evaluate (Reading.mk i true).render w = some true ∧
      evaluate (Reading.mk j false).render w = some false := by
  refine ⟨fun k => if i = k then some true else none, ?_⟩
  simp [evaluate, parse_render, Reading.holds, different]

#guard parse "и мукос ло мирэк." == some ⟨.bond,false⟩
#guard parse "и мукос ло ка мирэк." == some ⟨.bond,true⟩
#guard parse "и мукос ло мурак." == some ⟨.share,false⟩
#guard parse "и мукос ло ка мурак." == some ⟨.share,true⟩
#guard ["и мукос ка ло мирэк.", "и мукос ло мурак ка.", "и мукос ло ка ка мирэк.",
        "и мукос ло.", "и мукос ло ка.", "и мукос мурак.", "и мукос лу мирэк.",
        "а мукос ло мирэк.", "и пи ло мурак.", "и мукос ло мурак мирэк.",
        "и мукос ло мирэк", "и мукос ло мурак.."].all fun s => (parse s).isNone

end Laiu.MarketTrial
