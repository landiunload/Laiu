import Laiu.Kindness

/-! Самостоятельные выкрики. Сила выражения и смысл различаются.
Проверяется одна реплика после отделения конечного знака. -/
namespace Laiu.Strong

inductive Level where
  | mild | rough | taboo
  deriving DecidableEq, Repr

structure Reading where
  level : Level
  act : String
  deriving DecidableEq, Repr

structure Entry where
  word : String
  meaning : Reading
  deriving DecidableEq, Repr

private def load (tsv : String) : Option (List Entry) := do
  let "form\tru\ten\tlevel\tact" :: rows :=
    tsv.crlfToLf.trimAsciiEnd.toString.splitOn "\n" | none
  rows.mapM fun row => do
    let [word, ru, en, register, act] := row.splitOn "\t" | none
    guard (!word.isEmpty && !ru.isEmpty && !en.isEmpty && !act.isEmpty)
    let level ← match register with
      | "mild" => some Level.mild
      | "rough" => some Level.rough
      | "taboo" => some Level.taboo
      | _ => none
    return ⟨word, level, act⟩

def entries := (load (include_str "../../Корпус/strong.tsv")).getD []
def forms := entries.map Entry.word

/-- Отказываем при неоднозначности. Адресный окрик не заполняет
место подлежащего, дополнения или обращения в другой фразе. -/
def parse (tokens : List String) : Option Reading := do
  let [word] := tokens | none
  let [e] := entries.filter (·.word == word) | none
  return e.meaning

def express (meaning : Reading) : Option (List String) := do
  let [e] := entries.filter (·.meaning == meaning) | none
  return [e.word]

theorem parse_single {ws : List String} {m : Reading} (ok : parse ws = some m) :
    ∃ word, ws = [word] := by
  match ws with
  | [] => contradiction
  | [w] => exact ⟨w, rfl⟩
  | _ :: _ :: _ => contradiction

theorem parse_sound {ws : List String} {m : Reading} (ok : parse ws = some m) :
    ∃ e ∈ entries, ws = [e.word] ∧ m = e.meaning := by
  obtain ⟨w, rfl⟩ := parse_single ok
  cases h : entries.filter (·.word == w) with
  | nil => simp [parse, h] at ok
  | cons e tail =>
    cases tail with
    | cons => simp [parse, h] at ok
    | nil =>
      have mem : e ∈ entries.filter (·.word == w) := by rw [h]; simp
      obtain ⟨em, ew⟩ := List.mem_filter.mp mem
      simp [parse, h] at ok
      exact ⟨e, em, by rw [eq_of_beq ew], ok.symm⟩

/-- Unique in both directions. The guards check these premises on the full table. -/
theorem entry_roundtrip (e : Entry)
    (spoken : entries.filter (·.word == e.word) = [e])
    (intended : entries.filter (·.meaning == e.meaning) = [e]) :
    parse [e.word] = some e.meaning ∧ express e.meaning = some [e.word] := by
  simp [parse, express, spoken, intended]

#guard entries.all fun e =>
  entries.filter (·.word == e.word) == [e] && entries.filter (·.meaning == e.meaning) == [e] &&
  parse [e.word] == some e.meaning && express e.meaning == some [e.word]

#guard entries.length == 14 && (entries.map (·.meaning.act)).eraseDups.length == 14
#guard [Level.mild, .rough, .taboo].map (fun level =>
  (entries.filter (·.meaning.level == level)).length) == [3, 4, 7]
#guard parse ["бэрпо"] == some ⟨.taboo, "admiration"⟩
#guard parse ["оску"] == some ⟨.taboo, "astonishment"⟩
#guard parse ["пэста"] == some ⟨.rough, "refusal"⟩
#guard parse ["туско"] == some ⟨.taboo, "dismissal"⟩
#guard (express ⟨.mild, "dismissal"⟩).isNone
#guard (parse ["и", "пи", "вапсо"]).isNone && (parse ["мупсиам"]).isNone
#guard ["кэс", "вэкта", "савак", "тусар", "пэкат"].all fun w => (parse [w]).isNone

private def prior := Everyday.protectedWords ++ Everyday.earlierFamilies ++
  (Everyday.entries ++ Practical.entries ++ Friendly.entries ++ Company.entries ++
   Moments.entries ++ Living.entries ++ Daily.entries ++ Scenes.entries ++
   Together.entries ++ Discovery.entries ++ Kindness.entries).flatMap
    (fun e => e.word :: Everyday.family e)

#guard forms.all fun w => Everyday.wellFormed w && Phonology.vowelBeats w == 2 &&
  Phonology.withoutSoundLength w == w
#guard Everyday.separate forms prior
#guard [false, true].all fun loss =>
  (Standard.splits (prior ++ forms) forms loss).isEmpty

end Laiu.Strong
