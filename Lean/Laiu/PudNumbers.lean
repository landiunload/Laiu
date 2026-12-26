import Laiu.NumberWords
import Laiu.Repetitions
import Lean.Elab.Command

/- PUD-01 · эксперимент. Проверяем числовые группы отдельно от разбора предложений.
   Обычная сборка читает только TSV. Для независимой сверки с UD English-PUD r2.19
   после checks/check_pud_lock.py задайте LAIU_PUD_ROOT и выполните из Lean
   lake env lean Laiu/PudNumbers.lean. -/

namespace Laiu.PudNumbers

open NumberWords

inductive Role where
  | count | multiples | years | minutes | rank | grade | year | ad | bc | october | percent | usd | gbp
  | weeks | designation (name : String)
  | dollar | aboveDollar | aboveCount | minimumCount
  | december | june | euro | aboveEuro | euroMultiples
  | proportion (denominatorMinusOne : Nat)
  | decade | decadeOfCentury | midDecadeOfCentury | dayIndex | occurrences | opensAt | closesAt
  | seriesNumber | ageNow
  | meter | foot | century | centuryBC | centuryAD
  | almostPercent | ageFrom | ageThrough | ton
  | upToPercent | kiloWatt | upToKiloWatt | multipleYears
  | hours | almostYears | midYear
  | september | initialYears | anniversary | initialPhase
  | march | april | lastDecades | midDecade | halfYears
  | lastYears | perWeek
  | may | ageAt
  | august | january | seconds | atMinute
  | november | hourIndex | milliEuroPerLitre
  | belowPercent | kilometer | aboveKm | roughTens
  | earlyDecade | doctors | perInhabitants
  | hectare
  | pair | daysPerYear | monthBoundary | onlyAge
  | nextYears | days | months | celsius | belowCelsius | abovePercent
  | degreeFraction (denominatorMinusOne : Nat)
  deriving BEq, Repr

structure Reading where
  role : Role
  value : Nat
  approx : Bool
  deriving BEq, Repr

def Reading.quantity (r : Reading) : Quantity :=
  match r.role with
  | .rank | .grade | .year | .ad | .bc | .october | .december | .june | .dayIndex | .decade
  | .september | .anniversary | .march | .april | .may | .august | .january | .midDecade
  | .november | .hourIndex | .earlyDecade | .monthBoundary =>
    .ordinal (r.value - 1)
  | .decadeOfCentury | .midDecadeOfCentury | .century | .centuryAD | .centuryBC | .midYear =>
    .ordinal (r.value - 1)
  | .percent | .abovePercent | .almostPercent | .upToPercent | .belowPercent => .fraction r.value 99
  | .halfYears => .fraction r.value 1
  | .milliEuroPerLitre => .fraction r.value 999
  | .degreeFraction d | .proportion d => .fraction r.value d
  | _ => .cardinal r.value

/-- Роль берём из окружения группы. Порядок разрядов, границы блоков, ноль,
    порядковые и дроби проверяет тот же NumberWords, что и вне корпуса. -/
def readGroup (xs : List String) (approx : Bool) (after : List String) : Option Reading := do
  match ← parseQuantity xs with
  | .cardinal n =>
    match after with
    | "‹USD›" :: _ => some ⟨.usd, n, approx⟩
    | "‹Dollar›" :: _ => some ⟨.dollar, n, approx⟩
    | "‹GBP›" :: _ => some ⟨.gbp, n, approx⟩
    | "‹EUR›" :: _ => some ⟨.euro, n, approx⟩
    | "‹Euro›" :: _ => some ⟨.euro, n, approx⟩
    | "‹Meter›" :: _ => some ⟨.meter, n, approx⟩
    | "‹Kilometer›" :: _ => some ⟨.kilometer, n, approx⟩
    | "‹Hectare›" :: _ => some ⟨.hectare, n, approx⟩
    | "‹Foot›" :: _ => some ⟨.foot, n, approx⟩
    | "‹Ton›" :: _ => some ⟨.ton, n, approx⟩
    | "‹Kilowatt›" :: _ => some ⟨.kiloWatt, n, approx⟩
    | "тумо" :: _ => some ⟨.years, n, approx⟩
    | "тилис" :: _ => some ⟨.minutes, n, approx⟩
    | "типули" :: _ => some ⟨.seconds, n, approx⟩
    | "томис" :: _ => some ⟨.hours, n, approx⟩
    | "росута" :: _ => some ⟨.occurrences, n, approx⟩
    | "тумэр" :: _ => some ⟨.weeks, n, approx⟩
    | "тум" :: _ => some ⟨.days, n, approx⟩
    | "нулэс" :: _ => some ⟨.months, n, approx⟩
    | "тубил" :: "‹Celsius›" :: _ => some ⟨.celsius, n, approx⟩
    | "лурэ" :: "тумо" :: _ => some ⟨.nextYears, n, approx⟩
    | _ => some ⟨.count, n, approx⟩
  | .ordinal i =>
    match after with
    | "тумо" :: "си" :: "топу" :: _ => some ⟨.bc, i+1, approx⟩
    | "тумо" :: "си" :: "тису" :: _ => some ⟨.ad, i+1, approx⟩
    | "тумо" :: "оту" :: "викисри" :: _ => some ⟨.anniversary, i+1, approx⟩
    | "тумо" :: _ => some ⟨.year, i+1, approx⟩
    | "томак" :: "си" :: "топу" :: _ => some ⟨.centuryBC, i+1, approx⟩
    | "томак" :: "си" :: "тису" :: _ => some ⟨.centuryAD, i+1, approx⟩
    | "томак" :: _ => some ⟨.century, i+1, approx⟩
    | "тум" :: "си" :: "тупа" :: _ => some ⟨.october, i+1, approx⟩
    | "тум" :: "си" :: "тубом" :: _ => some ⟨.december, i+1, approx⟩
    | "тум" :: "си" :: "тибон" :: _ => some ⟨.june, i+1, approx⟩
    | "тум" :: "си" :: "тутал" :: _ => some ⟨.september, i+1, approx⟩
    | "тум" :: "си" :: "турику" :: _ => some ⟨.march, i+1, approx⟩
    | "тум" :: "си" :: "тупэн" :: _ => some ⟨.april, i+1, approx⟩
    | "тум" :: "си" :: "турибэ" :: _ => some ⟨.may, i+1, approx⟩
    | "тум" :: "си" :: "тупоси" :: _ => some ⟨.august, i+1, approx⟩
    | "тум" :: "си" :: "тарэк" :: _ => some ⟨.january, i+1, approx⟩
    | "тум" :: "си" :: "туроми" :: _ => some ⟨.november, i+1, approx⟩
    | "томис" :: _ => some ⟨.hourIndex, i+1, approx⟩
    | "тум" :: _ => some ⟨.dayIndex, i+1, approx⟩
    | "тутон" :: _ => some ⟨.grade, i+1, approx⟩
    | _ => some ⟨.rank, i+1, approx⟩
  | .fraction n d =>
    match after with
    | "тубил" :: _ => some ⟨.degreeFraction d, n, approx⟩
    | "‹Euro›" :: _ => if d == 999 then some ⟨.milliEuroPerLitre, n, approx⟩ else none
    | "тумо" :: _ => if d == 1 then some ⟨.halfYears, n, approx⟩ else none
    | _ => if d == 99 then some ⟨.percent, n, approx⟩
           else if n ≤ d+1 then some ⟨.proportion d, n, approx⟩ else none

theorem restore_group {xs after : List String} {approx : Bool} {r : Reading}
    (h : readGroup xs approx after = some r) : spellQuantity r.quantity = xs := by
  apply spell_parse_quantity
  unfold readGroup at h
  obtain ⟨q, parsed, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try split at h
  all_goals try split at h <;> simp_all only [beq_iff_eq]
  all_goals try split at h
  all_goals first | contradiction | cases h; first | exact parsed | rfl

private def numericWords : List String :=
  ["ит", "тэл", "па", "нэ"] ++ Morphology.digits ++ Morphology.higherNumericForms

-- A morning range is kept as two ordered points (minutes after midnight).
-- Its minutes cannot drift to an unrelated duration elsewhere in a sentence.
private def clockMinute (hour minute : Nat) : Option Nat := do
  guard (hour < 24 && minute < 60)
  return hour * 60 + minute

private def morning (hour minute : Nat) : Option Nat := do
  guard (hour ≥ 1 && hour < 12)
  clockMinute hour minute

private def laiuTime (xs : List String) : Option Nat := do
  let [h, after] := xs.splitOn "томис" | none
  let minute ← if after.isEmpty then some 0 else do
    let "тилис" :: m := after.reverse | none
    NumberWords.parse m.reverse
  morning (← NumberWords.parse h) minute

private def morningRange (xs : List String) : Option (Nat × Nat) := do
  let "эн" :: body := xs | none
  let "пур" :: "ин" :: rev := body.reverse | none
  let [start, stop] := rev.reverse.splitOn "лурос" | none
  let a ← laiuTime start
  let b ← laiuTime stop
  guard (a < b)
  return (a, b)

private def laiuMonths := ["тарэк","турэпу","турику","тупэн","турибэ","тибон",
  "тупол","тупоси","тутал","тупа","туроми","тубом"]

-- Month names carry their index. Keep the two boundaries in textual order,
-- even across New Year. Neither endpoint by itself supplies a year.
private def monthSpan (names : List String) (start stop : String) : Option (Reading × Reading) := do
  let a ← names.idxOf? start
  let b ← names.idxOf? stop
  return (⟨.monthBoundary,a+1,false⟩, ⟨.monthBoundary,b+1,false⟩)

private def tokenize (s : String) : List String := Id.run do
  let mut text := ""
  for c in s.toList do
    if ".,?!«»():;—".contains c then
      text := ((text.push ' ').push c).push ' '
    else
      text := text.push c
  return (text.splitToList Char.isWhitespace).filter (!·.isEmpty)

/-- Одно и то же число при серии можно назвать, поставить после имени
    или дать как явный порядковый номер. Только последний гарантирует ранг. -/
inductive SeriesUse where
  | title | postposed | index
  deriving BEq, Repr

/-- Берём всю непрерывную последовательность числовых слов. Если она некорректна,
    нельзя принять её начало, а хвост отбросить или прочитать отдельно.
    Отдельный след сохраняет способ указания номера для аудита старых записей. -/
def inspectNumbers (s : String) : Except String (List Reading × List (Nat × SeriesUse)) := do
  let words := (tokenize s).toArray
  let mut readings := #[]
  let mut series := #[]
  let mut start := 0
  for i in [0:words.size + 1] do
    if i < start then continue
    let token := words.getD i ""
    if token == "томис" && start == i && words[i+1]? != some "си" then throw "не указано число часов"
    if token.any Char.isDigit then throw s!"ожидались слова Laiu, получено {token}"
    if numericWords.contains token then continue
    if token == "лумэ" then readings := readings.push (⟨.pair,2,false⟩ : Reading)
    if token == "тэлакам" then readings := readings.push (⟨.multipleYears,10,false⟩ : Reading)
    if token == "эн" && words[i+2]? == some "лурос" then
      if let some (a,b) := monthSpan laiuMonths (words.getD (i+1) "") (words.getD (i+3) "") then
        readings := readings.push a |>.push b
    if token == "мэпи" && i ≥ 1 && words[i-1]? == some "ин" &&
        words[i+1]? == some "си" && words[i+2]? == some "туло" then
      readings := readings.push (⟨.initialPhase,1,false⟩ : Reading)
    if Morphology.repetitionForms.contains token && token != Repetitions.questionWord then
      let some n := Repetitions.parse (words.extract start (i+1)).toList
        | throw "неподдержанное число повторов"
      readings := readings.push (⟨.occurrences, n, false⟩ : Reading)
      start := i+1
      continue
    if start < i then
      let xs := (words.extract start i).toList
      let approx := start > 0 && words[start - 1]? == some "лэпо"
      let some r := readGroup xs approx (words.extract i (i + 3)).toList
        | throw s!"неподдержанная числовая группа {xs}"
      -- морэ катими describes an unspecified number of hundreds.
      let prev := if start > 0 then words.getD (start-1) "" else ""
      if token == "томис" && r.role != .hours &&
          !(r.role == .hourIndex && prev == "то") then throw "ожидалась длительность в часах"
      if r.role == .milliEuroPerLitre &&
          (words.extract (i+1) (i+4)).toList != ["куа","мэви","‹Litre›"] then throw "потеряно указание на литр"
      if prev == "ин" && r.role == .hours && words[i+1]?.any numericWords.contains then
        let minutes := (words.extract (i+1) words.size).toList.takeWhile numericWords.contains
        let some m := NumberWords.parse minutes | throw "минуты"
        unless words[i+1+minutes.length]? == some "тилис" do throw "единица минут"
        let some atTime := clockMinute r.value m | throw "время вне суток"
        readings := readings.push ⟨.atMinute,atTime,false⟩
        start := i+2+minutes.length
        continue
      else if r.role == .year && start ≥ 3 && (words.extract (start-3) start).toList == ["лаку","тосу","си"] then
        readings := readings.push {r with role := .midYear}
      else if r.role == .days &&
          ((words.extract (i+1) (i+4)).toList == ["ин","мэви","тумо"] ||
           (words.extract (i+1) (i+5)).toList == ["бу","ин","мэви","тумо"]) then
        readings := readings.push {r with role := .daysPerYear}
      else if r.role == .years && start ≥ 2 && prev == "вэри" &&
          ["и","а","у","о"].contains (words.getD (start-2) "") && words[i+1]? == some "бу" then
        readings := readings.push {r with role := .onlyAge}
      else if r.role == .years && (words.extract (i+1) (i+4)).toList == ["эн","мэпи","си"] then
        readings := readings.push {r with role := .initialYears}
      else if prev == "лувэ" && r.role == .years then
        readings := readings.push {r with role := .almostYears}
      else if prev == "току" && token == "тэлак" && r.role == .count then
        readings := readings.push {r with role := .lastDecades}
      else if r.role == .years && (prev == "току" || (prev == "ин" &&
          (words.extract (i+1) (i+3)).toList == ["рэв","лэлэ"])) then
        readings := readings.push {r with role := .lastYears}
      else if r.role == .occurrences && (words.extract (i+1) (i+4)).toList == ["ин","мэви","тумэр"] then
        readings := readings.push {r with role := .perWeek}
      else if prev == "эн" && start ≥ 2 && words[start - 2]? == some "тэлак" && r.role == .year then
        unless r.value % 10 == 0 do throw "начало десятилетия"
        if r.value < 100 then
          unless (words.extract (i+1) (i+7)).toList == ["(","нуку","лукун","си","томак",")"] do
              throw "уточните отсутствие названия века"
          let middle := start ≥ 5 && (words.extract (start-5) (start-2)).toList == ["лаку","тосу","си"]
          readings := readings.push {r with role := if middle then .midDecadeOfCentury else .decadeOfCentury}
        else
          let middle := start ≥ 5 && (words.extract (start-5) (start-2)).toList == ["лаку","тосу","си"]
          let early := start ≥ 4 && (words.extract (start-4) (start-2)).toList == ["мэпи","си"]
          readings := readings.push {r with role := if middle then .midDecade else if early then .earlyDecade else .decade}
      else if r.role == .count && token == "вэмаур" && words[i+1]? == some "куа" then
        readings := readings.push {r with role := .doctors}
      else if r.role == .count && prev == "куа" && token == "бэпор" &&
          readings.back?.any (·.role == .doctors) then
        readings := readings.push {r with role := .perInhabitants}
      else if r.role == .count && start ≥ 4 && ["тосик","тувома","борэ"].contains (words.getD (start-4) "") &&
          (words.extract (start-3) start).toList == ["лан","лукун","«"] && token == "»" then
        series := series.push (r.value, SeriesUse.title)
        readings := readings.push {r with role := .seriesNumber}
      else if r.role == .rank && token == "тувома" && words[i+1]? == some "си" &&
          words[i+2]? == some "бинэкам" then
        series := series.push (r.value, SeriesUse.index)
        readings := readings.push {r with role := .seriesNumber}
      else if prev == "борэ" && r.role == .count then
        series := series.push (r.value, SeriesUse.postposed)
        readings := readings.push {r with role := .seriesNumber}
      else if start ≥ 4 && words[start - 4]? == some "лэлэ" &&
        words[start - 2]? == some "вэри" && prev == "ло" && r.role == .years then
        readings := readings.push {r with role := .ageNow}
      else if r.role == .years && ((start ≥ 5 &&
          (words.extract (start-5) start).toList == ["вэну","си","тэр","ри","ло"]) ||
          (start ≥ 4 && (words.extract (start-4) start).toList == ["тэ","тэр","вэри","ло"] &&
            words[i+1]? == some "эт") ||
          (start == 3 && ["у","о","и","а"].contains (words.getD 0 "") &&
            (words.extract 1 3).toList == ["вэри","ло"])) then
        readings := readings.push {r with role := .ageAt}
      else if r.role == .years && start ≥ 8 &&
          (words.extract (start-8) (start-3)).toList == ["мэту","си","тумоам","си","вэрири"] &&
          (words.getD (start-3) "").startsWith "сул" && words[start-2]? == some "ри" && prev == "ло" then
        readings := readings.push {r with role := .ageAt}
      else if r.role == .years && start ≥ 9 &&
          (words.extract (start-9) (start-3)).toList == ["мэту","си","тумоам","си","вэрири","си"] &&
          words[start-2]? == some "ри" && prev == "ло" then
        readings := readings.push {r with role := .ageAt}
      else if r.role == .years && prev == "эн" && start ≥ 5 &&
          (words.extract (start-5) start).toList == ["вэрири","си","тэр","ри","эн"] then
        unless words[i+1]? == some "лурос" do throw "верхняя граница возраста"
        let upper := (words.extract (i+2) words.size).toList.takeWhile numericWords.contains
        let some limit := NumberWords.parse upper | throw "количество лет"
        unless words[i+2+upper.length]? == some "тумо" && r.value ≤ limit do
          throw "единицы или порядок границ возраста"
        readings := readings.push {r with role := .ageFrom} |>.push ⟨.ageThrough,limit,false⟩
        start := i+3+upper.length
        continue
      else if prev == "морэ" && r.role == .euro then
        unless [1000000000,10000000000].contains r.value do throw "неподдержанный разряд евро"
        readings := readings.push {r with role := .euroMultiples}
      else if prev == "морэ" && r.role == .years then
        unless [100,1000,1000000].contains r.value do throw "неподдержанное число лет"
        readings := readings.push {r with role := .multipleYears}
      else if prev == "морэ" && r.role == .count && r.value == 10 then
        readings := readings.push {r with role := .roughTens}
      else if prev == "морэ" then
        unless r.role == .count && [100,1000,1000000,1000000000].contains r.value do
          throw "неподдержанное неопределённое количество"
        readings := readings.push {r with role := .multiples}
      else if prev == "ни" && r.role == .celsius then
        readings := readings.push {r with role := .belowCelsius}
      else if prev == "бо" && r.role == .percent then
        readings := readings.push {r with role := .abovePercent}
      else if prev == "ни" && r.role == .percent then
        readings := readings.push {r with role := .belowPercent}
      else if prev == "бо" && r.role == .kilometer then
        readings := readings.push {r with role := .aboveKm}
      else if prev == "лувэ" && r.role == .percent then
        readings := readings.push {r with role := .almostPercent}
      else if prev == "лурос" && r.role == .percent then
        readings := readings.push {r with role := .upToPercent}
      else if prev == "лурос" && r.role == .kiloWatt then
        readings := readings.push {r with role := .upToKiloWatt}
      else if prev == "бо" && r.role == .dollar then
        readings := readings.push {r with role := .aboveDollar}
      else if prev == "бо" && r.role == .euro then
        readings := readings.push {r with role := .aboveEuro}
      else if prev == "бо" && r.role == .count then
        readings := readings.push {r with role := .aboveCount}
      else if prev == "ни" && r.role == .count && start ≥ 2 && words[start - 2]? == some "ли" then
        readings := readings.push {r with role := .minimumCount}
      else if r.role == .count && prev.startsWith "‹" && prev.endsWith "›" then
        let label := ((prev.drop 1).dropEnd 1).toString.toLower
        readings := readings.push {r with role := .designation label}
      else
        readings := readings.push r
    start := i + 1
    if token == "(" then
      let body := (words.extract start words.size).toList.takeWhile (· != ")")
      if body.contains "томис" then
        unless words[start + body.length]? == some ")" do throw "конец интервала"
        let some (a,b) := morningRange body | throw "ожидался утренний интервал"
        readings := readings.push ⟨.opensAt,a,false⟩ |>.push ⟨.closesAt,b,false⟩
        start := start + body.length + 1
  return (readings.toList, series.toList)

def extract (s : String) : Except String (List Reading) :=
  (inspectNumbers s).map Prod.fst

/-- Проверка локальной группы в сообщении без цитат. Без разбора границ
    названия даже явный порядковый номер может принадлежать его тексту. -/
def explicitSeriesIndex (s : String) (n : Nat) : Bool :=
  if s.contains '«' || s.contains '»' then false else
  match inspectNumbers s with
  | .ok (rs, tags) => tags == [(n,.index)] &&
      rs.filter (·.role == .seriesNumber) == [⟨.seriesNumber,n,false⟩]
  | .error _ => false

/- Английская сторона использует только CoNLL-U. Разметка NUM недостаточна:
   28th — NOUN, а в No. 1 у единицы стоит NumType=Card. -/

private inductive Annotation where
  | paired | pluralDecades | dual
  | distributive
  | parentheticYear | ageInClause
  | ordinary | ordinal (n : Nat) | multiple | named (label : String) | firstInName
  | decadeName | idiom | titleNumber | code (label : String) (index : Nat) | firstOccurrence
  deriving BEq, Inhabited

private structure Token where
  lemma : String
  numeric : Bool
  annotation : Annotation := .ordinary
  deriving Inhabited

-- Only flagged tokens get a special reading. In particular English I
-- and the sequence adverb First are not counted as ordinals.
private def annotated (lemma feats : String) : Except String Annotation := do
  if feats.contains "NumForm=Roman" then
    let numerals := ["i","ii","iii","iv","v","vi","vii","viii","ix","x"]
    let some i := numerals.idxOf? lemma | throw s!"римская запись {lemma}"
    return .ordinal (i+1)
  if feats.contains "NumType=Ord" && !lemma.any Char.isDigit then
    let names := ["first","second","third","fourth","fifth","sixth","seventh","eighth","ninth","tenth"]
    let some i := names.idxOf? lemma | throw s!"порядковое числительное {lemma}"
    return .ordinal (i+1)
  if feats.contains "Number=Plur" && ["ten","hundred","thousand","million","billion","dozen"].contains lemma then
    return .multiple
  return .ordinary

private def tokens (block : String) : Except String (Array Token) := do
  let mut result := #[]
  let mut priorName := none
  let mut dualHeads := #[]
  let mut appositions := #[]
  let mut joinedNames := #[]
  for line in block.splitOn "\n" do
    if line.startsWith "#" || line.isEmpty then continue
    let [id, form, lemma, pos, xpos, feats, head, rel, _, _] := line.splitOn "\t"
      | throw "повреждённая строка CoNLL-U"
    if !id.isNat then continue  -- пропускаем диапазоны слов и пустые узлы UD
    let numeric := pos == "NUM" || feats.contains "NumType=" || form.any Char.isDigit
    let mut tag ← annotated lemma.toLower feats
    if pos == "NOUN" && ["pair","couple"].contains lemma.toLower && feats.contains "Number=Sing" then
      tag := .paired
    if pos == "NOUN" && lemma == "decade" && feats.contains "Number=Plur" then tag := .pluralDecades
    if lemma == "one" && pos == "NUM" && rel == "nummod" && head.toNat? == some (id.toNat! + 1) then
      tag := .distributive
    if pos == "DET" && lemma.toLower == "both" && feats.contains "PronType=Tot" &&
        ["nmod","advmod","obj","det"].contains rel then
      tag := .dual
      if rel == "det" then dualHeads := dualHeads.push (result.size, head)
    if pos == "PROPN" && rel == "appos" then appositions := appositions.push (head, id)
    if pos == "PROPN" && rel == "conj" then joinedNames := joinedNames.push head
    if rel == "nmod:unmarked" && form.length == 4 && form.isNat then tag := .parentheticYear
    if rel == "advcl" && form.isNat then tag := .ageInClause
    if xpos == "NNS" && form.endsWith "ties" && pos == "NOUN" &&
        ["twenty","thirty","forty","fifty","sixty","seventy","eighty","ninety"].contains lemma.toLower then
      tag := .decadeName
    if lemma == "zero" && rel == "compound" then tag := .idiom
    if form == "first" && pos == "ADV" && rel == "advmod" && head.toNat? == some (id.toNat! + 1) then
      tag := .firstOccurrence
    if tag == .ordinal 1 && xpos == "NNP" && form == "First" then tag := .firstInName
    if form == "Nine" && rel == "compound" then tag := .titleNumber
    if form == "Five" && rel == "nummod" then tag := .titleNumber
    if lemma.toLower == "one" && result.size ≥ 2 && result[result.size-2]?.any (·.lemma == "metti") then tag := .titleNumber
    if pos == "PROPN" && form.length ≥ 2 then
      let first := (form.take 1).toString
      if first.toList.all Char.isUpper then
        if let some n := (form.drop 1).toString.toNat? then tag := .code first.toLower n
        if (lemma.drop 1).toString.startsWith "-" then
          if let some n := (lemma.drop 2).toString.toNat? then tag := .code first.toLower n
    if let some (position,name) := priorName then
      if head == position && rel == "flat" && form.isNat && tag == .ordinary then
        tag := .named name
    result := result.push (⟨lemma.toLower, numeric || tag == .multiple, tag⟩ : Token)
    priorName := if pos == "PROPN" then some (id, form.toLower) else none
  -- Both + noun with two names in apposition: the list gives the participants.
  for (i,head) in dualHeads do
    if appositions.any (fun (h,id) => head == h && joinedNames.contains id) then
      result := result.modify i (fun t => {t with annotation := .ordinary})
  return result

private def englishNumber (s : String) : Option Nat := do
  if let some n := s.toNat? then return n
  let small := ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight",
    "nine", "ten", "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen",
    "seventeen", "eighteen", "nineteen"]
  if let some n := small.idxOf? s then return n
  let tens := ["twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety"]
  return 10 * ((← tens.idxOf? s) + 2)

private def scale : String → Nat
  | "hundred" => 100
  | "thousand" => 1000
  | "million" => 1000000
  | "billion" => 1000000000
  | _ => 1

-- Normalize a decimal without a floating-point conversion.
private def decimal (s : String) : Option (Nat × Nat) := do
  let [whole,part] := s.splitOn "." | none
  guard (part.length ≤ 24)
  let denominator := 10 ^ part.length
  let numerator := (← whole.toNat?) * denominator + (← part.toNat?)
  let g := Nat.gcd numerator denominator
  return (numerator / g, denominator / g)

-- Exact conversion only. No rounding to the nearest whole unit.
private def scaled (s : String) (factor : Nat) : Option Nat := do
  if let some n := englishNumber s then return n * factor
  let (n,d) ← decimal s
  guard (factor > 1 && factor % d == 0)
  return n * (factor / d)

private def yearNumber (s : String) : Bool :=
  s.length == 4 && s.isNat && !s.startsWith "0"

-- A capitalized numeral may be part of an established name or title.
-- Validate the corresponding external label independently of the numbers.
private def titleAt (ts : Array Token) (i : Nat) : Option String := do
  match (← ts[i]?).annotation, (← ts[i+1]?).lemma with
  | .firstInName, "nations" => some "‹First Nations›"
  | .firstInName, "lady" => some "‹First Lady›"
  | .titleNumber, "news" => some "‹Nine News›"
  | .titleNumber, "night" => do
    guard ((← ts[i]?).lemma == "one" && (← ts[i+2]?).lemma == "at" && (← ts[i+3]?).lemma == "dinner")
    return "‹Metti One Night at Dinner›"
  | .titleNumber, "-" => do
    guard (i ≥ 1 && (← ts[i-1]?).lemma == "the" && (← ts[i+2]?).lemma == "year" &&
        (← ts[i+3]?).lemma == "engagement")
    return "‹The Five-Year Engagement›"
  | _, _ => none

private def monthNames := ["january","february","march","april","may","june",
  "july","august","september","october","november","december"]

private def centuryRole : String → Role
  | "bc" => .centuryBC
  | "ad" => .centuryAD
  | _ => .century

-- Check both sides of the interval. A lone "for 3000" is not a date.
private def inYearPair (ts : Array Token) (i : Nat) : Bool :=
  let word := fun j => (ts.getD j default).lemma
  let pair := fun j =>
    yearNumber (word (j+1)) && yearNumber (word (j+3)) &&
    ((word j == "for" && word (j+2) == "-") ||
      (word j == "between" && word (j+2) == "and"))
  (i ≥ 1 && pair (i-1)) || (i ≥ 3 && pair (i-3))

private def englishTime (s : String) : Option Nat := do
  match s.splitOn "." with
  | [h] => morning (← h.toNat?) 0
  | [h,m] =>
    guard (m.length == 2)
    morning (← h.toNat?) (← m.toNat?)
  | _ => none

private def english (ts : Array Token) : Except String (List Reading) := do
  let word := fun i => (ts.getD i default).lemma
  let mut readings := #[]
  let mut consumed := 0
  for t in ts, i in [0:ts.size] do
    if i < consumed then continue
    let prev := if i > 0 then word (i-1) else ""
    let before := if i ≥ 2 then word (i-2) else ""
    let next := word (i+1)
    if ["to","-","–"].contains next then
      if let some (a,b) := monthSpan monthNames t.lemma (word (i+2)) then
        readings := readings.push a |>.push b
    if t.annotation == .paired then
      if t.lemma == "couple" && next == "of" then throw "неопределённое a couple of"
      readings := readings.push (⟨.pair,2,false⟩ : Reading)
      continue
    if t.annotation == .pluralDecades && prev == "for" then
      readings := readings.push (⟨.multipleYears,10,false⟩ : Reading)
      continue
    if t.lemma == "decade" && prev == "next" then
      readings := readings.push (⟨.nextYears, 10, false⟩ : Reading)
      continue
    if t.lemma == "decade" && prev == "a" then
      readings := readings.push (⟨.years, 10, false⟩ : Reading)
      continue
    if t.lemma.startsWith "mid-" then
      if t.lemma.endsWith "0s" then
        let year := ((t.lemma.drop 4).dropEnd 1).toString
        unless yearNumber year do throw "середина десятилетия"
        readings := readings.push (⟨.midDecade,year.toNat!,false⟩ : Reading)
        continue
      if let some start := englishNumber (t.lemma.drop 4).toString then
        if yearNumber (t.lemma.drop 4).toString then
          readings := readings.push (⟨.midYear,start,false⟩ : Reading)
          continue
        unless start ≥ 10 && start < 100 && start % 10 == 0 do throw "неподдержанное десятилетие"
        readings := readings.push (⟨.midDecadeOfCentury,start,false⟩ : Reading)
        continue
    if t.annotation == .decadeName then
      let some n := englishNumber t.lemma | throw "название десятилетия"
      readings := readings.push (⟨.decadeOfCentury,n,false⟩ : Reading)
      continue
    if prev == "ground" && t.lemma == "zero" && t.annotation == .idiom then continue
    -- In a hyphenated compound, UD may mark a number as a plain adjective.
    if next == "-" && word (i+2) == "member" then
      if let some n := englishNumber t.lemma then
        readings := readings.push (⟨.count,n,false⟩ : Reading)
        continue
    if t.annotation == .firstOccurrence then
      readings := readings.push (⟨.rank,1,false⟩ : Reading)
      continue
    if t.lemma == "sixtieth" && next == "anniversary" then
      readings := readings.push (⟨.anniversary,60,false⟩ : Reading)
      continue
    -- Do not count the coordinating conjunction or an anaphoric "of which".
    if t.annotation == .dual then
      let role := if next == "case" then Role.occurrences else Role.count
      readings := readings.push (⟨role,2,false⟩ : Reading)
      continue
    if t.lemma == "top" && next == "seed" then
      readings := readings.push (⟨.rank,1,false⟩ : Reading)
      continue
    if t.lemma == "seat" && prev == "a" && word (i+2) == "the" && word (i+3) == "board" then
      readings := readings.push (⟨.count,1,false⟩ : Reading)
      continue
    if t.lemma == "year" && prev == "a" && word (i+1) == "and" && word (i+2) == "a" && word (i+3) == "half" then
      readings := readings.push (⟨.years,1,false⟩ : Reading) |>.push ⟨.halfYears,1,false⟩
      consumed := i+4
      continue
    if t.lemma == "runner" && next == "-" && word (i+2) == "up" then
      readings := readings.push (⟨.rank,2,false⟩ : Reading)
      continue
    if t.lemma == "year" && prev == "a" && next == "ago" then
      readings := readings.push (⟨.years,1,false⟩ : Reading)
      continue
    if t.annotation == .multiple && t.lemma == "dozen" && next == "of" then
      -- Only the broad order of magnitude of a plural "dozens".
      readings := readings.push (⟨.roughTens,10,false⟩ : Reading)
      continue
    if t.lemma == "thirteenth" && next == "century" then
      readings := readings.push (⟨.century,13,false⟩ : Reading)
      continue
    if !t.numeric then continue
    if t.annotation == .distributive && prev == "between" && word (i+2) == "to" &&
        word (i+3) == "the" && word (i+4) == "next" then continue
    if let .code name n := t.annotation then
      readings := readings.push (⟨.designation name,n,false⟩ : Reading)
      continue
    if (titleAt ts i).isSome then continue
    if t.lemma == "half" && next == "a" && scale (word (i+2)) > 1 then
      let n := scale (word (i+2)) / 2
      let approx := (prev == "to" && before == "close") || ["about","around"].contains prev
      readings := readings.push (⟨.count,n,approx⟩ : Reading)
      consumed := i+3
      continue
    if prev == "aged" && next == "to" then
      let some a := englishNumber t.lemma | throw "начало возрастного диапазона"
      let some b := englishNumber (word (i+2)) | throw "конец возрастного диапазона"
      unless a ≤ b do throw "порядок возрастов"
      readings := readings.push (⟨.ageFrom,a,false⟩ : Reading) |>.push ⟨.ageThrough,b,false⟩
      consumed := i+3
      continue
    if prev == "rule" && ["–","-"].contains next then
      let some a := t.lemma.toNat? | throw "начало правления"
      let some b := (word (i+2)).toNat? | throw "конец правления"
      unless a > 0 && a ≤ b && word (i+3) != "bc" do throw "порядок годов правления"
      readings := readings.push (⟨.year,a,false⟩ : Reading) |>.push ⟨.year,b,false⟩
      consumed := i+3
      continue
    if next == "-" && word (i+3) == "bc" then
      let some a := t.lemma.toNat? | throw "начало интервала до нашей эры"
      let some b := (word (i+2)).toNat? | throw "конец интервала до нашей эры"
      unless b > 0 && b < a do throw "порядок годов до нашей эры"
      let about := ["around","about"].contains prev
      readings := readings.push (⟨.bc,a,about⟩ : Reading) |>.push ⟨.bc,b,about⟩
      consumed := i+4
      continue
    if t.annotation == .multiple && next == "of" then
      let tens := t.lemma == "ten" && word (i+2) == "billion" &&
        (ts[i+2]?.map (·.annotation)) == some .multiple && word (i+3) == "of"
      if tens || t.lemma == "billion" then
        let unitIndex := if tens then i+4 else i+2
        unless word unitIndex == "euro" do throw "единица неопределённой суммы"
        let factor := (if tens then 10 else 1) * scale "billion"
        readings := readings.push (⟨.euroMultiples, factor, false⟩ : Reading)
        consumed := unitIndex+1
        continue
    if next == "in" && ts[i+2]?.any (·.numeric) && !yearNumber (word (i+2)) then
      let some n := englishNumber t.lemma | throw "числитель доли"
      let some (d+1) := englishNumber (word (i+2)) | throw "знаменатель доли"
      unless n ≤ d+1 do throw "доля больше целого"
      let kind := if d == 99 then Role.percent else Role.proportion d
      readings := readings.push (⟨kind,n,false⟩ : Reading)
      consumed := i+3
      continue
    if next == "-" && word (i+3) == "a.m." then
      let some a := englishTime t.lemma | throw "начало времени работы"
      let some b := englishTime (word (i+2)) | throw "конец времени работы"
      unless a < b do throw "порядок часов"
      readings := readings.push (⟨.opensAt,a,false⟩ : Reading) |>.push ⟨.closesAt,b,false⟩
      consumed := i+4
      continue
    if prev == "at" && t.lemma.contains "." && next != "million" && next != "billion" then
      let [h,m] := t.lemma.splitOn "." | throw "время"
      unless m.length == 2 do throw "две цифры минут"
      let some atTime := (do clockMinute (← h.toNat?) (← m.toNat?)) | throw "время вне суток"
      readings := readings.push (⟨.atMinute,atTime,false⟩ : Reading)
      continue
    if t.lemma.endsWith "0s" then
      let year := (t.lemma.dropEnd 1).toString
      if year.length == 2 && year.isNat then
        readings := readings.push (⟨.decadeOfCentury,year.toNat!,false⟩ : Reading)
        continue
      unless yearNumber year do throw "номер десятилетия"
      let some n := year.toNat? | throw "начало десятилетия"
      let early := prev == "early" || (prev == "the" && before == "of" && i ≥ 3 && word (i-3) == "beginning")
      readings := readings.push (⟨if early then .earlyDecade else .decade,n,false⟩ : Reading)
      continue
    if t.lemma == "once" && next == "again" then continue  -- lexical repetition
    if t.lemma == "twice" && next == "more" then
      readings := readings.push (⟨.occurrences,2,false⟩ : Reading)
      continue
    if t.lemma == "once" && prev == "be" && next == "do" && before == "as" then
      continue  -- habitual past does not count occurrences
    if t.lemma == "once" && ["per","say"].contains next then
      readings := readings.push (⟨.occurrences,1,false⟩ : Reading)
      continue
    if t.lemma.endsWith "c" && (t.lemma.dropEnd 1).toString.isNat then
      let some n := (t.lemma.dropEnd 1).toString.toNat? | throw "температура"
      let kind := if prev == "under" then Role.belowCelsius else .celsius
      readings := readings.push (⟨kind,n,false⟩ : Reading)
      continue
    if next == "-" && word (i+2) == "degree" then
      let some (n,d+1) := decimal t.lemma | throw "ожидались дробные градусы"
      readings := readings.push (⟨.degreeFraction d,n,false⟩ : Reading)
      continue
    if t.annotation == .multiple then
      let role := if next == "of" && word (i+2) == "year" then Role.multipleYears else Role.multiples
      readings := readings.push (⟨role, scale t.lemma, false⟩ : Reading)
      continue
    if t.annotation == .firstInName then
      if (["world","opium"].contains next && word (i+2) == "war") || next == "coalition" then
        readings := readings.push (⟨.rank,1,false⟩ : Reading)
        continue
      throw "неподдержанное имя с First"
    if let .ordinal rank := t.annotation then
      -- "first stages" denotes a phase of a process, without an ordinal index.
      if t.lemma == "first" && next == "stage" && word (i+2) == "of" && before == "during" then
        readings := readings.push (⟨.initialPhase,1,false⟩ : Reading)
        continue
      if rank == 1 && word (i+2) == "year" then
        if let some n := englishNumber next then
          readings := readings.push (⟨.initialYears,n,false⟩ : Reading)
          consumed := i+2
          continue
      -- A "third-party majority" is kept literal. Never infer a fraction.
      if t.lemma == "third" && next == "-" && word (i+2) == "party" && word (i+3) != "majority" then continue
      let role := if next == "century" then centuryRole (word (i+2))
        else if prev == "year" then .year
        else if next == "hour" then .hourIndex else .rank
      readings := readings.push (⟨role, rank, false⟩ : Reading)
      continue
    if let .named label := t.annotation then
      let some n := t.lemma.toNat? | throw "номер в составе названия"
      readings := readings.push (⟨.designation label, n, false⟩ : Reading)
      continue
    if next == "-" && word (i+3) != "bc" then
      if let some a := englishNumber t.lemma then
        if let some b := englishNumber (word (i+2)) then
          if a ≥ 20 && a ≤ 90 && a % 10 == 0 && b > 0 && b < 10 && !t.lemma.isNat && !(word (i+2)).isNat then
            readings := readings.push (⟨.count, a+b, ["some","about","around"].contains prev⟩ : Reading)
            consumed := i+3
            continue
    if t.lemma.contains "." && next == "euro" then
      let some amount := scaled t.lemma 1000 | throw "цена с точностью до тысячной"
      unless (word (i+2) == "per" && word (i+3) == "litre") ||
          (before == "average" && prev == "of" && readings.any (·.role == .milliEuroPerLitre)) do
        throw "не указана единица объёма"
      readings := readings.push (⟨.milliEuroPerLitre,amount,false⟩ : Reading)
      continue
    if t.lemma == "billion" && prev == "a" && next == "dollar" then
      readings := readings.push (⟨.dollar,1000000000,false⟩ : Reading)
      continue
    if let some tens := englishNumber t.lemma then
      if let some units := englishNumber next then
        if tens ≥ 20 && tens ≤ 90 && tens % 10 == 0 && units > 0 && units < 10 &&
            !t.lemma.isNat && !next.isNat && word (i+2) == "man" then
          readings := readings.push (⟨.count,tens+units,false⟩ : Reading)
          consumed := i+2
          continue
    let factor := scale next
    let ordinal := t.lemma.any Char.isDigit &&
      ["st", "nd", "rd", "th"].contains (t.lemma.takeEnd 2).toString
    let some n := scaled (if ordinal then (t.lemma.dropEnd 2).toString else t.lemma) factor
      | throw s!"неподдержанное числительное en_pud {t.lemma}"
    if factor > 1 then consumed := i+2
    let role : Role :=
      if prev == "$" then
        if i ≥ 3 && before == "than" && word (i-3) == "more" then .aboveDollar else .dollar
      else if prev == "£" then .gbp
      else if prev == "€" then
        if i ≥ 3 && before == "than" && word (i-3) == "more" then .aboveEuro else .euro
      else if next == "euro" || (factor > 1 && word (i+2) == "euro") then .euro
      else if prev == "which" && before == "of" && factor > 1 && readings.back?.any (·.role == .euro) then .euro
      else if prev == "be" && t.annotation == .ageInClause && n < 130 then .ageAt
      else if next == "%" || next == "percent" then
        if prev == "over" || (before == "more" && prev == "than") then .abovePercent
        else if prev == "below" then .belowPercent
        else if prev == "almost" then .almostPercent
        else if prev == "to" && before == "up" then .upToPercent else .percent
      else if next == "kilowatt" then
        if i ≥ 3 && word (i-3) == "as" && before == "much" && prev == "as" then .upToKiloWatt else .kiloWatt
      else if next == "kilometer" then if prev == "over" then .aboveKm else .kilometer
      else if (before == "more" && prev == "than") || prev == "over" then .aboveCount
      else if before == "at" && prev == "least" then .minimumCount
      else if prev == "billboard" then .designation prev
      else if next == "doctor" && word (i+2) == "per" then .doctors
      else if prev == "per" && next == "inhabitant" && before == "doctor" then .perInhabitants
      else if prev == "series" then .seriesNumber
      else if before == "," && prev == "now" && next == "," && n < 130 then .ageNow
      else if prev == "october" && next == "," && yearNumber (word (i+2)) then .october
      else if prev == "september" && next == "," && yearNumber (word (i+2)) then .september
      else if prev == "march" && next == "," && yearNumber (word (i+2)) then .march
      else if prev == "august" && next == "," && yearNumber (word (i+2)) then .august
      else if prev == "january" && next == "," && yearNumber (word (i+2)) then .january
      else if next == "march" && yearNumber (word (i+2)) then .march
      else if next == "april" && yearNumber (word (i+2)) then .april
      else if prev == "april" && next == "," && n ≥ 1 && n ≤ 30 then .april
      else if next == "may" && yearNumber (word (i+2)) then .may
      else if ordinal && next == "of" && word (i+2) == "november" then .november
      else if ordinal && next == "of" && word (i+2) == "january" then .january
      else if ordinal && next == "january" then .january
      else if ordinal && next == "of" && word (i+2) == "march" then .march
      else if next == "october" || (ordinal && next == "of" && word (i+2) == "october") then .october
      else if next == "december" || (ordinal && next == "of" && word (i+2) == "december") then .december
      else if next == "june" || (ordinal && next == "of" && word (i+2) == "june") then .june
      else if prev == "grade" then .grade
      else if next == "meter" then .meter
      else if next == "hectare" || (next == "-" && word (i+2) == "hectare") then .hectare
      else if word (if factor > 1 then i+2 else i+1) == "ton" then .ton
      else if next == "foot" then .foot
      else if ordinal && next == "century" then centuryRole (if word (i+2) == "bce" then "bc" else word (i+2))
      else if next == "thousand" && word (i+2) == "year" && factor == 1000 then .years
      else if prev == "day" then .dayIndex
      -- "three times more" is a ratio, not a count of events.
      else if next == "time" && !["more","less","as"].contains (word (i+2)) then .occurrences
      else if next == "occasion" then .occurrences
      else if prev == "last" && next == "decade" then .lastDecades
      else if ["last","final","past"].contains prev && before == "the" && next == "year" then .lastYears
      else if next == "session" && word (i+2) == "per" && word (i+3) == "week" then .perWeek
      else if prev == "no." || (prev == "number" && t.lemma == "one") || ordinal then .rank
      else if next == "year" && prev == "almost" then .almostYears
      else if next == "-" && word (i+2) == "year" && word (i+3) == "-" && word (i+4) == "old" then .ageAt
      else if next == "year" && (word (i+2) == "old" || (word (i+2) == "-" && word (i+3) == "old")) then .ageAt
      else if next == "year" || (next == "-" && word (i+2) == "year") then .years
      else if prev == "between" && next == "and" && (englishNumber (word (i+2))).isSome &&
          word (i+3) == "year" then .years
      else if next == "week" || (next == "-" && word (i+2) == "week") then .weeks
      else if next == "day" && word (i+2) == "per" && word (i+3) == "year" then .daysPerYear
      else if next == "day" then .days
      else if next == "month" then .months
      else if next == "minute" then .minutes
      else if next == "second" then .seconds
      else if next == "hour" then .hours
      else if next == "bc" || next == "bce" then .bc
      else if next == "ad" then .ad
      else if before == "at" && prev == "just" && next == "," &&
        ["she","he","i"].contains (word (i+2)) && word (i+3) == "be" && n < 130 then .onlyAge
      else if yearNumber t.lemma && next == "presidential" && ["election","campaign"].contains (word (i+2)) then .year
      else if yearNumber t.lemma && next == "general" && word (i+2) == "election" then .year
      else if yearNumber t.lemma && prev == "for" && next == "at" && word (i+2) == "least" then .year
      else if yearNumber t.lemma && prev == "," && monthNames.contains before then .year
      else if yearNumber t.lemma && prev == "," && before == "year" then .year
      else if yearNumber t.lemma && prev == "from" && before == "article" then .year
      else if yearNumber t.lemma && before == "early" && prev == "as" then .year
      else if yearNumber t.lemma && next == "off" && word (i+2) == "-" && word (i+3) == "season" then .year
      else if yearNumber t.lemma && (["album","film","nascar"].contains next ||
          word (i+3) == "film") then .year
      else if yearNumber t.lemma && prev == "(" && next == ")" && t.annotation == .parentheticYear then .year
      else if yearNumber t.lemma && ["treaty","convention"].contains next && word (i+2) == "of" then .year
      else if yearNumber t.lemma && before == "year" && prev == "be" then .year
      else if inYearPair ts i then .year
      else if yearNumber t.lemma && prev == "to" && before == "forward" then .year
      else if yearNumber t.lemma && next == "handover" && before == "since" then .year
      else if yearNumber t.lemma && next == "be" && word (i+2) == "proclaim" then .year
      else if yearNumber t.lemma && before == "date" && prev == "(" && next == ")" then .year
      else if yearNumber t.lemma && monthNames.contains prev then .year
      else if yearNumber t.lemma && ["spring","summer","winter","autumn","fall"].contains prev then .year
      else if yearNumber t.lemma && ["winter","summer"].contains next &&
          ["universiade","olympic"].contains (word (i+2)) then .year
      else if yearNumber t.lemma && prev == "," && i ≥ 3 && monthNames.contains (word (i-3)) &&
          (word (i-2)).isNat then .year
      else if yearNumber t.lemma && ((next == "or" && yearNumber (word (i+2))) ||
          (prev == "or" && yearNumber before)) then .year
      else if prev == "of" && ["summer","winter","spring","fall","autumn"].contains before &&
          yearNumber t.lemma then .year
      else if ["in","by"].contains prev && n >= 100 && n < 1000 && [".",","].contains next then .year
      else if ["in","until","by","since","after"].contains prev && n >= 1000 && n < 10000 then .year
      else .count
    let approx := ["around","about","approximately","ca."].contains prev ||
      (prev == "the" && before == "about" && ordinal && next == "century") ||
      (prev == "to" && before == "equal" && i ≥ 5 && word (i-3) == "less" &&
        word (i-4) == "or" && word (i-5) == "more") ||
      (["$","£","€"].contains prev && ["around","about","estimate"].contains before)
    readings := readings.push (⟨role, n, approx⟩ : Reading)
  return readings.toList

/-- Год может перейти в начало фразы. Внутри одной роли сохраняем порядок и
    кратность, чтобы перестановка двух дат или двух сумм не прошла проверку. -/
def agree (xs ys : List Reading) : Bool :=
  (xs ++ ys).all fun r =>
    xs.filter (·.role == r.role) == ys.filter (·.role == r.role)

private def pilot := (List.range 20).map (fun i => 1 + 50 * i)
private def positions := pilot ++ ((List.range 1000).map Nat.succ).filter (!pilot.contains ·)

private structure Row where
  position : Nat
  sentId : String
  readings : List Reading
  text : String := ""

private def rows (tsv : String) : Except String (Array Row) := do
  let "position\tsent_id\tform" :: lines := tsv.crlfToLf.trimAsciiEnd.toString.splitOn "\n"
    | throw "неверный заголовок pud-laiu.tsv"
  if lines.length < pilot.length || lines.length > positions.length then
    throw s!"неверное число строк pud-laiu.tsv {lines.length}"
  let mut result := #[]
  let mut seen : Std.HashSet String := {}
  for line in lines, pos in positions do
    let [p, id, text] := line.splitOn "\t" | throw s!"неверный формат позиции {pos}"
    if p != toString pos || id.isEmpty || seen.contains id || text.trimAscii.isEmpty then
      throw s!"нарушен порядок, повтор ID или пустое поле в позиции {pos}"
    seen := seen.insert id
    let readings ← (extract text).mapError fun e => s!"{pos} {id} — {e}"
    result := result.push (⟨pos, id, readings, text⟩ : Row)
  return result

private def compareSource (data : Array Row) (conllu : String) : Except String Unit := do
  let blocks := (conllu.crlfToLf.trimAsciiEnd.toString.splitOn "\n\n").toArray
  if blocks.size != positions.length then throw s!"в en_pud {blocks.size} предложений"
  for row in data do
    let label := s!"{row.position} {row.sentId}"
    let some block := blocks[row.position - 1]? | throw s!"нет позиции {label}"
    if !(block.splitOn "\n").contains ("# sent_id = " ++ row.sentId) then
      throw s!"позиция не совпадает с en_pud {label}"
    let ts ← (tokens block).mapError fun e => s!"{label} — {e}"
    for i in [0:ts.size] do
      if let some title := titleAt ts i then
        unless row.text.contains title do throw s!"{label} — утрачено именование {title}"
    let expected ← (english ts).mapError fun e => s!"{label} — {e}"
    unless agree row.readings expected do
      throw s!"{label} — Laiu {repr row.readings}, en_pud {repr expected}"

private def corpus := include_str "../../Корпус/pud-laiu.tsv"
private def revisions := include_str "../../Корпус/pud-retest.tsv"
private def third := include_str "../../Корпус/pud-third.tsv"
private def contrast := include_str "../../Корпус/pud-contrast.tsv"
private def stance := include_str "../../Корпус/pud-stance.tsv"
private def scope := include_str "../../Корпус/pud-scope.tsv"
private def repair := include_str "../../Корпус/pud-repair.tsv"
private def focus := include_str "../../Корпус/pud-focus.tsv"
private def bindingTrial := include_str "../../Корпус/pud-binding.tsv"
private def repeatTrial := include_str "../../Корпус/pud-repeat.tsv"

-- The first pass missed an ordinal. Pin the historical correction by ID,
-- verify the insertion and check the new reading against unmodified UD.
private def restoresOrdinal (row : Row) (text : String) (rs : List Reading) : Bool :=
  row.sentId == "w03005014" && row.position == 936 &&
  -- The nominal subject was also moved before the inchoative verb.
  let onset := "тиа ри ло"
  let pieces := row.text.splitOn (" " ++ onset ++ " ")
  match pieces with
  | [frame, subject] =>
    text == frame ++ " ит кати " ++ (subject.dropEnd 1).toString ++ " " ++ onset ++ "." &&
    subject.endsWith "." &&
    agree rs (row.readings ++ [⟨.rank,1,false⟩])
  | _ => false

-- Only documented numeric corrections may change the archived inventory.
-- A bare dollar symbol supplies no country qualifier.
private def current (data : Array Row) (tsv : String) : Except String (Array Row) := do
  let "sent_id\toriginal\tform" :: lines := tsv.crlfToLf.trimAsciiEnd.toString.splitOn "\n"
    | throw "неверный заголовок pud-retest.tsv"
  data.mapM fun row => do
    let usd := row.readings.any (·.role == .usd)
    let some line := lines.find? (·.startsWith (row.sentId ++ "\t"))
      | if usd then throw s!"не уточнена валюта в {row.sentId}" else return row
    let [_, _, text] := line.splitOn "\t" | throw "поля повторной проверки"
    let readings ← extract text
    if usd then
      unless text == row.text.replace "‹USD›" "‹Dollar›" do
        throw s!"при замене валюты изменился текст {row.sentId}"
      let neutral := row.readings.map fun r => if r.role == .usd then {r with role := .dollar} else r
      unless readings == neutral do throw s!"нужна только замена USD на Dollar в {row.sentId}"
    else unless agree row.readings readings || restoresOrdinal row text readings do
      throw s!"необоснованная правка числа в {row.sentId}"
    return {row with readings, text}

-- A revised utterance must still convey every numeric role of the corrected
-- rendering, including approximation, units and order within one role.
private def checkRevisions (data : Array Row) (tsv : String)
    (expectedSeries : List (String × Nat × SeriesUse) := []) : Except String Nat := do
  let "sent_id\toriginal\tform" :: lines := tsv.crlfToLf.trimAsciiEnd.toString.splitOn "\n"
    | throw "неверный заголовок pud-retest.tsv"
  let mut seen : Std.HashSet String := {}
  let mut series := #[]
  for line in lines do
    let [id, _, text] := line.splitOn "\t" | throw "поля повторной проверки"
    let some row := data.find? (·.sentId == id) | throw s!"неизвестный ID {id}"
    if seen.contains id || text.trimAscii.isEmpty then throw s!"повтор или пустой текст {id}"
    seen := seen.insert id
    let (rs,tags) ← inspectNumbers text
    unless agree row.readings rs do throw s!"числа изменились в {id}"
    for (n,mode) in tags do
      series := series.push (id,n,mode)
      if mode == .index && !explicitSeriesIndex text n then throw s!"неоднозначный номер в {id}"
  unless series.toList == expectedSeries do throw s!"изменилось прочтение серии {repr series}"
  return seen.size

open Lean Elab Command in
run_cmd
  let data ← match (rows corpus).bind (current · revisions) with
    | .error e => throwError "pud-laiu.tsv — {e}"
    | .ok data => pure data
  let n := data.foldl (fun acc r => acc + r.readings.length) 0
  match checkRevisions data revisions with
  | .error e => throwError "pud-retest.tsv — {e}"
  | .ok count => logInfo m!"PUD · проверено редакций — {count}"
  match checkRevisions data third with
  | .error e => throwError "pud-third.tsv — {e}"
  | .ok count =>
    unless count == 6 do throwError "pud-third.tsv — ожидалось шесть проб"
    logInfo m!"PUD · третьи чтения — {count}"
  -- Зафиксированы также две исторические формы. Их не принимаем за явный номер.
  match checkRevisions data contrast [("n02016006",1,.postposed)] with
  | .error e => throwError "pud-contrast.tsv — {e}"
  | .ok count =>
    unless count == 10 do throwError "pud-contrast.tsv — ожидалось десять проб"
    logInfo m!"PUD · дополнительные чтения — {count}"
  for (name, forms, expected, modes) in [("stance", stance, 6, []), ("scope", scope, 8, []),
      ("repair", repair, 51, [("n01121051",2,SeriesUse.title)]),
      ("focus", focus, 6, [("n01121051",2,SeriesUse.index)]), ("binding", bindingTrial, 2, []),
      ("repeat", repeatTrial, 2, [])] do
    match checkRevisions data forms modes with
    | .error e => throwError "pud-{name}.tsv — {e}"
    | .ok count =>
      unless count == expected do throwError "pud-{name}.tsv — ожидалось {expected} проб"
      logInfo m!"PUD · {name} — {count}"
  let nonempty := data.filter (!·.readings.isEmpty)
  let root? ← IO.getEnv "LAIU_PUD_ROOT"
  if let some root := root? then
    if root.trimAscii.isEmpty then throwError "пустой путь LAIU_PUD_ROOT"
    let path := System.FilePath.mk root / "UD_English-PUD" / "en_pud-ud-test.conllu"
    let source ← IO.FS.readFile path
    if let .error e := compareSource data source then throwError "{e}"
  unless data.size == 1000 && n == 563 && nonempty.size == 376 do
    throwError "изменение PUD — {n} групп в {nonempty.size} из {data.size} строк. Проверьте с LAIU_PUD_ROOT"
  -- Защита от одновременного пропуска чисел с обеих сторон. Новые строки
  -- участвуют в сверке, но не меняют контрольные объёмы первого пилота.
  let initial := data.extract 0 pilot.length
  unless initial.foldl (fun acc r => acc + (r.readings.filter (·.role != .pair)).length) 0 == 17 &&
      initial.foldl (fun acc r => acc + r.readings.length) 0 == 18 &&
      (initial.filter (!·.readings.isEmpty)).size == 11 do
    throwError "изменилось количество чисел в пилоте. Проверьте с LAIU_PUD_ROOT"
  if root?.isSome then
    logInfo m!"PUD · Laiu и en_pud, сопоставлено {n} групп в {nonempty.size} из {data.size} строк с учётом редакций"
  else
    logInfo m!"PUD · Laiu, {n} чисел в {nonempty.size} из {data.size} строк. Для сверки задайте LAIU_PUD_ROOT."

-- Независимые примеры и контрпримеры вне переводов.
#guard (extract "лумэ си таурам").toOption != (extract "таурам").toOption
#guard (extract "у киран ло тэлакам.").toOption != (extract "у киран ло.").toOption
#guard (extract "о вэри китим тумо бу.").toOption != (extract "китим тумо бу.").toOption
#guard (extract "ин ики тум бу ин мэви тумо.").toOption != (extract "ин ики тум бу.").toOption
#guard (extract "эн тибон лурос тупоси ин ит китик катим тумо").toOption !=
  (extract "эн тупоси лурос тибон ин ит китик катим тумо").toOption
#guard (english #[⟨"pair",false,.paired⟩]).toOption == some [⟨.pair,2,false⟩]
#guard (english #[⟨"couple",false,.paired⟩, ⟨"of",false,.ordinary⟩]).toOption == none
#guard (english #[⟨"both",false,.ordinary⟩, ⟨"friends",false,.ordinary⟩]).toOption == some []
#guard (english #[⟨"both",false,.dual⟩, ⟨"friends",false,.ordinary⟩]).toOption == some [⟨.count,2,false⟩]
#guard (english #[⟨"for",false,.ordinary⟩, ⟨"decade",false,.pluralDecades⟩]).toOption ==
  some [⟨.multipleYears,10,false⟩]
#guard (extract "эн тубом лурос тарэк").toOption ==
  some [⟨.monthBoundary,12,false⟩, ⟨.monthBoundary,1,false⟩]
#guard (english #[⟨"december",false,.ordinary⟩, ⟨"-",false,.ordinary⟩, ⟨"january",false,.ordinary⟩]).toOption ==
  some [⟨.monthBoundary,12,false⟩, ⟨.monthBoundary,1,false⟩]
#guard !agree [⟨.monthBoundary,6,false⟩, ⟨.monthBoundary,8,false⟩]
  [⟨.monthBoundary,8,false⟩, ⟨.monthBoundary,6,false⟩]
#guard !agree [⟨.pair,2,false⟩] [⟨.count,2,false⟩]
#guard !agree [⟨.multipleYears,10,false⟩] [⟨.years,10,false⟩]
#guard (english #[⟨"between",false,.ordinary⟩, ⟨"one",true,.distributive⟩, ⟨"house",false,.ordinary⟩,
  ⟨"to",false,.ordinary⟩, ⟨"the",false,.ordinary⟩, ⟨"next",false,.ordinary⟩]).toOption == some []
#guard (english #[⟨"between",false,.ordinary⟩, ⟨"one",true,.distributive⟩, ⟨"house",false,.ordinary⟩,
  ⟨"and",false,.ordinary⟩, ⟨"two",true,.ordinary⟩, ⟨"others",false,.ordinary⟩]).toOption ==
  some [⟨.count,1,false⟩, ⟨.count,2,false⟩]
#guard (english #[⟨"for",false,.ordinary⟩, ⟨"decade",false,.ordinary⟩]).toOption == some []
#guard (english #[⟨"first",true,.ordinal 1⟩, ⟨"greek",false,.ordinary⟩,
  ⟨"text",false,.ordinary⟩, ⟨"begin",false,.ordinary⟩]).toOption == some [⟨.rank,1,false⟩]
#guard (current #[⟨1, "x", [], "ир."⟩]
  "sent_id\toriginal\tform\nx\tdigest\tит кати ир.").toOption.isNone
#guard (current #[⟨936, "w03005014", [], "ир."⟩]
  "sent_id\toriginal\tform\nw03005014\tdigest\tит кити ир.").toOption.isNone
#guard (current #[⟨936, "w03005014", [], "ир."⟩]
  "sent_id\toriginal\tform\nw03005014\tdigest\tит кати ир. ит кати ир.").toOption.isNone
#guard (checkRevisions #[⟨1, "x", [⟨.count, 2, false⟩], "кити ир."⟩]
  "sent_id\toriginal\tform\nx\tdigest\tкити ир.").toOption == some 1
#guard (checkRevisions #[⟨1, "x", [⟨.count, 2, false⟩], "кити ир."⟩]
  "sent_id\toriginal\tform\nx\tdigest\tит кити ир.").toOption == none
#guard (extract "лэпо ит катими кати тумо си топу.").toOption ==
  some [⟨.bc, 101, true⟩]
#guard (extract "(кити тэл катими), кати па кити ‹USD›.").toOption ==
  some [⟨.percent, 2, false⟩, ⟨.usd, 10000002, false⟩]
#guard (extract "ит кати, кати тумо.").toOption ==
  some [⟨.rank, 1, false⟩, ⟨.years, 1, false⟩]
#guard (extract "тэ кати катим эт").toOption == none
#guard (extract "ит нэ тумо").toOption == none
#guard (extract "кати па па нэ ‹USD›").toOption == none
#guard (extract "кити тэл нэ").toOption == none
#guard (english #[⟨"$", false, .ordinary⟩, ⟨"7", true, .ordinary⟩, ⟨"billion", true, .ordinary⟩]).toOption ==
  some [⟨.dollar, 7000000000, false⟩]
#guard !agree [⟨.usd, 100, false⟩] [⟨.dollar, 100, false⟩]
#guard (current #[⟨1, "x", [⟨.usd, 2, false⟩], "кити ‹USD›."⟩]
  "sent_id\toriginal\tform\nx\tdigest\tкити ‹USD›.").toOption.isNone
#guard (current #[⟨1, "x", [⟨.usd, 2, false⟩], "кити ‹USD›."⟩]
  "sent_id\toriginal\tform\nx\tdigest\tкоти ‹Dollar›.").toOption.isNone
#guard (current #[⟨1, "x", [⟨.usd, 2, false⟩], "кити ‹USD›."⟩]
  "sent_id\toriginal\tform\nx\tdigest\tкити ‹Dollar›.").toOption.isSome
#guard (extract "бо китим ‹Dollar›. ли ни уки ир. бо уки ир.").toOption ==
  some [⟨.aboveDollar,20,false⟩, ⟨.minimumCount,6,false⟩, ⟨.aboveCount,6,false⟩]
#guard !agree [⟨.minimumCount,6,false⟩] [⟨.aboveCount,6,false⟩]
#guard !agree [⟨.december,1,false⟩] [⟨.october,1,false⟩]
#guard (extract "китим котивэ").toOption == some [⟨.occurrences,23,false⟩]
#guard (english #[⟨"four",true,.ordinary⟩, ⟨"time",false,.ordinary⟩, ⟨"more",false,.ordinary⟩]).toOption ==
  some [⟨.count,4,false⟩]
#guard (english #[⟨"four",true,.ordinary⟩, ⟨"time",false,.ordinary⟩, ⟨"in",false,.ordinary⟩]).toOption ==
  some [⟨.occurrences,4,false⟩]
#guard (extract "тэлак эн ит китик тумо").toOption == some [⟨.decade,2000,false⟩]
#guard !agree [⟨.year,2000,false⟩] [⟨.decade,2000,false⟩]
#guard (extract "ит кити тум").toOption == some [⟨.dayIndex,2,false⟩]
#guard englishTime "6.03" == some 363
#guard englishTime "6.3" == none
#guard englishTime "6.60" == none
#guard (extract "(эн уки томис котим тилис лурос катим томис ин пур)").toOption ==
  some [⟨.opensAt,390,false⟩, ⟨.closesAt,600,false⟩]
#guard (extract "(эн уки томис уким тилис лурос катим томис ин пур)").toOption == none
#guard (extract "(эн катим томис лурос уки томис ин пур)").toOption == none
#guard (extract "(эн уки томис лурос катим томис)").toOption == none
#guard (extract "томис").toOption == none
#guard (extract "ит кити томис").toOption == none
#guard (extract "ин китим коти томис отом ати тилис").toOption == some [⟨.atMinute,1439,false⟩]
#guard (extract "ин китим оти томис кати тилис").toOption == none
#guard (extract "ин кити томис уким тилис").toOption == none
#guard (extract "ин кити томис коти тум").toOption == none
#guard !agree [⟨.atMinute,120,false⟩] [⟨.minutes,120,false⟩]
#guard (english #[⟨"at",false,.ordinary⟩, ⟨"23.45",true,.ordinary⟩]).toOption ==
  some [⟨.atMinute,1425,false⟩]
#guard (english #[⟨"at",false,.ordinary⟩, ⟨"24.00",true,.ordinary⟩]).toOption == none
#guard (extract "уки типули").toOption == some [⟨.seconds,6,false⟩]
#guard !agree [⟨.seconds,6,false⟩] [⟨.minutes,6,false⟩]
#guard (extract "то ит кати томис").toOption == some [⟨.hourIndex,1,false⟩]
#guard !agree [⟨.hourIndex,1,false⟩] [⟨.hours,1,false⟩]
#guard (extract "ни китим тэл катими").toOption == some [⟨.belowPercent,20,false⟩]
#guard !agree [⟨.belowPercent,20,false⟩] [⟨.almostPercent,20,false⟩]
#guard (extract "бо оти ‹Kilometer›").toOption == some [⟨.aboveKm,4,false⟩]
#guard !agree [⟨.aboveKm,4,false⟩] [⟨.kilometer,4,false⟩]
#guard (extract "атим ‹Hectare›").toOption == some [⟨.hectare,90,false⟩]
#guard !agree [⟨.hectare,90,false⟩] [⟨.meter,90,false⟩]
#guard (english #[⟨"1st",true,.ordinary⟩, ⟨"january",false,.ordinary⟩,
  ⟨"49",true,.ordinary⟩, ⟨"bc",false,.ordinary⟩]).toOption ==
  some [⟨.january,1,false⟩, ⟨.bc,49,false⟩]
#guard (extract "ит кати тум си тарэк си ит отим ати тумо си топу").toOption ==
  some [⟨.january,1,false⟩, ⟨.bc,49,false⟩]
#guard (english #[⟨"that",false,.ordinary⟩, ⟨"last",false,.ordinary⟩, ⟨"ten",true,.ordinary⟩,
  ⟨"year",false,.ordinary⟩]).toOption == some [⟨.years,10,false⟩]
#guard (english #[⟨"the",false,.ordinary⟩, ⟨"last",false,.ordinary⟩, ⟨"ten",true,.ordinary⟩,
  ⟨"year",false,.ordinary⟩]).toOption == some [⟨.lastYears,10,false⟩]
#guard (extract "у вэри ло оким оти тумо").toOption == some [⟨.ageAt,84,false⟩]
#guard (english #[⟨"thirteenth",false,.ordinary⟩, ⟨"century",false,.ordinary⟩]).toOption ==
  some [⟨.century,13,false⟩]
#guard !agree [⟨.roughTens,10,false⟩] [⟨.count,10,false⟩]
#guard (extract "ото вэмаур куа катил бэпор").toOption ==
  some [⟨.doctors,5,false⟩, ⟨.perInhabitants,100000,false⟩]
#guard !agree [⟨.perInhabitants,100000,false⟩] [⟨.count,100000,false⟩]
#guard (extract "мэпи си тэлак эн ит китик тумо").toOption == some [⟨.earlyDecade,2000,false⟩]
#guard !agree [⟨.earlyDecade,2000,false⟩] [⟨.midDecade,2000,false⟩]
#guard (english #[⟨"twenty",true,.ordinary⟩, ⟨"eight",true,.ordinary⟩,
  ⟨"man",false,.ordinary⟩]).toOption == some [⟨.count,28,false⟩]
#guard (extract "катик котими уким ото тэл катик ‹Euro› куа мэви ‹Litre›").toOption ==
  some [⟨.milliEuroPerLitre,1365,false⟩]
#guard (extract "катик котими уким ото тэл катик ‹Euro›").toOption == none
#guard (extract "катик котими уким ото тэл катик ‹Euro› куа мэви ‹Meter›").toOption == none
#guard !agree [⟨.milliEuroPerLitre,1365,false⟩] [⟨.euro,1365,false⟩]
#guard (english #[⟨"1.335",true,.ordinary⟩, ⟨"euro",false,.ordinary⟩, ⟨"per",false,.ordinary⟩,
  ⟨"litre",false,.ordinary⟩]).toOption == some [⟨.milliEuroPerLitre,1335,false⟩]
#guard (english #[⟨"1.3351",true,.ordinary⟩, ⟨"euro",false,.ordinary⟩, ⟨"per",false,.ordinary⟩,
  ⟨"litre",false,.ordinary⟩]).toOption == none
#guard (extract "кити томис").toOption == some [⟨.hours,2,false⟩]
#guard !agree [⟨.hours,2,false⟩] [⟨.opensAt,120,false⟩]
#guard !agree [⟨.hours,2,false⟩] [⟨.minutes,2,false⟩]
#guard (extract "ит ати тум си тутал").toOption == some [⟨.september,9,false⟩]
#guard (extract "ит уким тумо оту викисри").toOption == some [⟨.anniversary,60,false⟩]
#guard !agree [⟨.anniversary,60,false⟩] [⟨.year,60,false⟩]
#guard (extract "коти росута").toOption == some [⟨.occurrences,3,false⟩]
#guard (extract "кити тумо эн мэпи си кусут").toOption == some [⟨.initialYears,2,false⟩]
#guard !agree [⟨.initialYears,2,false⟩] [⟨.years,2,false⟩]
#guard (english #[⟨"some",false,.ordinary⟩, ⟨"thirty",true,.ordinary⟩,
  ⟨"-",false,.ordinary⟩, ⟨"nine",true,.ordinary⟩]).toOption == some [⟨.count,39,true⟩]
#guard (english #[⟨"30",true,.ordinary⟩, ⟨"-",false,.ordinary⟩,
  ⟨"9",true,.ordinary⟩]).toOption == some [⟨.count,30,false⟩, ⟨.count,9,false⟩]
#guard (extract "лувэ катими китим тумо").toOption == some [⟨.almostYears,120,false⟩]
#guard !agree [⟨.almostYears,120,false⟩] [⟨.years,120,true⟩]
#guard (extract "лаку тосу си ит китик тумо").toOption == some [⟨.midYear,2000,false⟩]
#guard (english #[⟨"mid-2000",true,.ordinary⟩]).toOption == some [⟨.midYear,2000,false⟩]
#guard !agree [⟨.midYear,2000,false⟩] [⟨.year,2000,false⟩]
#guard (extract "лаку тосу си тэлак эн ит китик тумо").toOption == some [⟨.midDecade,2000,false⟩]
#guard !agree [⟨.midDecade,1980,false⟩] [⟨.decade,1980,false⟩]
#guard (extract "току кити тэлак").toOption == some [⟨.lastDecades,2,false⟩]
#guard (extract "кати тумо на кати тэл кити тумо").toOption ==
  some [⟨.years,1,false⟩, ⟨.halfYears,1,false⟩]
#guard !agree [⟨.halfYears,1,false⟩] [⟨.proportion 1,1,false⟩]
#guard (extract "кати тэл коти тумо").toOption == none
#guard (extract "ит кати тум си турику").toOption == some [⟨.march,1,false⟩]
#guard !agree [⟨.march,1,false⟩] [⟨.april,1,false⟩]
#guard (extract "коти росута ин мэви тумэр").toOption == some [⟨.perWeek,3,false⟩]
#guard !agree [⟨.perWeek,3,false⟩] [⟨.occurrences,3,false⟩]
#guard (extract "мэту си тумоам си вэрири си ‹K› ри ло катим уки тумо").toOption ==
  some [⟨.ageAt,16,false⟩]
#guard !agree [⟨.ageAt,16,false⟩] [⟨.years,16,false⟩]
#guard (extract "морэ катими па нэ").toOption == some [⟨.multiples,1000000000,false⟩]
#guard (extract "ит котим тум си турибэ").toOption == some [⟨.may,30,false⟩]
#guard (extract "тосик лан лукун «кати»").toOption == some [⟨.seriesNumber,1,false⟩]
#guard (extract "ит кити тувома си бинэкам").toOption == some [⟨.seriesNumber,2,false⟩]
#guard explicitSeriesIndex "ит кити тувома си бинэкам" 2
#guard !(explicitSeriesIndex "ит кити тувома си бинэкам" 3)
#guard !(explicitSeriesIndex "борэ кити" 2)
#guard !(explicitSeriesIndex "тувома лан лукун «кити»" 2)
#guard !(explicitSeriesIndex "тувома лан лукун «ит кити тувома си бинэкам»" 2)
#guard !(explicitSeriesIndex "«ит кити тувома си бинэкам" 2)
#guard !(explicitSeriesIndex "ит кити тувома си бинэкам»" 2)
#guard !(explicitSeriesIndex "тосик лан лукун «кити»" 2)
#guard !(explicitSeriesIndex "кити тувома си бинэкам" 2)
#guard !(explicitSeriesIndex "ит кити тувома си бинэкам на борэ коти" 2)
#guard (extract "кити тувома").toOption == some [⟨.count,2,false⟩]
#guard (extract "току кити тумо").toOption == some [⟨.lastYears,2,false⟩]
#guard !agree [⟨.lastYears,2,false⟩] [⟨.lastDecades,2,false⟩]
#guard (english #[⟨"runner",false,.ordinary⟩, ⟨"-",false,.ordinary⟩,
  ⟨"up",false,.ordinary⟩]).toOption == some [⟨.rank,2,false⟩]
#guard (english #[⟨"billboard",false,.ordinary⟩, ⟨"200",true,.ordinary⟩]).toOption ==
  some [⟨.designation "billboard",200,false⟩]
#guard (english #[⟨"five",true,.titleNumber⟩, ⟨"-",false,.ordinary⟩,
  ⟨"year",false,.ordinary⟩, ⟨"plan",false,.ordinary⟩]).toOption == some [⟨.years,5,false⟩]
#guard (english #[⟨"mid-1980s",true,.ordinary⟩]).toOption == some [⟨.midDecade,1980,false⟩]
#guard (english #[⟨"mid-1985s",true,.ordinary⟩]).toOption == none
#guard (english #[⟨"day",false,.ordinary⟩, ⟨"two",true,.ordinary⟩, ⟨"thousand",true,.ordinary⟩,
  ⟨"year",false,.ordinary⟩]).toOption == some [⟨.years,2000,false⟩]
#guard (english #[⟨"in",false,.ordinary⟩, ⟨"393",true,.ordinary⟩, ⟨"day",false,.ordinary⟩]).toOption ==
  some [⟨.days,393,false⟩]
#guard (english #[⟨"once",true,.ordinary⟩, ⟨"per",false,.ordinary⟩, ⟨"day",false,.ordinary⟩]).toOption ==
  some [⟨.occurrences,1,false⟩]
#guard (english #[⟨"once",true,.ordinary⟩]).toOption == none  -- once alone can mean formerly
#guard (extract "ит кити тум си тубом").toOption == some [⟨.december,2,false⟩]
#guard (english #[⟨"between",false,.ordinary⟩, ⟨"one",true,.ordinary⟩, ⟨"and",false,.ordinary⟩,
  ⟨"two",true,.ordinary⟩, ⟨"year",false,.ordinary⟩]).toOption ==
  some [⟨.years,1,false⟩, ⟨.years,2,false⟩]
#guard (english #[⟨"first",true,.ordinal 1⟩, ⟨"appearance",false,.ordinary⟩]).toOption ==
  some [⟨.rank,1,false⟩]
#guard (english #[⟨"first",true,.ordinal 1⟩, ⟨"lady",false,.ordinary⟩]).toOption ==
  some [⟨.rank,1,false⟩]
#guard (english #[⟨"first",true,.firstInName⟩, ⟨"lady",false,.ordinary⟩]).toOption == some []
#guard (english #[⟨"first",true,.firstInName⟩, ⟨"world",false,.ordinary⟩,
  ⟨"war",false,.ordinary⟩]).toOption == some [⟨.rank,1,false⟩]
#guard (english #[⟨"first",true,.firstInName⟩, ⟨"world",false,.ordinary⟩]).toOption == none
#guard (english #[⟨"by",false,.ordinary⟩, ⟨"352",true,.ordinary⟩, ⟨",",false,.ordinary⟩]).toOption ==
  some [⟨.year,352,false⟩]
#guard (english #[⟨"at",false,.ordinary⟩, ⟨"just",false,.ordinary⟩, ⟨"20",true,.ordinary⟩,
  ⟨"minute",false,.ordinary⟩]).toOption == some [⟨.minutes,20,false⟩]
#guard (english #[⟨"between",false,.ordinary⟩, ⟨"1997",true,.ordinary⟩, ⟨"and",false,.ordinary⟩, ⟨"2001",true,.ordinary⟩]).toOption ==
  some [⟨.year,1997,false⟩, ⟨.year,2001,false⟩]
#guard (english #[⟨"for",false,.ordinary⟩, ⟨"3000",true,.ordinary⟩]).toOption == some [⟨.count,3000,false⟩]
#guard (english #[⟨"estimate",false,.ordinary⟩, ⟨"$",false,.ordinary⟩, ⟨"110",true,.ordinary⟩]).toOption ==
  some [⟨.dollar,110,true⟩]
#guard (english #[⟨"no.", false, .ordinary⟩, ⟨"2", true, .ordinary⟩]).toOption == some [⟨.rank, 2, false⟩]
#guard (english #[⟨"1st", true, .ordinary⟩, ⟨"of", false, .ordinary⟩, ⟨"october", false, .ordinary⟩]).toOption ==
  some [⟨.october, 1, false⟩]
#guard (english #[⟨"unknown", true, .ordinary⟩]).toOption == none
#guard scaled "0.001" 1000 == some 1
#guard (english #[⟨"7", true, .ordinary⟩, ⟨"percent", false, .ordinary⟩]).toOption ==
  some [⟨.percent, 7, false⟩]
#guard scaled "3.007" 100 == none
#guard scaled "3.7.1" 1000 == none
#guard scaled "103.7" 1000000 == some 103700000
#guard scaled "103.07" 1000000 == some 103070000
#guard decimal "1.50" == some (3,2)
#guard decimal "0.07" == some (7,100)
#guard (extract "бо иким тэл катими виу.").toOption == some [⟨.abovePercent,70,false⟩]
#guard (extract "бо иким ики тэл катими виу.").toOption == some [⟨.abovePercent,77,false⟩]
#guard (extract "ни кити тубил ‹Celsius›.").toOption == some [⟨.belowCelsius,2,false⟩]
#guard (extract "коти тэл кити тубил.").toOption == some [⟨.degreeFraction 1,3,false⟩]
#guard !agree [⟨.abovePercent,70,false⟩] [⟨.abovePercent,77,false⟩]
#guard !agree [⟨.abovePercent,70,false⟩] [⟨.percent,70,false⟩]
#guard !agree [⟨.belowCelsius,2,false⟩] [⟨.celsius,2,false⟩]
#guard !agree [⟨.grade, 4, false⟩] [⟨.rank, 4, false⟩]
#guard !agree [⟨.minutes, 4, true⟩] [⟨.count, 4, true⟩]
#guard (annotated "i" "Person=1").toOption == some .ordinary
#guard (annotated "iii" "NumForm=Roman").toOption == some (.ordinal 3)
#guard (annotated "first" "_").toOption == some .ordinary
#guard (annotated "first" "NumType=Ord").toOption == some (.ordinal 1)
#guard (extract "морэ катими кунэ.").toOption == some [⟨.multiples, 100, false⟩]
#guard !agree [⟨.multiples, 100, false⟩] [⟨.count, 100, false⟩]
#guard (extract "‹X› ики.").toOption == some [⟨.designation "x", 7, false⟩]
#guard !agree [⟨.designation "x", 7, false⟩] [⟨.designation "y", 7, false⟩]
#guard !agree [⟨.designation "x", 7, false⟩] [⟨.count, 7, false⟩]
#guard (english #[⟨"third",true,.ordinal 3⟩, ⟨"-",false,.ordinary⟩,
  ⟨"party",false,.ordinary⟩]).toOption == some []
#guard (english #[⟨"third",true,.ordinal 3⟩, ⟨"party",false,.ordinary⟩]).toOption ==
  some [⟨.rank, 3, false⟩]
#guard (english #[⟨"8",true,.ordinary⟩, ⟨"-",false,.ordinary⟩,
  ⟨"week",false,.ordinary⟩]).toOption == some [⟨.weeks, 8, false⟩]
#guard !agree [⟨.count, 1, false⟩] [⟨.rank, 1, false⟩]
#guard !agree [⟨.bc, 1, false⟩] [⟨.ad, 1, false⟩]
#guard !agree [⟨.years, 17, true⟩] [⟨.years, 17, false⟩]
#guard !agree [⟨.gbp, 2, false⟩, ⟨.gbp, 3, false⟩] [⟨.gbp, 3, false⟩, ⟨.gbp, 2, false⟩]
#guard !agree [] [⟨.percent, 1, false⟩]
#guard (extract "оти тэл катим. ати тэл катим.").toOption ==
  some [⟨.proportion 9,4,false⟩, ⟨.proportion 9,9,false⟩]
#guard (extract "оти тэл коти.").toOption == none
#guard !agree [⟨.proportion 9,4,false⟩] [⟨.percent,4,false⟩]
#guard !agree [⟨.proportion 9,4,false⟩] [⟨.proportion 19,4,false⟩]
#guard (english #[⟨"four",true,.ordinary⟩, ⟨"in",false,.ordinary⟩, ⟨"five",true,.ordinary⟩]).toOption ==
  some [⟨.proportion 4,4,false⟩]
#guard (english #[⟨"four",true,.ordinary⟩, ⟨"in",false,.ordinary⟩, ⟨"1979",true,.ordinary⟩]).toOption ==
  some [⟨.count,4,false⟩, ⟨.year,1979,false⟩]
#guard (english #[⟨"mid-fifty",false,.ordinary⟩]).toOption == some [⟨.midDecadeOfCentury,50,false⟩]
#guard (extract "лаку тосу си тэлак эн ит отом тумо (нуку лукун си томак)").toOption ==
  some [⟨.midDecadeOfCentury,50,false⟩]
#guard (extract "лаку тосу си тэлак эн ит отом тумо").toOption == none
#guard !agree [⟨.midDecadeOfCentury,50,false⟩] [⟨.decade,1950,false⟩]
#guard (extract "морэ катик па нэ ‹EUR›").toOption == some [⟨.euroMultiples,10000000000,false⟩]
#guard (extract "морэ катик па нэ ‹GBP›").toOption == none
#guard (extract "лэпо катими отим па нэ ‹GBP›").toOption == some [⟨.gbp,1400000000,true⟩]
#guard (extract "бо катик укими па нэ ‹EUR›").toOption == some [⟨.aboveEuro,16000000000,false⟩]
#guard !agree [⟨.euroMultiples,10000000000,false⟩] [⟨.euro,10000000000,false⟩]
#guard !agree [⟨.aboveEuro,7,false⟩] [⟨.euro,7,false⟩]
#guard !agree [⟨.june,9,false⟩] [⟨.dayIndex,9,false⟩]
#guard (extract "тэлак эн ит отом тумо (нуку лукун си томак)").toOption ==
  some [⟨.decadeOfCentury,50,false⟩]
#guard !agree [⟨.decadeOfCentury,50,false⟩] [⟨.midDecadeOfCentury,50,false⟩]
#guard (english #[⟨"ground",false,.ordinary⟩, ⟨"zero",true,.ordinary⟩]).toOption ==
  some [⟨.count,0,false⟩]
#guard (english #[⟨"ground",false,.ordinary⟩, ⟨"zero",true,.idiom⟩]).toOption == some []
#guard !agree [⟨.seriesNumber,2,false⟩] [⟨.count,2,false⟩]
#guard !agree [⟨.ageNow,31,false⟩] [⟨.years,31,false⟩]
#guard (extract "катими ‹Meter› (котими китим оки ‹Foot›)").toOption ==
  some [⟨.meter,100,false⟩, ⟨.foot,328,false⟩]
#guard !agree [⟨.foot,100,false⟩] [⟨.meter,100,false⟩]
#guard (extract "ит ото томак си топу").toOption == some [⟨.centuryBC,5,false⟩]
#guard !agree [⟨.centuryBC,5,false⟩] [⟨.bc,5,false⟩]
#guard !agree [⟨.centuryAD,5,false⟩] [⟨.century,5,false⟩]
#guard (english #[⟨"about",false,.ordinary⟩, ⟨"35",true,.ordinary⟩, ⟨"-",false,.ordinary⟩,
  ⟨"20",true,.ordinary⟩, ⟨"bc",false,.ordinary⟩]).toOption ==
  some [⟨.bc,35,true⟩, ⟨.bc,20,true⟩]
#guard (english #[⟨"20",true,.ordinary⟩, ⟨"-",false,.ordinary⟩, ⟨"35",true,.ordinary⟩,
  ⟨"bc",false,.ordinary⟩]).toOption == none
#guard (english #[⟨"nine",true,.titleNumber⟩, ⟨"news",false,.ordinary⟩]).toOption == some []
#guard (english #[⟨"nine",true,.ordinary⟩, ⟨"news",false,.ordinary⟩]).toOption == some [⟨.count,9,false⟩]
#guard (english #[⟨"six",false,.ordinary⟩, ⟨"-",false,.ordinary⟩, ⟨"member",false,.ordinary⟩]).toOption ==
  some [⟨.count,6,false⟩]
#guard (extract "вэрири си тэр ри эн коти тумо лурос ики тумо").toOption ==
  some [⟨.ageFrom,3,false⟩, ⟨.ageThrough,7,false⟩]
#guard (extract "вэрири си тэр ри эн ики тумо лурос коти тумо").toOption == none
#guard (extract "вэрири си тэр ри эн коти тумо лурос уки тум").toOption == none
#guard (extract "эн коти тумо лурос ики тумо").toOption ==
  some [⟨.years,3,false⟩, ⟨.years,7,false⟩]
#guard !agree [⟨.almostPercent,53,false⟩] [⟨.percent,53,true⟩]
#guard !agree [⟨.ageFrom,5,false⟩] [⟨.years,5,false⟩]
#guard (extract "лурос оким тэл катими").toOption == some [⟨.upToPercent,80,false⟩]
#guard !agree [⟨.upToPercent,80,false⟩] [⟨.percent,80,false⟩]
#guard !agree [⟨.upToKiloWatt,20,false⟩] [⟨.kiloWatt,20,false⟩]
#guard (extract "морэ катик тумо").toOption == some [⟨.multipleYears,1000,false⟩]
#guard (extract "морэ коти тумо").toOption == none
#guard !agree [⟨.multipleYears,1000,false⟩] [⟨.multiples,1000,false⟩]
#guard (english #[⟨"half",true,.ordinary⟩, ⟨"a",false,.ordinary⟩,
  ⟨"million",true,.ordinary⟩]).toOption == some [⟨.count,500000,false⟩]
#guard (english #[⟨"7",true,.ordinary⟩, ⟨"million",true,.ordinary⟩,
  ⟨"ton",false,.ordinary⟩]).toOption == some [⟨.ton,7000000,false⟩]
#guard (english #[⟨"date",false,.ordinary⟩, ⟨"(",false,.ordinary⟩, ⟨"1945",true,.ordinary⟩,
  ⟨")",false,.ordinary⟩]).toOption == some [⟨.year,1945,false⟩]
#guard (english #[⟨"total",false,.ordinary⟩, ⟨"(",false,.ordinary⟩, ⟨"1945",true,.ordinary⟩,
  ⟨")",false,.ordinary⟩]).toOption == some [⟨.count,1945,false⟩]
#guard (english #[⟨"rule",false,.ordinary⟩, ⟨"833",true,.ordinary⟩, ⟨"–",false,.ordinary⟩,
  ⟨"845",true,.ordinary⟩]).toOption == some [⟨.year,833,false⟩, ⟨.year,845,false⟩]

end Laiu.PudNumbers
