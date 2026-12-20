import Laiu

open Laiu
open Laiu.Phonology (sharedVowelBoundaries)

private partial def splitTableCells : List Char → Bool → Bool → List Char → List String
  | [], _, _, current => [String.ofList current.reverse]
  | '`' :: rest, inCode, inWiki, current =>
      splitTableCells rest (!inCode) inWiki ('`' :: current)
  | '[' :: '[' :: rest, false, false, current =>
      splitTableCells rest false true (['[', '['] ++ current)
  | ']' :: ']' :: rest, inCode, true, current =>
      splitTableCells rest inCode false ([']', ']'] ++ current)
  | '|' :: rest, false, false, current =>
      String.ofList current.reverse :: splitTableCells rest false false []
  | sound :: rest, inCode, inWiki, current =>
      splitTableCells rest inCode inWiki (sound :: current)

private def cells (line : String) : List String :=
  let trimmed := line.trimAscii.toString
  if !(trimmed.startsWith "|") || !(trimmed.endsWith "|") then [] else
    let segments := splitTableCells trimmed.toList false false []
    (segments.drop 1).dropLast |>.map (fun cell => cell.trimAscii.toString)

private def sectionLines (markdown heading : String) : List String :=
  ((markdown.splitOn "\n").dropWhile (fun line => line.trimAscii.toString != heading)).tail
    |>.takeWhile (!·.startsWith "#")

private def tableAfterHeader (lines : List String) (header : String) : List String :=
  lines.dropWhile (fun line => line.trimAscii.toString != header)

private def codeWord (cell : String) : Option String :=
  match cell.splitOn "`" with
  | ["", word, ""] => some word
  | _ => none

private def dictionaryRow (row : List String) : Option (String × String) := do
  let first :: second :: _ := row | none
  if let some digit := first.toNat? then
    return (← codeWord second, s!"число {digit}")
  else
    return (← codeWord first, second)

private def require (holds : Bool) (message : String) : IO Unit :=
  unless holds do throw (IO.userError message)

/-- Read the first Markdown table in a focused section and reject malformed rows. -/
private def strictTableRows (lines : List String) (columns : Nat) : IO (List (List String)) := do
  let block := (lines.dropWhile (fun line =>
    !(line.trimAscii.toString.startsWith "|") )).takeWhile (fun line =>
      !line.trimAscii.toString.isEmpty)
  let header :: divider :: data := block |
    throw (IO.userError "Не найдена полная таблица с заголовком, разделителем и строками.")
  let dividerCells := cells divider
  require ((cells header).length == columns && divider.trimAscii.toString.startsWith "|" &&
    divider.trimAscii.toString.endsWith "|" && dividerCells.length == columns &&
    dividerCells.all (fun cell => cell.toList.any (· == '-') &&
      cell.toList.all (fun sound => sound == '-' || sound == ':')))
    "Заголовок или разделитель таблицы имеет неверное число столбцов."
  let mut rows := []
  for line in data do
    let row := cells line
    let line := line.trimAscii.toString
    require (line.startsWith "|" && line.endsWith "|" && row.length == columns)
      s!"Неверная строка таблицы: {line}"
    rows := rows ++ [row]
  return rows

private def strictTableByHeader (lines : List String) (header : List String) : IO (List (List String)) := do
  let table := lines.dropWhile (fun line => cells line != header)
  strictTableRows table header.length

private def strictTableValues {α : Type} (lines : List String) (columns : Nat)
    (decode : List String → Option α) : IO (List α) := do
  let rawRows ← strictTableRows lines columns
  let mut values := []
  for row in rawRows do
    match decode row with
    | some value => values := values ++ [value]
    | none => throw (IO.userError s!"Не удалось распознать строку таблицы: {repr row}")
  return values

private def validDividerCell (cell : String) : Bool :=
  cell.toList.any (· == '-') && cell.toList.all (fun sound => sound == '-' || sound == ':')

private def tableStart (header divider : String) : Bool :=
  let header := header.trimAscii.toString
  let divider := divider.trimAscii.toString
  header.startsWith "|" && header.endsWith "|" &&
    divider.startsWith "|" && divider.endsWith "|" &&
    let columns := (cells header).length
    columns > 0 && (cells divider).length == columns && (cells divider).all validDividerCell

/-- Validate the shape of every Markdown pipe table, including tables not used by a
    specialized linguistic check. Fenced code blocks are examples, not tables. -/
private def checkMarkdownTables (vault : System.FilePath) : IO Nat := do
  let paths ← vault.walkDir fun path => do
    let spelling := path.toString
    pure !(spelling.contains "\\.git\\" || spelling.contains "/.git/" ||
      spelling.contains "\\.obsidian\\" || spelling.contains "/.obsidian/" ||
      spelling.contains "\\.lake\\" || spelling.contains "/.lake/")
  let markdown := paths.filter (fun path => path.toString.endsWith ".md")
  let mut tableCount := 0
  for path in markdown do
    let content ← IO.FS.readFile path
    let mut remaining := content.splitOn "\n"
    let mut fenced := false
    while !remaining.isEmpty do
      let line := remaining.head!
      let tail := remaining.tail
      if (line.trimAscii.toString).startsWith "```" then
        fenced := !fenced
        remaining := tail
      else if !fenced && (tail.head?).any (tableStart line) then
        let expected := (cells line).length
        let mut rows := tail.tail
        while !rows.isEmpty && !(rows.head!.trimAscii.toString.isEmpty) do
          let row := rows.head!.trimAscii.toString
          require (row.startsWith "|" && row.endsWith "|" && (cells row).length == expected)
            s!"{path}: строка таблицы содержит неверное число ячеек: {row}"
          rows := rows.tail
        tableCount := tableCount + 1
        remaining := rows
      else
        remaining := tail
  return tableCount

private def markdownTableRows (markdown : String) : IO (List (List String)) := do
  let mut remaining := markdown.splitOn "\n"
  let mut fenced := false
  let mut dataRows := []
  while !remaining.isEmpty do
    let line := remaining.head!
    let tail := remaining.tail
    if (line.trimAscii.toString).startsWith "```" then
      fenced := !fenced
      remaining := tail
    else if !fenced && (tail.head?).any (tableStart line) then
      let columns := (cells line).length
      let mut table := tail.tail
      while !table.isEmpty && !(table.head!.trimAscii.toString.isEmpty) do
        let row := table.head!.trimAscii.toString
        require (row.startsWith "|" && row.endsWith "|" && (cells row).length == columns)
          s!"Неверная строка таблицы: {row}"
        dataRows := dataRows ++ [cells row]
        table := table.tail
      remaining := table
    else
      remaining := tail
  return dataRows

/-- Two parses are equivalent only when both sides contain a successful reading. -/
private def sameSuccessfulParse {α : Type} [BEq α] (left right : Option α) : Bool :=
  left.isSome && left == right

#guard !sameSuccessfulParse (none : Option Nat) none
#guard sameSuccessfulParse (some 1) (some 1)

private def checkDictionary (markdown : String) : IO Unit := do
  let rows ← markdownTableRows markdown
  let entries ← rows.mapM fun row =>
    match dictionaryRow row with
    | some entry => pure entry
    | none => throw (IO.userError s!"Не удалось распознать строку словаря: {repr row}")
  if entries != Lexicon.entries then
    let mismatch := (List.zip entries Lexicon.entries).find? (fun (left, right) => left != right)
    throw (IO.userError s!"Лексика.md: {entries.length} строк, в Lean {Lexicon.entries.length}. Первое расхождение: {repr mismatch}")
  IO.println s!"Лексика: {entries.length} записей совпадают с Lean, включая значения."
  IO.println s!"Словарь и продуктивные формы: {Morphology.reservedForms.eraseDups.length} различных форм."
  let stock := Morphology.reservedForms.eraseDups.map Phonology.withoutSoundLength
  let peers := Std.HashSet.ofList stock
  let cries := ["кэс", "вэкта"]
  let nouns := ["савак", "тусар", "пэкат"]
  for w in cries do
    unless (Morphology.readNounForm w).isNone do
      throw (IO.userError s!"Междометие разобрано как имя: {w}")
  for w in nouns do
    unless Morphology.readNounForm w == some ⟨w, .singular⟩ &&
        Morphology.readNounForm (w ++ "ам") == some ⟨w, .plural⟩ &&
        Morphology.readAffectionateAddress [w ++ "ун"] == some w do
      throw (IO.userError s!"Не восстановлена основа: {w}")
  -- The plural deliberately segments as stem + ам. Only check uniqueness there.
  for w in cries ++ nouns ++ nouns.map Morphology.affectionateForm ++ nouns.map (· ++ "ам") do
    let heard := Phonology.withoutSoundLength w
    unless stock.count heard == 1 && (w.endsWith "ам" || !DialogueTrial.canSplit peers heard true) do
      throw (IO.userError s!"Неоднозначная форма грубой речи: {w}")

private def tokens (text : String) : List String :=
  (text.splitOn " ").filter (!·.isEmpty)

private def speechGroups (text : String) : List (List String) :=
  (text.toList.splitOnP (fun c => ['.', ',', '?', '!'].contains c)).map (tokens ∘ String.ofList)

private def spokenTokens (text : String) : List String := (speechGroups text).flatten

private def checkSpeechGroup (source : String) (words : List String) : IO Unit := do
  if let some window := Phonology.unwantedResemblance words then
    let phrase := String.intercalate " " words
    let exampleText := String.intercalate " " window
    throw (IO.userError s!"{source}: нежелательное созвучие «{exampleText}» в «{phrase}».")

private def formatBoundaries (boundaries : List (String × String)) : String :=
  String.intercalate ", " (boundaries.map fun (a, b) => s!"{a} | {b}")

#guard sharedVowelBoundaries ["а", "ки", "лэлэ", "эм"] == [("лэлэ", "эм")]
#guard (sharedVowelBoundaries ["лэлэ", "а", "ки", "эм"]).isEmpty

private def checkNumerals (markdown : String) : IO Unit := do
  let decode (row : List String) : Option (Nat × String) := do
    let [first, spelling, _] := row | none
    let number ← (first.replace " " "").toNat?
    return (number, ← codeWord spelling)
  let ordinary ← strictTableValues (sectionLines markdown "## От нуля до миллионов") 3 decode
  let large ← strictTableValues (sectionLines markdown "## Числа от десяти миллионов") 2 fun row => do
    let [first, spelling] := row | none
    let number ← (first.replace " " "").toNat?
    return (number, ← codeWord spelling)
  let rows := ordinary ++ large
  require (ordinary.length == 6 && large.length == 3) "Нужны шесть обычных и три больших примера чисел."
  for (value, spelling) in rows do
    let written := tokens spelling
    require (NumberWords.parse written == some value && NumberWords.spell value == written)
      s!"Числа.md: «{spelling}» не соответствует {value}."
  IO.println s!"Числа: {rows.length} примеров из справочника совпадают с формальной записью."

private def cyrillicLetters (text : String) : Nat :=
  (text.toLower.toList.filter (fun c => ('а' ≤ c && c ≤ 'я') || c == 'ё')).length

private def comparison (left right : Nat) : String := s!"{left} / {right}"

private def codeSpans : List String → List String
  | _ :: code :: rest => code :: codeSpans rest
  | _ => []

private def checkSoundResemblances (vault : System.FilePath) : IO Unit := do
  let known := Morphology.reservedForms.eraseDups
  for word in known do
    checkSpeechGroup "Словарь и производные" [word]
  for time in ([.implicit, .past, .present, .future] : List Syntax.Time) do
    for action in ([.take, .give] : List TransferAnswers.Action) do
      let verbal := action.word :: time.words
      checkSpeechGroup "Глагол передачи со временем" verbal
      checkSpeechGroup "Результат передачи" (verbal ++ ["ка"])
    if time != .implicit then
      for verb in Morphology.verbs do
        checkSpeechGroup "Продолжительный аспект" ([verb] ++ time.words ++ [verb])
  let mut count := 0
  for file in ← vault.readDir do
    if file.path.extension == some "md" then
      let markdown ← IO.FS.readFile file.path
      for line in markdown.splitOn "\n" do
        for exampleText in codeSpans (line.splitOn "`") do
          let groups := (speechGroups exampleText.toLower).filter (!·.isEmpty)
          if !groups.isEmpty && groups.flatten.all Phonology.hasSyllableShape then
            for group in groups do
              checkSpeechGroup file.fileName group
            count := count + 1
  require (count > 0) "Не найдены примеры для проверки созвучий."
  IO.println s!"Созвучия: проверены {known.length} слов и производных и {count} примеров в заметках."

private def checkFrameExamples (markdown : String) : IO Unit := do
  let examples := (markdown.splitOn "\n").flatMap (fun line => codeSpans (line.splitOn "`"))
  let mut framed : List (String × List String) := []
  for exampleText in examples do
    let phrase := spokenTokens exampleText
    if phrase.length > 1 && (phrase.contains "тэ" || phrase.contains "эт") then
      if phrase.contains "…" then
        require (phrase == ["тэ", "…", "эт"])
          s!"Неожиданный пропуск внутри примера рамки «{exampleText}»: оставь только точную схему `тэ … эт` или запиши полную фразу."
      else
        framed := framed ++ [(exampleText, phrase)]
  require (!framed.isEmpty) "В проверке синтаксиса не найдены фразы с рамками."
  for (sample, phrase) in framed do
    require (Frames.balances phrase) s!"Разорванная рамка тэ … эт: «{sample}»."
  IO.println s!"Рамки: {framed.length} примеров с тэ … эт имеют ожидаемые границы."

private def checkAttribution (markdown : String) : IO Unit := do
  let examples := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Откуда известна новость")
  let rows ← strictTableValues examples.tail 4 fun row => do
    let [exampleText, sourceText, stance, content] := row | none
    return (← codeWord exampleText, sourceText, stance, ← codeWord content)
  require (rows.length == 8) "Нужны все восемь примеров источника сведений."
  for (exampleText, sourceText, stance, content) in rows do
    let written := tokens (exampleText.replace "," " , ")
    let some claim := Attribution.parse written |
      throw (IO.userError s!"Не удалось разобрать сообщение «{exampleText}».")
    let expectedSource := (claim.source.map (fun person => s!"`{person.word}`")).getD "—"
    let expectedStance := match claim.stance with
      | .plain => "утверждение"
      | .possible => "возможно"
      | .impossible => "невозможно"
    require (expectedSource == sourceText && expectedStance == stance &&
        Syntax.parse (tokens content) == some claim.content)
      s!"Источник, уверенность или содержание «{exampleText}» разобраны иначе."
    let bare := Attribution.render { claim with source := none }
    let extra := if claim.source.isSome then 2 else 0
    require (Attribution.wordCount written == Attribution.wordCount bare + extra)
      s!"В «{exampleText}» источник должен занимать два слова."
    for group in speechGroups exampleText do
      checkSpeechGroup "Вложенные предложения.md" group
  IO.println s!"Источник сведений: {rows.length} примеров, проверены источник, уверенность и содержание."

private def pronunciationVariants : List Char → List (List Char)
  | [] => [[]]
  | letter :: letters =>
    let endings := pronunciationVariants letters
    (Pronunciation.phones letter).flatMap fun sound => endings.map (sound :: ·)

private def readIpa (cell : String) : Option (List Char) := do
  let '[' :: sounds := cell.toList | none
  if sounds.getLast? == some ']' then return sounds.dropLast.filter (· != '.')
  else none

private def checkPronunciation (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Варианты произношения")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [written, first, second] := row | none
    return (← codeWord written, ← readIpa first, ← readIpa second)
  require (rows.length == 4) "Нужны все четыре варианта произношения из фонологии."
  let known := Morphology.reservedForms.eraseDups
  for (written, first, second) in rows do
    require (known.contains written && first != second &&
      [first, second].all (fun sounds => Pronunciation.decode sounds == some written.toList))
      s!"Варианты произношения «{written}» не восстанавливают одно и то же слово."
  let mut count := 0
  for word in known do
    let variants := pronunciationVariants word.toList
    for variant in variants do
      require (Pronunciation.decode variant == some word.toList)
        s!"Вариант «{String.ofList variant}» меняет запись «{word}»."
    count := count + variants.length
  IO.println s!"Произношение: {count} последовательностей для {known.length} форм, примеров в справочнике — {rows.length}."

private def checkListeningExamples (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "## Проверка звучания")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [left, right, expected] := row | none
    return (← codeWord left, ← codeWord right, expected)
  require (rows.length == 18) "Нужны все восемнадцать пар для проверки звучания."
  let known := Morphology.reservedForms
  for (left, right, expected) in rows do
    let first := tokens left
    let second := tokens right
    require ((first ++ second).all known.contains) s!"Неизвестное слово в пробе «{left} / {right}»."
    let distinguishable := Phonology.withoutVowelLength (String.join first) !=
      Phonology.withoutVowelLength (String.join second)
    let actual := if distinguishable then "сохраняется" else "теряется"
    require (expected == actual) s!"Проба «{left} / {right}»: различие {actual}."
  IO.println s!"Звучание: {rows.length} пар проверены при потере долготы и границ слов."

private def dialogueParts (text : String) : List (List String) :=
  ((text.toList.splitOnP (fun sound => ['.', '?', '!'].contains sound)).map
    (spokenTokens ∘ String.ofList)).filter (!·.isEmpty)

private def dialogueReading (text : String) : Option String := do
  match dialogueParts text with
  | [words] =>
    let reading ← Restriction.parse words
    reading.scope.map Restriction.Scope.name
  | [reference, reply] =>
    if let some action := PolarityAnswers.readQuestionedAction [] reference then
      let answer ← PolarityAnswers.readAgreement (some action) reply
      if answer.thanks then
        some (if answer.answer == .confirm then "согласие с благодарностью" else "отказ с благодарностью")
      else none
    else if reply.getLast? == some "эм" then
      let context ← Dialogue.Clause.parse reference
      let question ← RepeatQuestions.parse [context] reply
      match question.time with
      | .past => some "прошлое"
      | .future => some "будущее"
      | _ => none
    else
      let context ← Dialogue.Clause.parse reference
      let answer ← AdditionReplies.recover [context] reply
      match context, answer with
      | .movement _, .movement move => some (if move.negative then "отрицание" else "утверждение")
      | .transfer former, .transfer added =>
        if former.event.actor != added.event.actor then some "новый исполнитель"
        else if former.event.recipient != added.event.recipient then some "новый получатель"
        else none
      | _, _ => none
  | _ => none

private def recognitionRows (markdown heading : String) : IO (List (String × String × String)) :=
  strictTableValues (sectionLines markdown heading) 5 fun row => do
    let [first, _, second, _, expected] := row | none
    return (← codeWord first, ← codeWord second, expected)

private def listeningRatingRows (markdown heading : String) : IO (List (String × String × String)) :=
  strictTableValues (sectionLines markdown heading) 4 fun row => do
    let [code, _, first, second] := row | none
    return (code, ← codeWord first, ← codeWord second)

private def checkDialogueListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость реплик"
  let expected := [("исполнитель", "предмет"), ("предмет", "получатель"),
    ("исполнитель", "получатель"), ("прошлое", "будущее"),
    ("новый исполнитель", "новый получатель"), ("утверждение", "отрицание"),
    ("согласие с благодарностью", "отказ с благодарностью")]
  require (readings.length == expected.length) "Недостаёт заданий разговорной пробы."
  for ((first, second, difference), (left, right)) in readings.zip expected do
    let profile := Phonology.withoutSoundLength ∘ String.join ∘ spokenTokens
    require (dialogueReading first == some left && dialogueReading second == some right &&
      difference == "сохраняется" && profile first != profile second)
      s!"Разговорная проба «{first} / {second}» меняет смысл или сливается."
  let pairs ← listeningRatingRows markdown "### Мягкость разговорных реплик"
  require (pairs.map (fun (code, _, _) => code) == ["actor", "recipient", "repeat", "offer"])
    "Для оценки нужны добавления участников, вопрос о повторе и приглашение."
  for (code, short, full) in pairs do
    let turns := if code == "offer" then fun text => (text.splitOn ",").map spokenTokens else dialogueParts
    let [context, reply] := turns short |
      throw (IO.userError s!"В «{short}» нужны контекст и ответ.")
    let [sameContext, explicit] := turns full |
      throw (IO.userError s!"В «{full}» нужны контекст и ответ.")
    let sameMeaning := if code == "repeat" then
      ((do
        let preceding ← Dialogue.Clause.parse context
        let shortQuestion ← RepeatQuestions.parse [preceding] reply
        let fullQuestion ← RepeatQuestions.parse [] explicit
        return shortQuestion == fullQuestion) : Option Bool).getD false
      else if code == "offer" then ((do
        let subject :: predicate := context | none
        let shortCondition ← Preference.parse (some ⟨subject, predicate⟩) reply
        let fullCondition ← Preference.parse none explicit
        return shortCondition == fullCondition) : Option Bool).getD false
      else ((do
        let preceding ← Dialogue.Clause.parse context
        let added ← AdditionReplies.recover [preceding] reply
        let "на" :: clause := explicit | none
        let fullClause ← Dialogue.Clause.parse clause
        return added == fullClause) : Option Bool).getD false
    require (context == sameContext && sameMeaning && reply.length < explicit.length)
      s!"В паре «{short} / {full}» изменились контекст или смысл."
  IO.println s!"Разговорная проба: {readings.length} пар на разборчивость и {pairs.length} равнозначных пар для оценки."

private def checkInvitationListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость приглашений"
  let ratings ← listeningRatingRows markdown "### Мягкость приглашений"
  let expected : List (TemporalAdverbs.Adverb × TemporalAdverbs.Adverb) :=
    [(.brieflyAt .soon, .briefly), (.brieflyAt .soon, .at .soon)]
  let walk : Dialogue.Clause := .movement ⟨.inclusive, false, .neutral, .go, .future, false, none⟩
  let question (adverb : TemporalAdverbs.Adverb) : PolarityAnswers.QuestionedAction :=
    .event walk false (some adverb)
  let sound := Phonology.withoutSoundLength ∘ String.join
  require (readings.length == expected.length && ratings.map (·.1) == ["length", "order"])
    "В пробе приглашений нужны два различия смысла и две пары звучания."
  for ((first, second, difference), (left, right)) in readings.zip expected do
    let firstWords := spokenTokens first
    let secondWords := spokenTokens second
    require (PolarityAnswers.readQuestionedAction [] firstWords == some (question left) &&
      PolarityAnswers.readQuestionedAction [] secondWords == some (question right) &&
      difference == "сохраняется" && sound firstWords != sound secondWords)
      s!"В приглашениях «{first} / {second}» меняется действие или теряется различие."
  for (code, first, second) in ratings do
    let firstWords := spokenTokens first
    let secondWords := spokenTokens second
    let some left := TemporalAdverbs.parse firstWords |
      throw (IO.userError s!"Не разбирается приглашение «{first}».")
    let some right := TemporalAdverbs.parse secondWords |
      throw (IO.userError s!"Не разбирается приглашение «{second}».")
    let reading := some (question (.brieflyAt .soon))
    let comparable := if code == "length" then
      TemporalAdverbs.render right .final == secondWords && firstWords.length + 1 == secondWords.length &&
      TemporalAdverbs.compactForSpeech right .present .final == some left
      else left == right && TemporalAdverbs.render left .final == firstWords &&
        TemporalAdverbs.render right .initial == secondWords
    require (PolarityAnswers.readQuestionedAction [] firstWords == reading &&
      PolarityAnswers.readQuestionedAction [] secondWords == reading && comparable &&
      sound firstWords != sound secondWords)
      s!"В паре «{first} / {second}» меняется смысл или условие сравнения."
    checkSpeechGroup "Проба приглашений" firstWords
    checkSpeechGroup "Проба приглашений" secondWords
  IO.println s!"Приглашения на слух: пар на разборчивость — {readings.length}, равнозначных пар для оценки — {ratings.length}."

private def checkConditionListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость условий"
  let ratings ← listeningRatingRows markdown "### Мягкость условий"
  let action (ending : List String) : Preference.Action := ⟨"а", ["ки", "на"] ++ ending⟩
  let love := action ["мил"]
  let wantNow := action ["ми", "лэ"]
  let loveNow := action ["мил", "лэ"]
  let contrasts := [(wantNow, false), (wantNow, true), (loveNow, false), (loveNow, true)]
  let sound := Phonology.withoutSoundLength ∘ String.join
  let full := Preference.full .one
  let clear := Preference.compact none .one
  require (readings.length == contrasts.length && ratings.map (·.1) == ["love", "present"])
    "Для пробы условий нужны четыре пары на разборчивость и две для оценки."
  for ((first, second, difference), (right, marked)) in readings.zip contrasts do
    let firstWords := spokenTokens first
    let secondWords := spokenTokens second
    let render := if marked then clear else full
    require (Preference.parse none firstWords == some (.one, love) &&
      Preference.parse none secondWords == some (.one, right) &&
      firstWords == render love && secondWords == render right &&
      marked == (sound firstWords != sound secondWords) &&
      difference == (if marked then "сохраняется" else "теряется"))
      s!"В пробе условий «{first} / {second}» изменились заданные действия или звуковое различие."
    checkSpeechGroup "Проба условий" firstWords
    checkSpeechGroup "Проба условий" secondWords
  for ((_, first, second), wanted) in ratings.zip [love, loveNow] do
    let firstWords := spokenTokens first
    let secondWords := spokenTokens second
    require (firstWords == full wanted && secondWords == clear wanted &&
      Preference.parse none firstWords == some (.one, wanted) &&
      Preference.parse none secondWords == some (.one, wanted))
      s!"В пробе условий «{first} / {second}» нужны две формы с одним смыслом."
  IO.println s!"Проба условий: пар на разборчивость — {readings.length}, равнозначных пар для оценки — {ratings.length}."

private def checkModalTimeListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость времени в условиях"
  let ratings ← listeningRatingRows markdown "### Мягкость условий со временем"
  let firstNow : Preference.Action := ⟨"а", ["ву", "лэ", "на", "нум", "лу"]⟩
  let secondNow : Preference.Action := ⟨"а", ["ву", "лу", "на", "нум", "лэ"]⟩
  let nested : Preference.Action := ⟨"а", ["ки", "на", "тэ", "но", "эу", "мил", "лэ", "эт"]⟩
  let explicit := Preference.compact none .one
  let canonical := Preference.compactAt .present none .one
  let parse := Preference.parseAt .present none
  let meaning (wanted : Preference.Action) :=
    some (Directives.Addressee.one, Preference.normalizeTime .present .one wanted)
  let asReply (words : List String) : List String := "ла" :: words
  let profile := Phonology.withoutSoundLength ∘ String.join
  require (readings.length == 2 && ratings.map (·.1) == ["first", "second", "nested"])
    "Для пробы времени нужны две пары на разборчивость и три пары для оценки."
  for ((first, second, difference), render) in readings.zip [explicit, canonical] do
    let firstWords := render firstNow
    let secondWords := render secondNow
    let firstMeaning := meaning firstNow
    let secondMeaning := meaning secondNow
    require (spokenTokens first == asReply firstWords && spokenTokens second == asReply secondWords &&
      parse firstWords == firstMeaning && parse secondWords == secondMeaning && firstMeaning != secondMeaning &&
      difference == "сохраняется" && profile firstWords != profile secondWords)
      s!"В «{first} / {second}» должен различаться порядок действий во времени."
  for ((code, first, second), wanted) in ratings.zip [firstNow, secondNow, nested] do
    let full := explicit wanted
    let shorter := full.erase "лэ"
    let sameMeaning := meaning wanted
    let chosen := if code == "nested" then full else shorter
    let triples := Preference.repeatedFrameTriples
    require (spokenTokens first == asReply full && spokenTokens second == asReply shorter &&
      full.length == shorter.length + 1 && parse full == sameMeaning && parse shorter == sameMeaning &&
      canonical wanted == chosen && profile full != profile shorter &&
      triples shorter == triples full + (if code == "nested" then 1 else 0))
      s!"В «{first} / {second}» должны сохраняться действия, время и условие сравнения."
    for words in [full, shorter] do
      checkSpeechGroup "Проба времени в условиях" words
  IO.println "Время в условиях на слух: 2 пары на разборчивость, 3 пары с одним смыслом."

private def checkGroupTimeListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость общего времени"
  let ratings ← listeningRatingRows markdown "### Мягкость общего времени"
  let action (rest : String) : Preference.Action := ⟨"а", spokenTokens rest⟩
  let choice := action "ки на тэ ву эу нум ил эт лу"
  let series := action "ки на ву лу на нум лу ил на но лу на роки лу"
  let continuing := action "роки на пи пи ар"
  let laterWalk := action "ки лу на тэ ву эу нум ил эт"
  let earlierReturn := action "ки на тэ ву на нум ил на но на роки лэ эт лу"
  let read (phrase : String) : Option (Directives.Addressee × Preference.Action) := do
    let "ла" :: words := spokenTokens phrase | none
    Preference.parseAt .present none words
  let signature := Phonology.withoutSoundLength ∘ String.join ∘ spokenTokens
  require (readings.length == 2 && ratings.map (·.1) == ["choice", "series", "continuing"])
    "Для пробы общего времени нужны две пары на разборчивость и три пары для оценки."
  for ((first, second, difference), (left, right)) in readings.zip [(choice, laterWalk), (series, earlierReturn)] do
    require (read first == some (.one, left) && read second == some (.one, right) && left != right &&
      difference == "сохраняется" && signature first != signature second)
      s!"В «{first} / {second}» должен различаться выбор времени."
  for ((_, full, shorter), wanted) in ratings.zip [choice, series, continuing] do
    let first := spokenTokens full
    let second := spokenTokens shorter
    require (read full == some (.one, wanted) && read shorter == some (.one, wanted) &&
      "ла" :: Preference.compactAt .present none .one wanted == second &&
      second.length < first.length && signature full != signature shorter)
      s!"В «{full} / {shorter}» нужны длинная и короткая формы с одним смыслом."
  for words in ((readings.flatMap fun (first, second, _) => [first, second]) ++
      (ratings.flatMap fun (_, full, shorter) => [full, shorter])).eraseDups do
    checkSpeechGroup "Проба общего времени" (spokenTokens words)
  IO.println "Общее время на слух: 2 пары на разборчивость, 3 пары с одним смыслом."

private def checkQuantifierListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость кванторов"
  let ratings ← listeningRatingRows markdown "### Мягкость кванторов"
  let all := Quantifiers.Argument.quantified (.participation .all) "ир" false
  let tree := Quantifiers.Argument.named "ти"
  let house := Quantifiers.Argument.named "там"
  let see : Voice.Predicate := ⟨.see, false, .neutral, .implicit, false, none⟩
  let build := { see with verb := .build }
  let sight : Quantifiers.Clause := ⟨false, all, tree, see, false⟩
  let common : Quantifiers.Clause := { sight with patient := .quantified .some "там" false }
  let building : Quantifiers.Clause := ⟨false, all, house, build, true⟩
  let expected := [
    ({ sight with agent := .quantified (.participation .all) "ир" true },
      { sight with predicate.negative := true }),
    (common, { common with passive := true }),
    (building, { building with agent := .quantified (.participation .each) "ир" false, jointly := false })]
  let phrases := (readings.flatMap fun (first, second, _) => [first, second]) ++
    (ratings.flatMap fun (_, full, shorter) => [full, shorter])
  let profile := Phonology.withoutSoundLength ∘ String.join ∘ spokenTokens
  let read := Quantifiers.parse ∘ spokenTokens
  require (readings.length == expected.length && ratings.map (·.1) == ["negative", "voice", "answer"] &&
    (phrases.map profile).eraseDups.length == 12)
    "Для пробы кванторов нужны двенадцать различимых записей."
  for ((first, second, difference), (left, right)) in readings.zip expected do
    require (read first == some left && read second == some right &&
      difference == "сохраняется" && profile first != profile second)
      s!"Пара «{first} / {second}» должна различать отрицание, область квантора или совместность."
  for (code, full, shorter) in ratings do
    let before := spokenTokens full
    let after := spokenTokens shorter
    require (after.length < before.length) s!"«{shorter}» должно быть короче полной записи."
    if code == "answer" then
      let [question, answer, stated] := (speechGroups full).filter (!·.isEmpty) |
        throw (IO.userError "В полной записи нужны вопрос, отказ и развёрнутый ответ.")
      let [questionAgain, shortAnswer] := (speechGroups shorter).filter (!·.isEmpty) |
        throw (IO.userError "В краткой записи нужны вопрос и отказ.")
      let active := PolarityAnswers.readQuestionedAction [] question
      let some agreement := PolarityAnswers.readAgreement active answer |
        throw (IO.userError "Ответ на вопрос о дереве должен разбираться.")
      let expanded := (ConditionalReplies.anchor agreement).map Preference.Action.words
      require (question == questionAgain && answer == ["ли"] && shortAnswer == answer && expanded == some stated)
        "Обе записи должны передавать отказ в одном контексте."
    else
      let some source := read full | throw (IO.userError s!"Не разобрана фраза «{full}».")
      let selected := if code == "voice" then source.renderPreferredVoice else source.renderForSpeech
      let expected := if code == "voice" then
          { source with passive := false, agent := .quantified .none "ир" false, predicate.negative := false }
        else { source with patient := .quantified .none "ти" false, predicate.negative := false }
      require (selected == after && read shorter == some expected && source.passive == (code == "voice") &&
        Voice.junctionCount after ≤ Voice.junctionCount before)
        s!"Сокращение в «{shorter}» меняет смысл, порядок областей действия или добавляет стык."
  for phrase in phrases do
    for words in speechGroups phrase do
      checkSpeechGroup "Проба кванторов" words
  IO.println "Кванторы на слух: 3 пары на разборчивость, 3 пары с одним смыслом, 12 реплик для записи."

private def checkAddressSpeech (markdown : String) : IO Unit := do
  let rows ← strictTableValues (sectionLines markdown "### Когда пауза исчезает") 5 fun row => do
    let [sound, a, b, first, second] := row | none
    return (← codeWord sound, ← codeWord a, ← codeWord b, ← codeWord first, ← codeWord second)
  let sounds := Lexicon.vowels ++ Phonology.consonants
  let collidingRows := sounds.flatMap fun c =>
    let onset := String.singleton c
    (AddressSpeech.collisions onset).map fun (a, b) =>
      (onset, a, b, Morphology.affectionateForm a, Morphology.affectionateForm b)
  require (sounds.length == 15 && Morphology.nouns.length == 33 &&
      AddressSpeech.pairs.length == Morphology.nouns.length * (Morphology.nouns.length - 1) / 2 &&
      AddressSpeech.pairs.eraseDups.length == AddressSpeech.pairs.length &&
      (AddressSpeech.collisions "").isEmpty && rows == collidingRows)
    "Пересмотри все стыки обращения с началом продолжения."
  for short in [true, false] do
    let newPairs := (AddressSpeech.conflicts short "").filter fun (x, y) =>
      ["бэ", "мон"].contains x || ["бэ", "мон"].contains y
    require (newPairs == [("бэ", "пэ")])
      "Проверь выпадение начального согласного в бэлун и пэлун."
  let risk ← strictTableValues (sectionLines markdown "### Если выпал звук") 3 fun row => do
    let [message, short, long] := row | none
    let tail ← if message == "Без продолжения" then some "" else codeWord message
    return (tail, ← short.toNat?, ← long.toNat?)
  require (risk.map (·.1) == ["", "мо но", "и мил а", "ила мо ки"])
    "Проверь список фраз с выпадением звука."
  for (message, short, long) in risk do
    let tail := String.join (tokens message)
    for affectionate in [true, false] do
      let marked := ["савак", "тусар", "пэкат"]
      let rivals := (AddressSpeech.conflicts affectionate tail).filter fun (x,y) =>
        marked.contains x || marked.contains y
      require rivals.isEmpty s!"Грубое обращение при потере звука: {rivals}"
    require ((AddressSpeech.conflicts true tail).length == short &&
      (AddressSpeech.conflicts false tail).length == long)
      s!"Изменилось число пересечений перед «{message}»."
  require (AddressSpeech.candidates true "" "илун" == ["ти", "ил", "или", "лиил"] &&
      AddressSpeech.candidates true "имила" "тиунимила" == ["ти", "тив"] &&
      AddressSpeech.candidates true "моно" "нулунмоно" == ["ну"] &&
      AddressSpeech.candidates true "моно" "вимунмоно" == ["вим"])
    "Проверь восстановление прозвища по списку всех возможных основ."
  IO.println s!"Обращения: {collidingRows.length} совпадений с мэли, проверено {risk.length} условий выпадения звука."

/-- Compare the two spoken scenes through their readings. The question and
    its answer stay separate so that a negative answer cannot negate the echo. -/
private def warmReading (text : String) : Option (List (List String)) := do
  let first : EmotionalReplies.Turn := ⟨7, 9, 1⟩
  let now : EmotionalReplies.Turn := ⟨9, 7, 1⟩
  match dialogueParts text with
  | [source, reply] =>
    let history := [(first, source)]
    if reply.head? == some "на" then
      let .emotion target ← YesNoQuestions.readPredicate reply.tail <|>
        TurnReplies.recover [source] reply | none
      let short := AdditionReplies.short .actor target.subject
      let full ← WarmTurns.also history now short
      if reply != short && reply != full then none
      return [source, full]
    let ["эмас","а",verb] := source | none
    let short := if reply.take 2 == ["и",verb] then reply.drop 2 else reply
    let full ← WarmTurns.objectReply history now short
    if reply != short && reply != full then none
    return [source, full]
  | [source, answer, follow] =>
    let read ← WarmTurns.askBack [(first,source)] now answer WarmTurns.prompt
    if follow != WarmTurns.prompt &&
        YesNoQuestions.parseAddressed (some .one) follow != some read.follow then none
    return [source, read.answer, read.follow.render]
  | _ => none

/-- A common first turn and the respondent's own nickname. Expand only
    the trial form. Require one existing parse for the resulting reply. -/
private def hearEcho (text : String) : Option (List String × Echo.Line) := do
  let [source,reply,""] := text.splitOn "." | none
  let first := tokens source
  let line : Echo.Line ← match reply.trimAscii.toString.splitOn ", " with
    | [body] => some ⟨none,tokens body⟩
    | [nick,body] => some ⟨some nick,tokens body⟩
    | _ => none
  let history : Echo.History := [(⟨1,2,0⟩,⟨none,first⟩)]
  let target ← if line.body.head? == some "на" then
      Echo.expand history ⟨2,1,0⟩ line else some line
  if !target.valid || (YesNoQuestions.readPredicate first).isNone ||
      (YesNoQuestions.readPredicate target.body).isNone then none
  return (first,target)

open ContactPermission in
private def hearComfort (text : String) : Option (Prompt × Echo.Line × Echo.Line) := do
  let [source,reply] := text.splitOn "? " | none
  let [body,""] := reply.splitOn "." | none
  let q ← readPrompt (tokens source)
  let response : Echo.Line ← match body.splitOn ", " with
    | [ws] => some ⟨none,tokens ws⟩
    | [x,y] =>
      if (Morphology.readAffectionateAddress [x]).isSome then some ⟨some x,tokens y⟩
      else if courtesy [y] then some ⟨none,tokens x ++ [y]⟩
      else none
    | _ => none
  let past := [(EmotionalReplies.Turn.mk 1 2 0,q.words)]
  let now : EmotionalReplies.Turn := ⟨2,1,0⟩
  let target := (expand past now response).getD response
  if identify past now target != some q then none
  return (q,response,target)

/-- A middle dot directs the speaker to pause. It never enters the grammar.
    Keep separate sound groups at the pause even if duration is lost. -/
private def hearLocation (s : String) : IO (ObjectLocations.Fact × List String) := do
  let groups := ((s.dropEnd 1).toString.splitOn " · ").map (·.splitOn " ")
  require (s.endsWith "." && (groups.length == 1 ||
    (groups.length == 2 && groups.head? == some ["со","ри"]))) s!"Неожиданная пауза в «{s}»."
  let some fact := ObjectLocations.interpret ObjectLocations.canonical
    [["эмбо","со","ри"]] groups.flatten | throw (IO.userError s!"Неподдерживаемый ответ «{s}».")
  require (fact.topic.subject == "со" && fact.topic.time.resolved == .present)
    s!"Изменился предмет или время в «{s}»."
  return (fact, groups.map ObjectLocations.heard)

private def checkLocationListening (markdown : String) : IO Unit := do
  let intro ← strictTableValues (sectionLines markdown "### Знакомство с местом") 2 fun row => do
    let [phrase,_] := row | none
    codeWord phrase
  let readings ← recognitionRows markdown "### Разборчивость ответов о месте"
  let ratings ← listeningRatingRows markdown "### Милота ответов о месте"
  let tested := readings.flatMap fun (a,b,_) => [a,b]
  require (intro.length == 6 && readings.length == 6 && ratings.length == 8 &&
    (intro ++ tested).eraseDups.length == 18) "Раздели знакомство с домом и проверку места."
  let mut practice := []
  for text in intro do
    let (f, sound) ← hearLocation text
    require (f.landmark == "там") "При знакомстве нужен другой ориентир."
    practice := sound :: practice
  let mut merged := 0
  for ((a,b,label),i) in readings.zipIdx do
    let (x,s) ← hearLocation a
    let (y,t) ← hearLocation b
    let target : ObjectLocations.Position × ObjectLocations.Position × String :=
      if i < 4 then (.inside,.below,"ил") else (.onTop,.above,"са")
    let shape := fun (f : ObjectLocations.Fact) =>
      let base := {f with topic.time := .implicit}
      let words := match i with
        | 1 | 5 => base.short
        | 2 => base.explicitTime.full
        | 3 => [base.topic.subject,"ри","·"] ++ base.marked
        | _ => base.full
      String.intercalate " " words ++ "."
    require ((x.position,y.position,x.landmark) == target && a == shape x && b == shape y)
      s!"Проверь место, время и форму ответа в паре {i+1}."
    let expected := if s == t then "теряется" else "сохраняется"
    require (x.landmark == y.landmark && x.position != y.position && label == expected &&
      !practice.contains s && !practice.contains t) s!"Неверный контраст «{a} / {b}»."
    if s == t then merged := merged + 1
  require (merged == 1) "Проверь потерю различия в полных ответах о воде."
  for (code,a,b) in ratings do
    let (x,s) ← hearLocation a
    let (y,t) ← hearLocation b
    require (tested.contains a && tested.contains b && s != t && x.meaning == y.meaning)
      s!"Сопоставление разных мест или одинакового звучания в {code}."
  IO.println "Ответы о месте: 6 примеров для знакомства, 6 контрастов, 8 пар оценки."

private def hearDesire (s : String) : IO (Modality.Formula × QuestionSpeech.Sound) := do
  let groups := ((s.dropEnd 1).toString.splitOn " · ").map (·.splitOn " ")
  require (s.endsWith "?" && (groups.length == 1 || (groups.length == 2 &&
    [["ми","би"],["ми","бис"]].contains groups[0]!))) s!"Проверь паузу в «{s}»."
  let ws := groups.flatten
  let some c := DesireSpeech.readDesire ws | throw (IO.userError s!"Не разобран вопрос «{s}».")
  require (YesNoQuestions.parse ("а" :: ws) == some ⟨.modal c,.neutral⟩ &&
    (Phonology.unwantedResemblance ws).isNone) s!"Проверь адресата или звучание «{s}»."
  return (c.formula, QuestionSpeech.sound ws (groups[1]?.getD []).length)

private def checkDesireListening (markdown : String) : IO Unit := do
  let intro ← strictTableValues (sectionLines markdown "### Знакомство с голосом") 2 fun row => do
    let [phrase,_] := row | none
    codeWord phrase
  let readings ← recognitionRows markdown "### Разборчивость вопросов о голосе"
  let ratings ← listeningRatingRows markdown "### Милота вопросов о голосе"
  let tested := readings.flatMap fun (a,b,_) => [a,b]
  require (intro.length == 6 && readings.length == 6 && ratings.length == 8 &&
    (intro ++ tested).eraseDups.length == 18) "Раздели знакомство с голосом и проверку глагола."
  let mut practice := []
  for text in intro do
    if text.endsWith "?" then
      let (_,sound) ← hearDesire text
      practice := sound :: practice
    else
      require (text.endsWith "." &&
        (Morphology.readNounPhrase ((text.dropEnd 1).toString.splitOn " ")).isSome) text
  for ((a,b,label),i) in readings.zipIdx do
    let (x,s) ← hearDesire a
    let (y,t) ← hearDesire b
    let shape := fun verb =>
      let obj := [if i < 4 then "сим" else "мэли","мон"]
      let body := match i with
        | 1 => verb :: "·" :: obj
        | 2 | 5 => verb :: Voice.patientMarker :: obj
        | 3 => ["тэ",verb] ++ obj ++ ["эт"]
        | _ => verb :: obj
      String.intercalate " " (DesireSpeech.question body) ++ "?"
    require (a == shape "би" && b == shape "бис" && x != y &&
      !practice.contains s && !practice.contains t &&
      label == (if s == t then "теряется" else "сохраняется"))
      s!"Проверь различение глаголов в паре {i+1}."
  for (code,a,b) in ratings do
    let (x,s) ← hearDesire a
    let (y,t) ← hearDesire b
    require (tested.contains a && tested.contains b && s != t && x == y)
      s!"Нельзя сравнить варианты в паре {code}."
  IO.println "Вопросы о голосе: 6 примеров для знакомства, 6 контрастов, 8 пар оценки."

open ModalReplies in
private def checkWaterListening (markdown : String) : IO Unit := do
  let intro ← strictTableValues (sectionLines markdown "### Знакомство с ответами о прогулке") 2 fun row => do
    let [phrase,meaning] := row | none
    return (← codeWord phrase,meaning)
  let readings ← recognitionRows markdown "### Разборчивость ответов о воде"
  let ratings ← listeningRatingRows markdown "### Милота ответов о воде"
  let tested := readings.flatMap fun (a,b,_) => [a,b]
  let profile := ModalSpeech.profile ∘ spokenTokens
  let all := intro.map Prod.fst ++ tested
  require (intro.length == 6 && readings.length == 8 && ratings.length == 8 &&
    (all.map profile).eraseDups.length == 22 &&
    all.all (fun s => (Phonology.unwantedResemblance (spokenTokens s)).isNone))
    "Проверь отдельные примеры и различимость сценок про воду."
  let old : EmotionalReplies.Turn := ⟨7,8,2⟩
  let now : EmotionalReplies.Turn := ⟨8,7,2⟩
  let scene := fun (obj : String) (neg before wants short : Bool) => do
    let positive := ["ми",obj,"эм"]
    let negative := "ли" :: positive
    let q := if neg then negative else positive
    let body := if wants then ["и","ми",obj] else ["и","ли","ми",obj]
    let full := Thanks.line before body
    let some brief := Thanks.shorten [(old,[q])] now false full
      | throw (IO.userError s!"Не получается сократить {full} после {q}.")
    let cost := fun (ws : List String) => (ws.map Phonology.syllableCount).sum
    require (Thanks.restore [(old,q)] now false brief == some full &&
      (Thanks.shorten [(old,[positive,negative])] now false full).isNone &&
      cost q == 3 + neg.toNat && cost brief.flatten == 3 &&
      cost full.flatten == (if wants then 5 else 6))
      s!"Потеря смысла или ошибка длины в {q} / {brief}."
    let parts := if short then brief else full
    return String.intercalate " " q ++ "? " ++ String.intercalate ", " (parts.map (String.intercalate " ")) ++ "."
  for ((text,meaning),i) in intro.zipIdx do
    let wants := [0,3,4].contains i
    let expected ← scene "ки" ([2,3,5].contains i) (i % 2 == 0) wants (i < 4)
    require (text == expected && meaning == (if wants then "Хочет пойти." else "Не хочет идти.")) text
  for ((a,b,label),i) in readings.zipIdx do
    let utterance := scene "ил" (i % 4 ≥ 2) (i < 4)
    let yes ← utterance true (i % 2 == 1)
    let no ← utterance false (i % 2 == 1)
    require (a == yes && b == no && label == "сохраняется") s!"Проверь намерение в {a} / {b}."
  for ((code,a,b),i) in ratings.zipIdx do
    let utterance := scene "ил" (i % 4 ≥ 2) (i < 4) (i % 2 == 0)
    let full ← utterance false
    let short ← utterance true
    require (a == full && b == short) s!"В паре {code} поменялся смысл или порядок."
  IO.println "Вода: 6 примеров про прогулку, 16 сценок, 8 пар оценки."

private def checkComfortListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость ответов на просьбу"
  let ratings ← listeningRatingRows markdown "### Милота ответов на просьбу"
  let profile := Phonology.withoutSoundLength ∘ String.join ∘ spokenTokens
  let recordings := readings.flatMap fun (a,b,_) => [a,b]
  require (readings.length == 6 && (recordings.map profile).eraseDups.length == 12 &&
    ratings.map (·.1) == ["heartyes","heartno","thanksyes","thanksno"])
    "Проверь состав пробы с объятием."
  for ((a,b,label),i) in readings.zipIdx do
    let some (q,l,x) := hearComfort a | throw (IO.userError a)
    let some (r,m,y) := hearComfort b | throw (IO.userError b)
    let different := if i < 4 then q == r && l.address == m.address &&
        (ContactPermission.variants q .confirm).contains l.body &&
        (ContactPermission.variants r .deny).contains m.body &&
        ContactPermission.safe q .confirm l.body == (i % 2 == 0) &&
        ContactPermission.safe r .deny m.body == (i % 2 == 0)
      else l == m && (if i == 4 then q.claim.verb == .hug && r.claim.verb == .help
        else q.claim.outer && !q.claim.inner && !r.claim.outer && r.claim.inner)
    require (different && x != y && label == "сохраняется" && profile a != profile b)
      s!"Проверь различие в сценках {a} / {b}."
  for (code,a,b) in ratings do
    let some (q,l,x) := hearComfort a | throw (IO.userError a)
    let some (r,m,y) := hearComfort b | throw (IO.userError b)
    require (q == r && l == x && x == y && recordings.contains a && recordings.contains b &&
      ContactPermission.compact [(⟨1,2,0⟩,q.words)] ⟨2,1,0⟩ l == some m &&
      WarmTurns.beats (spokenTokens b) < WarmTurns.beats (spokenTokens a))
      s!"Изменился смысл или обращение в паре {code}."
  IO.println "Просьба о разрешении: 12 сценок для двух темпов, 6 различий и 4 сокращения."

private def checkEchoListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость ответов на признание"
  let ratings ← listeningRatingRows markdown "### Милота ответов на признание"
  let profile := Phonology.withoutSoundLength ∘ String.join ∘ spokenTokens
  let recordings := (readings.flatMap fun (a,b,_) => [a,b]).eraseDups
  require (readings.length == 8 && recordings.length == 13 &&
    (recordings.map profile).eraseDups.length == 13 &&
    ratings.map (·.1) == ["love","miss","trust","moon","heart"])
    "Проверь состав пробы «Ответ на признание»."
  for (a,b,label) in readings do
    let some (q,x) := hearEcho a | throw (IO.userError s!"Не разобрана сценка {a}")
    let some (r,y) := hearEcho b | throw (IO.userError s!"Не разобрана сценка {b}")
    require (q == r && x != y && label == "сохраняется" && profile a != profile b)
      s!"Проверь различие ответов {a} / {b}."
  for (code,a,b) in ratings do
    let some (q,x) := hearEcho a | throw (IO.userError s!"Не разобрана полная сценка {a}")
    let some (r,y) := hearEcho b | throw (IO.userError s!"Не разобрана короткая сценка {b}")
    let some short := Echo.compact [(⟨1,2,0⟩,⟨none,q⟩)] ⟨2,1,0⟩ x
      | throw (IO.userError s!"Нет допустимого сокращения {a}")
    let render := fun line : Echo.Line =>
      String.intercalate " " q ++ ". " ++ (line.address.map (· ++ ", ")).getD "" ++
        String.intercalate " " line.body ++ "."
    require (q == r && x == y && a == render x && b == render short &&
      recordings.contains a && recordings.contains b &&
      WarmTurns.beats (spokenTokens b) < WarmTurns.beats (spokenTokens a))
      s!"Изменились адресат, время, обращение или длина пары {code}."
  IO.println "Ответ на признание: 13 записей для двух темпов, 8 различий и 5 сокращений."

private def checkWarmListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Разборчивость тёплых ответов"
  let ratings ← listeningRatingRows markdown "### Милота тёплых ответов"
  let profile := Phonology.withoutSoundLength ∘ String.join ∘ spokenTokens
  let beats := fun s => WarmTurns.beats (spokenTokens s)
  let phrases := readings.flatMap (fun (a,b,_) => [a,b]) ++ ratings.flatMap (fun (_,a,b) => [a,b])
  require (readings.length == 5 && ratings.map (·.1) == ["fear","garden","home","return","hug"] &&
    phrases.eraseDups.length == 16 && (phrases.map profile).eraseDups.length == 16)
    "В пробе «Мне тоже» нужны 16 разных речевых цепочек."
  for (a,b,label) in readings do
    let some x := warmReading a | throw (IO.userError s!"Не разобрана сценка {a}")
    let some y := warmReading b | throw (IO.userError s!"Не разобрана сценка {b}")
    require (x != y && label == "сохраняется" && profile a != profile b)
      s!"Проверь различие смыслов и звучания «{a} / {b}»."
  for (code,a,b) in ratings do
    if code == "hug" then
      require (spokenTokens a == ["мо","лум","и"] && spokenTokens b == ["мо","вэл","и"] &&
        beats a == beats b) "В просьбе сравниваются два пробных корня одной длины."
      continue
    let some x := warmReading a | throw (IO.userError s!"Не разобрана полная сценка {a}")
    let some y := warmReading b | throw (IO.userError s!"Не разобрана короткая сценка {b}")
    require (x == y && beats b < beats a) s!"Изменился смысл или длина пары {code}."
  IO.println "Мне тоже: 5 пар на слух, 4 сокращения и 1 пара корней."

private def checkAffectionListening (markdown : String) : IO Unit := do
  let readings ← recognitionRows markdown "### Распознавание ласковых обращений после знакомства"
  let ratings ← listeningRatingRows markdown "### Милота ласковых обращений"
  let expected := [
    ("ну", "вим", ["мо", "но"]),
    ("ар", "ари", ["ила", "мо", "ки"]),
    ("ти", "тив", ["и", "мил", "а"]),
    ("пэ", "ну", ["мо", "но"])]
  let paired := [("ну", ["мо", "но"]), ("вим", ["мо", "но"]),
    ("ари", ["ила", "мо", "ки"]), ("пэ", ["мо", "но"])]
  let variants := ["нулан", "нумун"]
  let groups := fun text => (speechGroups text).filter (!·.isEmpty)
  let read := fun text => do
    let [address, message] := groups text | none
    return (← Morphology.readAffectionateAddress address, message)
  let profile := Phonology.withoutSoundLength ∘ String.join ∘ spokenTokens
  let syllables := fun text => ((spokenTokens text).map Phonology.syllableCount).sum
  let phrases := (readings.flatMap fun (first, second, _) => [first, second]) ++
    (ratings.flatMap fun (_, full, shorter) => [full, shorter])
  require (readings.length == expected.length &&
      ratings.map (·.1) == ["moon", "heart", "star", "eye", "vowel", "link"] &&
      (phrases.map profile).eraseDups.length == 13)
    "Для пробы ласковых обращений нужны тринадцать различимых записей."
  for ((first, second, difference), (left, right, message)) in readings.zip expected do
    require (read first == some (left, message) && read second == some (right, message) &&
      difference == "сохраняется" && profile first != profile second)
      s!"Пара «{first} / {second}» должна различать только прозвище."
  for ((_, full, shorter), (noun, message)) in ratings.zip paired do
    require (groups full == [["мэли", noun], message] && read shorter == some (noun, message) &&
      syllables shorter + 1 == syllables full)
      s!"В «{full} / {shorter}» нужны полное и короткое обращения с одним смыслом."
  for ((_, first, second), variant) in (ratings.drop paired.length).zip variants do
    require (read first == some ("ну", ["мо", "но"]) && groups second == [[variant], ["мо", "но"]] &&
      syllables first == syllables second && !Morphology.reservedForms.contains variant)
      s!"В «{first} / {second}» должно меняться только проверяемое окончание."
  for phrase in phrases.eraseDups do
    for words in groups phrase do
      checkSpeechGroup "Проба ласковых обращений" words
  IO.println "Ласковые обращения на слух: 4 пары на разборчивость, 6 пар звучания, 13 реплик для записи."

private def checkSoundRatings (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line => line.trimAscii.toString != "### Оценка звучания")
  let rows ← strictTableValues sectionLines.tail 4 fun row => do
    let [code, _, first, second] := row | none
    return (code, ← codeWord first, ← codeWord second)
  require (rows.map (fun (code, _, _) => code) == ["order", "voice", "object", "invitation"])
    "Нужны четыре пары для оценки звучания."
  for (code, first, second) in rows do
    let before := spokenTokens first
    let after := spokenTokens second
    require (before != after && (before ++ after).all Morphology.reservedForms.contains)
      s!"Фразы для оценки должны различаться и использовать слова Laiu: «{first} / {second}»."
    let valid := match code with
      | "order" =>
        let received := TemporalAdverbs.parse before
        received.isSome && received == TemporalAdverbs.parse after
      | "voice" =>
        match Voice.parse before, Voice.parse after with
        | some (.active agent patient predicate), some passive =>
          passive == (Voice.Clause.active agent patient predicate).toPassive
        | _, _ => false
      | "object" =>
        let received := Voice.parse before
        received.isSome && received == Voice.parse after &&
          !before.contains Voice.patientMarker && after.contains Voice.patientMarker
      | "invitation" =>
        match Directives.parse none before, Directives.parse none after with
        | some base, some inclusive =>
          base.person == .we && inclusive == { base with person := .inclusive }
        | _, _ => false
      | _ => false
    require valid s!"Фразы для оценки «{first} / {second}» не соответствуют коду «{code}»."
  IO.println s!"Звучание: {rows.length} пары для оценки сверены с грамматическими моделями."

private def checkSpatialAnswers (markdown : String) : IO Unit := do
  let rows (heading : String) := strictTableValues (sectionLines markdown heading) 3 fun row => do
    let [question, full, short] := row | none
    return (← codeWord question, ← codeWord full, ← codeWord short)
  let direct ← rows "### Краткие ответы о месте"
  require (direct.length == 4) "Нужны четыре примера краткого ответа о месте."
  for (question, full, short) in direct do
    let context := SpatialAnswers.readQuestion (spokenTokens question)
    let fullWords := tokens full
    let shortWords := tokens short
    require (SpatialAnswers.recover context shortWords == some fullWords)
      s!"Ответ «{short}» на «{question}» не даёт полной реплики «{full}»."
    require (SpatialAnswers.compact context fullWords == shortWords && shortWords.length == 1)
      s!"Сокращение «{full}» до «{short}» не подтверждено."
  let several ← rows "### Если открыты два вопроса о месте"
  require (several.map (fun (_, _, reply) => (tokens reply).length) == [2, 5, 1])
    "В примерах конкурирующих вопросов нужны ответ с предлогом, полная реплика и одно слово."
  for (questions, full, reply) in several do
    let contexts := (speechGroups questions).filterMap (fun words => SpatialAnswers.readQuestion words (some .one))
    require (contexts.length == 2 && SpatialAnswers.compactFrom contexts (tokens full) == tokens reply)
      s!"Ответ «{reply}» на «{questions}» не соответствует разбору «{full}»."
  IO.println s!"Ответы о месте: {direct.length} однозначных примера, {several.length} примера с двумя вопросами."

private def checkSpatialReplyProfiles : IO Unit := do
  let relations : List (String × Syntax.Relation) := [("эмбо", .location), ("эмкуа", .direction), ("эмэн", .source)]
  let places : List Syntax.Place := [.garden, .house, .tree]
  let times : List Syntax.Time := [.implicit, .past, .present, .future]
  let verbs : List Syntax.Travel := [.go, .returnTo, .move]
  let phases : List Syntax.Phase := [.neutral, .starts, .stops]
  let movement := relations.flatMap fun (question, relation) =>
    verbs.flatMap fun travel =>
      phases.flatMap fun phase =>
        times.flatMap fun time =>
          [false, true].map fun result =>
            let clause : Syntax.Phrase := ⟨.listener, false, phase, travel, time, result, none⟩
            (question :: Syntax.render clause,
              (⟨Syntax.render { clause with person := .speaker }, relation⟩ : SpatialAnswers.Context))
  let copula := times.map fun time =>
    (["эмбо", "а", "ри"] ++ time.words, (⟨["и", "ри"] ++ time.words, .location⟩ : SpatialAnswers.Context))
  let questions := movement ++ copula
  for (question, context) in questions do
    require (SpatialAnswers.readQuestion question == some context)
      s!"В «{String.intercalate " " question}» не восстановился пространственный вопрос."
    for place in places do
      let full := SpatialAnswers.full context place
      let marked := SpatialAnswers.marked context place
      let bare := SpatialAnswers.short place
      require (SpatialAnswers.compact (some context) full == bare &&
        [bare, marked].all (fun reply => SpatialAnswers.recover (some context) reply == some full) &&
        SpatialAnswers.recover none bare == none)
        s!"Не сохранился смысл ответа «{String.intercalate " " full}»."
      checkSpeechGroup "Ответ о месте" bare
  let contexts := (movement.filter fun (_, context) => context.lead.length ≤ 3).map (·.2) ++ copula.map (·.2)
  let mut bareCount := 0
  let mut markedCount := 0
  let mut fullCount := 0
  for first in contexts do
    for second in contexts do
      for place in places do
        let full := SpatialAnswers.full first place
        let expected := if first == second then SpatialAnswers.short place
          else if first.relation != second.relation then SpatialAnswers.marked first place
          else full
        require (SpatialAnswers.compactFrom [first, second] full == expected &&
          SpatialAnswers.compactFrom [second, first] full == expected &&
          (expected == full || SpatialAnswers.recoverFrom [first, second] expected == some full))
          s!"Короткий ответ меняет место, действие или время в «{String.intercalate " " full}»."
        if expected == full then fullCount := fullCount + 1
        else if expected.length == 1 then bareCount := bareCount + 1
        else markedCount := markedCount + 1
  IO.println s!"Ответы о месте: {questions.length} вопросов, {questions.length * places.length} однословных ответов."
  IO.println s!"Два вопроса о месте: {bareCount} ответов в одно слово, {markedCount} с предлогом, {fullCount} полных."

private def checkTransferAnswers (markdown : String) : IO Unit := do
  let decode (row : List String) : Option (String × String × String) := do
    let question :: full :: short :: _ := row | none
    return (← codeWord question, ← codeWord full, ← codeWord short)
  let first ← strictTableValues (sectionLines markdown "### Короткие ответы о передаче") 4 decode
  let second ← strictTableValues (sectionLines markdown "#### Когда в вопросе есть бу") 3 fun row => do
    let [question, full, short] := row | none
    return (← codeWord question, ← codeWord full, ← codeWord short)
  let rows := first ++ second
  require (rows.length == 13) "В передаче нужны примеры с повтором и ограничением."
  let mut removed := 0
  for (question, full, short) in rows do
    let some context := TransferAnswers.readQuestion (spokenTokens question) |
      throw (IO.userError s!"Не удалось прочитать вопрос о передаче «{question}».")
    let shortWords := spokenTokens short
    let fullWords := spokenTokens full
    require (TransferAnswers.recover (some context) shortWords == some fullWords &&
      TransferAnswers.recover (some context) (context.role.marker :: shortWords) == some fullWords &&
      TransferAnswers.compact (some context) fullWords == shortWords &&
      shortWords.length == 1)
      s!"Ответ «{short}» на «{question}» не восстанавливает «{full}»."
    removed := removed + (Phonology.sharedVowelBoundaries fullWords).length
  IO.println s!"Передача: восстановлено коротких ответов — {rows.length}, убрано стыков — {removed}."

private def transferAnswerCases : List TransferAnswers.Context :=
  let roles : List TransferAnswers.Role := [.source, .recipient]
  let times : List Syntax.Time := [.implicit, .past, .present, .future]
  let others := none :: Syntax.Person.all.map some
  let predicates := [TransferAnswers.Action.take, .give].flatMap fun action =>
    [Syntax.Phase.neutral, .starts, .stops].flatMap fun phase =>
    times.flatMap fun time =>
    [false, true].map fun result => (action, phase, time, result)
  let modifiers := [false, true].flatMap fun negative =>
    [false, true].map fun again => (negative, again)
  roles.flatMap fun role =>
  [TransferAnswers.Item.water, .food].flatMap fun item =>
  others.flatMap fun other =>
  predicates.flatMap fun (action, phase, time, result) =>
    modifiers.map fun (negative, again) => ⟨role, action, phase, time, result, item, negative, again, other, none⟩

private def scopedTransferAnswerCases : List TransferAnswers.Context :=
  transferAnswerCases.flatMap fun context =>
    let scopes := [.actor, .action, .item, context.role.scope] ++
      context.knownOther.toList.map (fun _ => context.role.other.scope)
    scopes.map fun scope => { context with scope := some scope }

private def checkRecurringTransferAnswers : IO Unit := do
  let mut answers := 0
  let mut scopedAnswers := 0
  for context in transferAnswerCases ++ scopedTransferAnswerCases do
    let ⟨role, action, phase, time, result, item, negative, again, other, scope⟩ := context
    let interrogative := if role == .source then "эмэн" else "эмкуа"
    let polarity := if negative then ["ли"] else []
    let recurrence := if again then [Repetitions.againWord] else []
    let actorMark := Restriction.mark scope .actor
    let knownWords := other.toList.flatMap fun person =>
      [role.other.marker, person.clearWord] ++ Restriction.mark scope role.other.scope
    let body := actorMark ++ polarity ++ recurrence ++ phase.words ++ [action.word] ++ time.words ++
      (if result then ["ка"] else []) ++ Restriction.mark scope .action ++
      [item.word] ++ Restriction.mark scope .item ++ knownWords
    let questionStart := interrogative :: Restriction.mark scope role.scope
    let explicit := questionStart ++ "а" :: body
    let bare := questionStart ++ body
    let actorFocus := scope == some .actor
    let short := if actorFocus then explicit else bare
    let bareContext := if actorFocus then { context with scope := some role.scope } else context
    require (TransferAnswers.readQuestion explicit == some context &&
      TransferAnswers.readQuestion bare (some .one) == some bareContext &&
      (TransferAnswers.readQuestion bare).isNone &&
      (TransferAnswers.readQuestion bare (some .group)).isNone &&
      TransferAnswers.compactQuestion (some .one) explicit == short &&
      TransferAnswers.compactQuestion (some .group) explicit == explicit &&
      (!scope.isSome || (TransferAnswers.readQuestion (explicit ++ [Restriction.marker])).isNone))
      s!"При сокращении «{String.intercalate " " explicit}» меняется вопрос."
    let removedJunctions := if role == .recipient && !actorFocus && scope != some role.scope then 1 else 0
    require ((sharedVowelBoundaries explicit).length ==
      (sharedVowelBoundaries short).length + removedJunctions)
      s!"Сокращение «{String.intercalate " " short}» меняет лишний звуковой стык."
    checkSpeechGroup "Короткий вопрос о передаче" short
    let respondent := if other == some .speaker then Syntax.Person.listener else .speaker
    let utterance := TransferAnswers.full context respondent
    let revised := [
      { context with negative := !negative },
      { context with again := !again },
      { context with time := if time == .future then .past else .future },
      { context with knownOther := some (if other == some .man then .woman else .man) }
    ] ++ if scope.isSome then [{ context with scope := none }]
      else [{ context with role := role.other }]
    for correction in revised do
      let corrected := TransferAnswers.full correction respondent
      require (utterance != corrected &&
        TransferAnswers.compact (some context) corrected == corrected)
        "Короткий ответ скрывает поправку к вопросу о передаче."
    for person in Syntax.Person.all do
      let full := TransferAnswers.full context person
      let source := if role == .source then some person else other
      let recipient := if role == .recipient then some person else other
      let expected : Restriction.Reading :=
        ⟨⟨.speaker, negative, phase, action, time, result, item, source, recipient⟩, scope⟩
      let verbStart := ["и"] ++ actorMark ++ polarity ++ recurrence ++ phase.words ++ [action.word]
      require (full.take verbStart.length == verbStart &&
        Restriction.parse (full.filter (· != Repetitions.againWord)) == some expected &&
        TransferAnswers.compact (some context) full == [person.word] &&
        TransferAnswers.recover (some context) [person.clearWord] == some full &&
        TransferAnswers.recover (some context) [role.marker, person.clearWord] == some full &&
        (TransferAnswers.recover (some context) [role.other.marker, person.clearWord]).isNone)
        s!"Ответ «{String.intercalate " " full}» теряет повтор, отрицание, участника или ограничение."
      if scope.isSome then scopedAnswers := scopedAnswers + 1 else answers := answers + 1
  IO.println s!"Передача и повтор: {transferAnswerCases.length} контекстов вопроса и {answers} коротких ответов."
  IO.println s!"Передача с бу: {scopedTransferAnswerCases.length} контекста вопроса и {scopedAnswers} коротких ответа."

private def checkTimeAnswers (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "#### Краткий ответ на «когда?»")
  let rows ← strictTableValues sectionLines.tail 4 fun row => do
    let [question, full, short, _] := row | none
    return (← codeWord question, ← codeWord full, ← codeWord short)
  require (rows.length == 3) "Нужны все три кратких ответа на «когда?»."
  let mut removed := 0
  let junctions := fun words => (Phonology.sharedVowelBoundaries words).length
  for (question, full, short) in rows do
    let context := TimeAnswers.readQuestion (spokenTokens question)
    let fullWords := spokenTokens full
    let shortWords := spokenTokens short
    require (context.isSome && TimeAnswers.compact context fullWords == shortWords &&
      TimeAnswers.recover context shortWords == some fullWords &&
      shortWords.length + 1 == fullWords.length && junctions shortWords ≤ junctions fullWords)
      s!"После «{question}» ответ «{short}» должен восстанавливаться как «{full}»."
    removed := removed + (junctions fullWords - junctions shortWords)
  IO.println s!"Ответов на «когда?» восстановлено — {rows.length}, убрано стыков — {removed}."

private def checkPolarityAnswers (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Короткие ответы")
  let rows ← strictTableValues sectionLines.tail 4 fun row => do
    let [question, short, full, _] := row | none
    return (← codeWord question, ← codeWord short, ← codeWord full)
  require (rows.length == 5) "Нужны все пять примеров ответов ла и ли."
  for (question, short, full) in rows do
    let context := PolarityAnswers.readContext (spokenTokens question)
    let fullWords := tokens full
    let some clause := Syntax.parse fullWords |
      throw (IO.userError s!"Не удалось разобрать полную реплику «{full}».")
    let reply := tokens short
    require (PolarityAnswers.recover context reply == some clause &&
      PolarityAnswers.compact context clause == reply && reply.length < fullWords.length)
      s!"Ответ «{short}» на «{question}» не даёт полной реплики «{full}»."
  IO.println s!"Ответы ла и ли: {rows.length} примеров восстановлены пословно."

private def checkReplyCorrections (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Поправка в ответе")
  let rows ← strictTableValues sectionLines.tail 4 fun row => do
    let [question, reply, full, _] := row | none
    return (← codeWord question, ← codeWord reply, ← codeWord full)
  require (rows.length == 7) "Нужны все семь примеров поправок к общему вопросу."
  for (question, reply, full) in rows do
    let context := PolarityAnswers.readContext (spokenTokens question)
    let some clause := Syntax.parse (tokens full) |
      throw (IO.userError s!"Не удалось разобрать полную реплику «{full}».")
    let words := tokens reply
    require (PolarityAnswers.readReply context words == some clause &&
      PolarityAnswers.compactReply context clause == words && words.length < (tokens full).length)
      s!"Ответ «{reply}» на «{question}» не восстанавливает «{full}» в краткой форме."
    checkSpeechGroup "Вопросительные слова.md" words
  IO.println s!"Поправки в ответе: {rows.length} примеров, слова {(rows.map (fun (_, _, full) => (tokens full).length)).sum} / {(rows.map (fun (_, reply, _) => (tokens reply).length)).sum}."

private def checkShortQuestions (markdown : String) : IO Unit := do
  let identity : OpenQuestions.Identity := ⟨.neutralPlural, .implicit⟩
  for (clear, syllables) in [(false, 4), (true, 5)] do
    let words := identity.render clear
    let question := String.intercalate " " words ++ "?"
    require (markdown.contains ("`" ++ question ++ "`") &&
      OpenQuestions.readIdentity (spokenTokens question) == some identity &&
      words.length == 3 && (words.map Phonology.syllableCount).sum == syllables &&
      (words.map Phonology.vowelBeats).sum == 5)
      s!"Проверь разбор и ритм вопроса «{question}»."
  require (markdown.contains "`эмбо эмэ ри?`" &&
    SpatialAnswers.recover (SpatialAnswers.readQuestion ["эмбо", "эмэ", "ри"] (some .one))
      ["тив"] == some ["ээ", "ри", "ин", "тив"])
    "Ответ на вопрос о них не должен менять лицо."
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Когда в вопросе можно опустить а")
  let rows ← strictTableValues sectionLines.tail 4 fun row => do
    let [full, short, answer, expanded] := row | none
    return (← codeWord full, ← codeWord short, ← codeWord answer, ← codeWord expanded)
  require (rows.length == 4) "Нужны все четыре примера вопросов со скрытым адресатом."
  let mut removed := 0
  let junctions := fun words => (Phonology.sharedVowelBoundaries words).length
  for (full, short, answer, expanded) in rows do
    let explicit := spokenTokens full
    let implicit := spokenTokens short
    let reply := spokenTokens answer
    let expected := spokenTokens expanded
    let active : Option Directives.Addressee := some .one
    require (implicit.length + 1 == explicit.length && junctions implicit ≤ junctions explicit &&
      OpenQuestions.restore active implicit == explicit)
      s!"«{short}» должно убирать ровно местоимение из «{full}»."
    require ((SpatialAnswers.readQuestion implicit).isNone && (TransferAnswers.readQuestion implicit).isNone)
      s!"Вопрос «{short}» требует явно заданного адресата."
    let valid := match SpatialAnswers.readQuestion explicit, TransferAnswers.readQuestion explicit with
      | some context, none =>
        SpatialAnswers.compactQuestion active explicit == implicit &&
          SpatialAnswers.readQuestion implicit active == some context &&
          SpatialAnswers.recover (some context) reply == some expected
      | none, some context =>
        TransferAnswers.compactQuestion active explicit == implicit &&
          TransferAnswers.readQuestion implicit active == some context &&
          TransferAnswers.recover (some context) reply == some expected
      | _, _ => false
    require valid s!"После «{short}» ответ «{answer}» должен восстанавливаться как «{expanded}»."
    removed := removed + (junctions explicit - junctions implicit)
  IO.println s!"Проверено коротких вопросов — {rows.length}, убрано стыков — {removed}."

private def checkAddressedYesNoQuestions (markdown : String) : IO Unit := do
  let table := sectionLines markdown "### Вопрос да или нет без местоимения"
  let tableRows ← strictTableRows table 4
  require (tableRows.length == 7) "Таблица вопросов да или нет должна содержать семь проверяемых строк."
  let rows ← tableRows.mapM fun row => do
    let [full, short, _, audience] := row |
      throw (IO.userError "Строка вопроса да или нет должна содержать четыре столбца.")
    let some full := codeWord full |
      throw (IO.userError s!"Полный вопрос не записан отдельным кодовым выражением: {full}")
    let some short := codeWord short |
      throw (IO.userError s!"Короткий вопрос не записан отдельным кодовым выражением: {short}")
    return (full, short, audience)
  let mut matchingReads := 0
  for (full, short, audience) in rows do
    let active : Laiu.Directives.Addressee ← match audience with
      | "один собеседник" | "один собеседник, речь о нём" => pure .one
      | "группа" => pure .group
      | "вежливо" => pure .polite
      | _ => throw (IO.userError s!"Неизвестный тип обращения «{audience}».")
    let fullWords := spokenTokens full
    let shortWords := spokenTokens short
    let elision := active == Laiu.Directives.Addressee.one && fullWords.head? == some "а"
    let sameForm := if elision then fullWords == "а" :: shortWords else fullWords == shortWords
    let fullReading := Laiu.YesNoQuestions.parse fullWords
    let shortReading := Laiu.YesNoQuestions.parseAddressed (some active) shortWords
    if sameSuccessfulParse fullReading shortReading then matchingReads := matchingReads + 1
    require (sameForm && fullWords.getLast? == shortWords.getLast? &&
      (fullWords.getLast?.bind Laiu.Particles.readQuestion).isSome && fullReading.isSome &&
      shortReading == fullReading && (if elision then shortWords.length + 1 == fullWords.length else shortWords == fullWords))
      s!"Сокращение «{short}» должно сохранять вопрос «{full}» и убирать только местоимение одного собеседника."
    if let some reading := fullReading then
      require (Laiu.YesNoQuestions.renderAddressed (some active) reading == shortWords)
        s!"Краткая форма «{short}» не воспроизводится из разобранного значения полного вопроса."
    checkSpeechGroup "Вопросительные слова.md" shortWords
  IO.println s!"Вопросы да или нет: обе формы успешно разобраны и их типизированные структуры совпали в {matchingReads} случаях; короткое звучание проверено отдельно."

private def checkTemporalAdverbs (markdown : String) : IO Unit := do
  let table := sectionLines markdown "### Где поставить время в устной речи"
  let tableRows ← strictTableRows table 4
  require (tableRows.length == 10) "В таблице порядка времени ожидаются десять проверяемых строк."
  let rows ← tableRows.mapM fun row => do
    let [last, first, counts, preferred] := row |
      throw (IO.userError "Строка порядка времени должна содержать четыре столбца.")
    let some last := codeWord last |
      throw (IO.userError s!"Форма времени не записана отдельным кодовым выражением: {last}")
    let some first := codeWord first |
      throw (IO.userError s!"Форма времени не записана отдельным кодовым выражением: {first}")
    return (last, first, counts, preferred)
  for (last, first, counts, preferred) in rows do
    let atEnd := spokenTokens last
    let atStart := spokenTokens first
    let some timed := TemporalAdverbs.parse atEnd |
      throw (IO.userError s!"Не удалось разобрать наречие в «{last}».")
    require (timed.resolvedTime .present).isSome
      s!"Частица и наречие задают разные времена в «{last}»."
    require (TemporalAdverbs.parse atStart == some timed &&
      TemporalAdverbs.render timed .final == atEnd && TemporalAdverbs.render timed .initial == atStart)
      s!"«{last}» и «{first}» должны быть двумя порядками одной фразы."
    require (counts == comparison (TemporalAdverbs.boundaryCount atEnd) (TemporalAdverbs.boundaryCount atStart))
      s!"Неверное число стыков у «{last}» и «{first}»."
    let actual := match TemporalAdverbs.smootherPosition timed with
      | .initial => "в начале"
      | .final => "в конце"
    require (preferred == actual) s!"Для «{last}» при учёте стыков наречие ставится {actual}."
  IO.println s!"Пары с наречиями времени ({rows.length}) сверены с разбором и стыками гласных."

private def checkBriefDuration (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "## Короткая длительность")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [bare, full, _] := row | none
    return (← codeWord bare, ← codeWord full)
  require (rows.length == 3) "Нужны все три примера короткой длительности."
  for (bare, full) in rows do
    let bareWords := spokenTokens bare
    let fullWords := spokenTokens full
    let some body := Particles.parseUtterance bareWords |
      throw (IO.userError s!"Не удалось разобрать основу «{bare}».")
    let some timed := TemporalAdverbs.parse fullWords |
      throw (IO.userError s!"Не удалось разобрать длительность в «{full}».")
    require (timed.adverb == .briefly && timed.body == body && fullWords.length == bareWords.length + 1)
      s!"В «{full}» должна добавляться только короткая длительность."
    checkSpeechGroup "Наречия.md" fullWords
  IO.println s!"Короткая длительность: проверены примеры ({rows.length}), время, результат и вопрос сохраняются."

private def checkTimeCompaction (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Когда частицу можно опустить")
  let body := sectionLines.tail.takeWhile (!·.startsWith "#")
  let rows ← strictTableValues body 3 fun row => do
    let [original, short, time] := row | none
    return (← codeWord original, ← codeWord short, time)
  require (rows.length == 4) "Нужны все четыре примера сокращения частиц времени."
  for (original, short, time) in rows do
    let fullWords := spokenTokens original
    let some utterance := TemporalAdverbs.parse fullWords |
      throw (IO.userError s!"Не удалось разобрать «{original}».")
    let some actual := utterance.resolvedTime .present |
      throw (IO.userError s!"Частица и наречие задают разные времена в «{original}».")
    let actualName := match utterance.adverb with
      | .at .soon | .brieflyAt .soon => "близкое будущее"
      | .at .recently | .brieflyAt .recently => "недавнее прошлое"
      | _ => match actual with
        | .past => "прошлое"
        | .present => "настоящее"
        | .future => "будущее"
    require (time == actualName) s!"В «{original}» время должно быть «{actualName}»."
    let position : TemporalAdverbs.Position :=
      if TemporalAdverbs.render utterance .initial == fullWords then .initial else .final
    let some compact := TemporalAdverbs.compact utterance .present |
      throw (IO.userError s!"Не удалось сократить «{original}».")
    require (TemporalAdverbs.render compact position == spokenTokens short)
      s!"Для «{original}» ожидается другая форма."
  IO.println s!"Время с наречиями проверено на примерах ({rows.length})."

private def checkNearTimeExamples (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Близкое время в начале и в конце")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [bare, final, initial] := row | none
    return (← codeWord bare, ← codeWord final, ← codeWord initial)
  let topics : List TemporalAdverbs.Adverb := [.at .soon, .at .recently]
  require (rows.length == topics.length) "Нужны тройки со «скоро» и «недавно»."
  let sound := fun words => Phonology.withoutSoundLength (String.join words)
  for ((bare, final, initial), topic) in rows.zip topics do
    let bareWords := spokenTokens bare
    let finalWords := spokenTokens final
    let initialWords := spokenTokens initial
    let some explicit := Particles.parseUtterance bareWords |
      throw (IO.userError s!"Не удалось разобрать обычное время «{bare}».")
    let some timed := TemporalAdverbs.parse finalWords |
      throw (IO.userError s!"Не удалось разобрать близкое время «{final}».")
    require (timed.adverb == topic && TemporalAdverbs.parse initialWords == some timed &&
      TemporalAdverbs.render timed .final == finalWords && TemporalAdverbs.render timed .initial == initialWords &&
      timed.body == { explicit with clause := { explicit.clause with time := .implicit } } &&
      timed.adverb.tense == explicit.clause.time.written)
      s!"В вариантах «{final}» и «{initial}» должно сохраняться одно событие с тем же временем."
    require (sound bareWords != sound finalWords && sound bareWords != sound initialWords &&
      TemporalAdverbs.boundaryCount finalWords < TemporalAdverbs.boundaryCount initialWords)
      s!"Близкое время в «{final}» и «{initial}» должно отличаться от обычного."
  IO.println s!"Близкое время: {rows.length} примера сверены в обоих порядках."

private def checkDistinctWordSound (word : String) : IO Unit := do
  let key := Phonology.withoutVowelLength word
  let resembling := Morphology.reservedForms.filter (fun form => Phonology.withoutVowelLength form == key)
  require (resembling == [word]) s!"Созвучная форма для «{word}»: {resembling}."

private def personalPronouns : List Syntax.Person := Syntax.Person.all

private def checkClearPronouns (markdown : String) : IO Unit := do
  let lines := (markdown.splitOn "\n").dropWhile fun line =>
    line.trimAscii.toString != "### Число и обращение без долготы"
  let rows ← strictTableValues lines.tail 3 fun row => do
    let [standard, explicit, _] := row | none
    return (← codeWord standard, ← codeWord explicit)
  let expected := personalPronouns.filterMap fun person =>
    if person.clearWord == person.word then none else some (person.word, person.clearWord)
  require (rows.length == expected.length && expected.all rows.contains)
    "Таблица местоимений с согласным расходится со словарём Lean."
  let ordinary := Morphology.basicReservedForms ++ Morphology.possessiveForms
  let known := (ordinary.map Phonology.withoutSoundLength).eraseDups
  for word in ordinary do
    require (Pronouns.normalizeWord word == word) s!"Обычная форма «{word}» получает новый разбор."
  for word in Morphology.extraPersonForms do
    let profile := Phonology.withoutSoundLength word
    require (!known.contains profile)
      s!"При потере долготы «{word}» совпадает с прежней формой."
    checkSpeechGroup "Местоимения с согласным" [word]
  for (question, role) in [(["эмкуа", "а", "му", "лу", "ил"], "куа"),
                           (["эмэн", "а", "кэ", "ло", "ил"], "эн")] do
    let some context := TransferAnswers.readQuestion question |
      throw (IO.userError s!"Не найден контекст вопроса {question}.")
    let profiles := personalPronouns.map fun person =>
      Phonology.withoutSoundLength (role ++ person.clearWord)
    require (profiles.eraseDups.length == personalPronouns.length)
      s!"После «{role}» два местоимения сливаются в одну форму."
    for person in personalPronouns do
      let full := TransferAnswers.full context person
      for answer in [[person.clearWord], [role, person.clearWord]] do
        require (TransferAnswers.recover (some context) (Pronouns.normalize answer) == some full)
          s!"Ответ {answer} меняет участника при восстановлении из вопроса."
        checkSpeechGroup "Ответы с согласным в местоимении" answer
  for person in personalPronouns do
    let compact := Morphology.possessiveForm person
    let clear := Morphology.clearPossessiveForm person
    for noun in Morphology.nouns do
      let some fullReading := Possessives.parseGroup [noun, clear] |
        throw (IO.userError s!"Не разобралась форма обладателя «{noun} {clear}».")
      let some shortReading := Possessives.parseGroup [noun, compact] |
        throw (IO.userError s!"Не разобралась краткая форма «{noun} {compact}».")
      require (fullReading == shortReading && fullReading.head.val == noun &&
        fullReading.owners.isEmpty && fullReading.person == some person)
        s!"В «{noun} {clear}» изменился владелец."
  IO.println s!"Местоимения: {rows.length} дополнительных форм; проверены ответы после куа и эн и короткая принадлежность."

private def checkPossessives (markdown : String) : IO Unit := do
  let lines := (markdown.splitOn "\n").dropWhile fun line =>
    line.trimAscii.toString != "### Короткие формы с местоимениями"
  let rows ← strictTableValues lines.tail 3 fun row => do
    let [full, short, _] := row | none
    return (← codeWord full, ← codeWord short)
  require (rows.length == 7) "Нужны все семь примеров короткой принадлежности."
  for (full, short) in rows do
    let some group := Possessives.parseGroup (tokens full) |
      throw (IO.userError s!"Не удалось разобрать группу «{full}».")
    require (Possessives.renderGroup true group == tokens short &&
      Possessives.parseGroup (tokens short) == some group && (tokens short).length + 1 == (tokens full).length)
      s!"Форма «{short}» меняет принадлежность из «{full}»."
  let profiles := Morphology.basicReservedForms.map Phonology.withoutSoundLength |>.eraseDups
  let mut savedBoundaries := 0
  for person in personalPronouns do
    let word := Morphology.possessiveForm person
    let signature := Phonology.withoutSoundLength word
    require (!(profiles.any (signature.startsWith ·)))
      s!"«{word}» звучит как прежнее слово или начинается с него."
    for noun in Morphology.nouns do
      let full := noun :: Possessives.renderFull person
      let short := noun :: Possessives.renderShort person
      let some fullReading := Possessives.parseGroup full |
        throw (IO.userError s!"Не разобралась полная группа «{String.intercalate " " full}».")
      let some shortReading := Possessives.parseGroup short |
        throw (IO.userError s!"Не разобралась короткая группа «{String.intercalate " " short}».")
      require (fullReading == shortReading && fullReading.head.val == noun &&
        fullReading.owners.isEmpty && fullReading.person == some person &&
        (sharedVowelBoundaries short).length ≤ (sharedVowelBoundaries full).length &&
        (Phonology.sharedConsonantBoundaries short).length ≤
          (Phonology.sharedConsonantBoundaries full).length)
        s!"В группе «{noun} {word}» меняется обладатель или появляется повторный стык."
      savedBoundaries := savedBoundaries + (sharedVowelBoundaries full).length -
        (sharedVowelBoundaries short).length
      checkSpeechGroup "Короткие формы принадлежности" short
  IO.println s!"Принадлежность: {rows.length} примеров, {personalPronouns.length * Morphology.nouns.length} сочетаний, убрано стыков — {savedBoundaries}."

private def checkAttributionMarker : IO Unit := do
  checkDistinctWordSound "мэн"
  let wordProfiles := Morphology.reservedForms.map Phonology.withoutSoundLength |>.eraseDups
  let profiles (marker : String) := personalPronouns.map
    (fun person => Phonology.withoutSoundLength (marker ++ person.word))
  let aliases := (profiles "эн").eraseDups.filter wordProfiles.contains
  let current := personalPronouns.map (fun person =>
    (Attribution.sourceWords (some person)).filter (· != ","))
  let currentProfiles := current.map (Phonology.withoutSoundLength ∘ String.join)
  require (currentProfiles.all (!wordProfiles.contains ·))
    "Группа с источником сведений совпадает с одним словом при потере границ и долготы."
  require (current.all (fun group => (sharedVowelBoundaries group).isEmpty &&
    (Phonology.sharedConsonantBoundaries group).isEmpty))
    "Маркер сведений образует повторяющийся звук на стыке с местоимением."
  for group in current do
    checkSpeechGroup "Источник сведений" group
  IO.println s!"Маркер сведений: {current.length} местоимений, без словарных совпадений; с эн: {String.intercalate ", " aliases}."

private def movementPhrases (times : List Syntax.Time) : List Syntax.Phrase :=
  let places : List Syntax.Place := [.garden, .house, .tree]
  let relations : List Syntax.Relation := [.location, .direction, .source]
  let settings := none :: relations.flatMap fun relation => places.map fun place => some (relation, place)
  personalPronouns.flatMap fun person =>
  [false, true].flatMap fun negative =>
  [Syntax.Phase.neutral, .starts, .stops].flatMap fun phase =>
  [Syntax.Travel.go, .returnTo, .move].flatMap fun travel =>
  times.flatMap fun time =>
  [false, true].flatMap fun result =>
  settings.map fun spatial => ⟨person, negative, phase, travel, time, result, spatial⟩

private def checkMovementProfiles : IO Unit := do
  let phrases := movementPhrases [.implicit, .past, .present, .future]
  let mut profiles : Std.HashMap String Syntax.Phrase := {}
  for clause in phrases do
    let spoken := Phonology.withoutSoundLength (String.join (Syntax.render clause))
    if let some earlier := profiles[spoken]? then
      let samePersonSound := Phonology.withoutVowelLength earlier.person.word ==
        Phonology.withoutVowelLength clause.person.word
      let samePredicate := Syntax.compact { earlier with person := .speaker } ==
        Syntax.compact { clause with person := .speaker }
      require (samePersonSound && samePredicate)
        s!"Сливаются фразы движения «{String.intercalate " " (Syntax.render earlier)}» и «{String.intercalate " " (Syntax.render clause)}»."
    else
      profiles := profiles.insert spoken clause
  for marker in Syntax.Phase.stops.words do
    checkDistinctWordSound marker
  IO.println s!"Слитное движение без долготы гласных и согласных: {phrases.length} фраз, {profiles.size} звуковых профилей."

private def checkClearPronounProfiles : IO Unit := do
  let clauses := movementPhrases [.implicit, .past, .present, .future]
  let mut profiles : Std.HashMap String Syntax.Phrase := {}
  for clause in clauses do
    let standard := Syntax.render clause
    let clear := clause.person.clearWord :: standard.tail
    require (Syntax.parse (Pronouns.normalize clear) == some clause)
      s!"Форма с согласным изменила разбор «{String.intercalate " " clear}»."
    let profile := Phonology.withoutSoundLength (String.join clear)
    let meaning := Syntax.compact clause
    if let some earlier := profiles[profile]? then
      require (earlier == meaning)
        s!"Сливаются «{String.intercalate " " clear}» и «{String.intercalate " " (Syntax.render earlier)}»."
    else
      profiles := profiles.insert profile meaning
    checkSpeechGroup "Фразы с согласным в местоимении" clear
  IO.println s!"Местоимения с согласным в движении: {clauses.length} фраз, {profiles.size} разных профилей."

private def checkAttemptProfiles : IO Unit := do
  let times : List Syntax.Time := [.past, .present, .future]
  let targets := (movementPhrases times).filter fun clause =>
    clause.spatial == none || clause.spatial == some (.direction, .garden)
  let mut profiles : Std.HashMap String Attempt.Clause := {}
  let mut count := 0
  let mut framed := 0
  let mut saved := 0
  for target in targets do
    for time in times do
      for negative in [false, true] do
        for finished in [false, true] do
          let clause : Attempt.Clause := ⟨⟨target.person, negative, time, finished⟩, target⟩
          let full := Attempt.render clause
          let short := Attempt.compact clause
          let spoken := target.person.clearWord :: short.tail
          let expected := Attempt.meaning clause
          let profile := Phonology.withoutSoundLength (String.join spoken)
          require (Attempt.parse full == some expected &&
            Attempt.parse short == some expected && Attempt.parse spoken == some expected)
            s!"Попытка: сокращение «{String.intercalate " " short}» меняет разбор."
          require (short.length ≤ full.length && (short.contains "тэ" || short.length + 2 ≤ full.length))
            s!"Попытка: неверная длина сокращения «{String.intercalate " " short}»."
          let originalBoundaries := sharedVowelBoundaries full
          let remainingBoundaries := sharedVowelBoundaries spoken
          require (remainingBoundaries.length ≤ originalBoundaries.length &&
            remainingBoundaries.all originalBoundaries.contains)
            s!"Попытка: в сокращении «{String.intercalate " " spoken}» добавился стык одинаковых гласных."
          if let some previous := profiles[profile]? then
            require (previous == expected)
              s!"Сливаются попытки «{String.intercalate " " spoken}» и «{String.intercalate " " (Attempt.render previous)}»."
          else
            profiles := profiles.insert profile expected
          checkSpeechGroup "Краткая попытка" spoken
          count := count + 1
          if short.contains "тэ" then
            require (short == Attempt.sharedFrame clause &&
              (Phonology.unwantedResemblance (Attempt.short clause)).isSome)
              s!"Лишняя рамка в «{String.intercalate " " short}»."
            framed := framed + 1
          saved := saved + (full.length - short.length)
  IO.println s!"Попытка в модели движения: {count} фраз, {profiles.size} разных профилей, {framed} рамок для звучания, сэкономлено {saved} слов."

private def checkReplyProfiles : IO Unit := do
  let times : List Syntax.Time := [.implicit, .past, .present, .future]
  let allClauses := movementPhrases times
  let mut checked := 0
  let mut saved := 0
  for questionerPerson in personalPronouns do
    if let some replyingPerson := PolarityAnswers.replyPerson questionerPerson then
      let clauses := allClauses.filter (·.person == replyingPerson)
      for time in times do
        let question : Syntax.Phrase := ⟨questionerPerson, false, .neutral, .go, time, false, none⟩
        let context := PolarityAnswers.readContext (Particles.renderUtterance ⟨question, some .neutral⟩)
        let mut profiles : Std.HashMap String Syntax.Phrase := {}
        for clause in clauses do
          let full := Syntax.render clause
          let reply := PolarityAnswers.compactReply context clause
          require (PolarityAnswers.readReply context reply == some clause &&
            (sharedVowelBoundaries reply).length ≤ (sharedVowelBoundaries full).length &&
            (Phonology.sharedConsonantBoundaries reply).length ≤
              (Phonology.sharedConsonantBoundaries full).length)
            s!"Смысл или стык меняется в коротком ответе «{String.intercalate " " reply}»."
          let profile := Phonology.withoutSoundLength (String.join reply)
          let meaning := Syntax.compact clause
          if let some earlier := profiles[profile]? then
            require (earlier == meaning)
              s!"Сливаются ответы «{String.intercalate " " (Syntax.render earlier)}» и «{String.intercalate " " full}»."
          else
            profiles := profiles.insert profile meaning
          checked := checked + 1
          saved := saved + (full.length - reply.length)
          checkSpeechGroup "Короткие ответы о движении" reply
  IO.println s!"Поправки о движении: {checked} случаев, убрано слов — {saved}, совпадений разных смыслов и новых повторных стыков нет."

private def checkCoordinationProfiles : IO Unit := do
  let times : List Syntax.Time := [.implicit, .past, .present, .future]
  let people : List Syntax.Person := [.speaker, .listener, .man]
  let connectors : List Logic.Connector := [.all, .any, .one]
  let clauses := movementPhrases times
  let mut checked := 0
  let mut shortened := 0
  let mut clearer := 0
  for person in people do
    let endings := clauses.filter (·.person == person)
    for time in times do
      let first : Syntax.Phrase := ⟨person, false, .neutral, .go, time, false, some (.location, .garden)⟩
      let middle : Syntax.Phrase := ⟨person, false, .neutral, .returnTo, time, false, some (.direction, .house)⟩
      for connector in connectors do
        let mut profiles : Std.HashMap String Syntax.Phrase := {}
        for ending in endings do
          let chain : Coordination.Chain := ⟨first, middle, [ending]⟩
          let full := Coordination.renderFull connector chain
          let short := Coordination.compact connector chain
          require (Coordination.parse connector short == some chain &&
            short.length ≤ full.length &&
            (sharedVowelBoundaries short).length ≤ (sharedVowelBoundaries full).length &&
            (Phonology.sharedConsonantBoundaries short).length ≤
              (Phonology.sharedConsonantBoundaries full).length)
            s!"В ряду «{String.intercalate " " short}» изменился смысл, длина или стык."
          let profile := Phonology.withoutSoundLength (String.join short)
          let meaning := Syntax.compact ending
          if let some earlier := profiles[profile]? then
            require (earlier == meaning)
              s!"Сливаются окончания ряда «{String.intercalate " " (Syntax.render earlier)}» и «{String.intercalate " " (Syntax.render ending)}»."
          else
            profiles := profiles.insert profile meaning
          checked := checked + 1
          if short.length < full.length then shortened := shortened + 1
          else if short != full then clearer := clearer + 1
          checkSpeechGroup "Ряды действий о движении" short
  IO.println s!"Ряды из трёх действий: {checked} случаев; короче — {shortened}; меньше повторных стыков при той же длине — {clearer}."

private def checkNearTimeProfiles : IO Unit := do
  let times : List Syntax.Time := [.past, .present, .future]
  let clauses := movementPhrases times
  let questions : List (Option Particles.Question) :=
    [none, some .neutral, some (.biased .confirm), some (.biased .deny)]
  let sound := fun words => Phonology.withoutSoundLength (String.join words)
  for tense in [Logic.Tense.past, .present, .future] do
    let word := (TemporalAdverbs.Moment.forTense tense).word
    let aliases := Morphology.reservedForms.filter fun form =>
      Phonology.withoutSoundLength form == Phonology.withoutSoundLength word
    require (aliases == [word]) s!"Совпадение наречия «{word}» с другими словарными формами."
  for clause in clauses do
    let tense := clause.time.written.getD .present
    let adverb := TemporalAdverbs.Adverb.at (TemporalAdverbs.Moment.forTense tense)
    for question in questions do
      let marked : TemporalAdverbs.TimedUtterance := ⟨⟨clause, question⟩, adverb⟩
      let short := marked.withoutTimeParticle
      require (TemporalAdverbs.compact marked .present == some short &&
        short.resolvedTime .present == some tense)
        s!"Сокращение меняет время в «{String.intercalate " " (Syntax.render clause)}»."
      let ordinary := (.implicit :: times).map fun time =>
        sound (Particles.renderUtterance ⟨{ clause with time }, question⟩)
      for position in [TemporalAdverbs.Position.initial, .final] do
        let words := TemporalAdverbs.render short position
        require (TemporalAdverbs.parse words == some short && !ordinary.contains (sound words))
          s!"Близкое время теряется в «{String.intercalate " " words}»."
  IO.println s!"Близкое время: {clauses.length * questions.length} утверждений и вопросов различимы с обычным временем в обоих порядках."

private def checkTimedDuration (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "### Когда и ненадолго")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [full, short, _] := row | none
    return (← codeWord full, ← codeWord short)
  require (rows.length == 5) "Нужны пять примеров длительности с указанием времени."
  for (full, short) in rows do
    let fullWords := spokenTokens full
    let shortWords := spokenTokens short
    let some timed := TemporalAdverbs.parse fullWords |
      throw (IO.userError s!"Не удаётся разобрать время и длительность в «{full}».")
    let .brieflyAt _ := timed.adverb |
      throw (IO.userError s!"В «{full}» не хватает времени или длительности.")
    let position := if TemporalAdverbs.render timed .initial == fullWords then
      TemporalAdverbs.Position.initial else .final
    let selected := TemporalAdverbs.compactForSpeech timed .present position
    let context := PolarityAnswers.readQuestionedAction [] fullWords
    require (selected.map (fun shorter => TemporalAdverbs.render shorter position) == some shortWords &&
      context.isSome && PolarityAnswers.readQuestionedAction [] shortWords == context &&
      (PolarityAnswers.readAgreement context ["ла"]).isSome)
      s!"В «{short}» меняется смысл или неверно опущена частица времени."
    checkSpeechGroup "Наречия.md" shortWords

  let moments : List TemporalAdverbs.Moment := [.now, .soon, .recently, .atNight, .byDay]
  let mut checked := 0
  let mut conflicts := 0
  let mut shortened := 0
  let mut keptForSpeech := 0
  let profile := Phonology.withoutSoundLength ∘ String.join
  for clause in movementPhrases [.past, .present, .future] do
    for moment in moments do
      for question in [none, some Particles.Question.neutral] do
        let timed : TemporalAdverbs.TimedUtterance := ⟨⟨clause, question⟩, .brieflyAt moment⟩
        let tense := clause.time.resolved
        let conflict := moment.tense.any (· != tense)
        for position in [TemporalAdverbs.Position.initial, .final] do
          let full := TemporalAdverbs.render timed position
          let selected := TemporalAdverbs.compactForSpeech timed .present position
          let unmarked := timed.withoutTimeParticle
          require (TemporalAdverbs.parse full == some timed)
            "Длительность или время теряется при чтении двух наречий."
          if conflict then
            require (selected.isNone && (PolarityAnswers.readQuestionedAction [] full).isNone)
              "Один вопрос принят с двумя противоречащими друг другу временами."
            conflicts := conflicts + 1
          else
            let some result := selected | throw (IO.userError "Потеряно допустимое время.")
            let short := TemporalAdverbs.render result position
            require (result.withoutTimeParticle == unmarked && result.resolvedTime .present == some tense &&
              TemporalAdverbs.parse short == some result &&
              (sharedVowelBoundaries short).length ≤ (sharedVowelBoundaries full).length &&
              (Phonology.sharedConsonantBoundaries short).length ≤
                (Phonology.sharedConsonantBoundaries full).length)
              "Сокращение меняет смысл, разбор или добавляет стык."
            let momentOnly := TemporalAdverbs.render { result with adverb := .at moment } position
            let durationOnly := TemporalAdverbs.render { result with adverb := .briefly } position
            require (profile short != profile momentOnly && profile short != profile durationOnly)
              "Без долготы и пробелов теряется различие между временем и длительностью."
            if question.isSome then
              let context := PolarityAnswers.readQuestionedAction [] full
              require (context.isSome && (context.bind (·.timing)) == some timed.adverb &&
                PolarityAnswers.readQuestionedAction [] short == context)
                "Ответ на краткий вопрос теряет момент или длительность."
            if short.length < full.length then shortened := shortened + 1
            else if unmarked.resolvedTime .present == some tense then keptForSpeech := keptForSpeech + 1
            checked := checked + 1
  IO.println s!"Время и длительность: {checked} форм, сокращено — {shortened}, сохранена частица для стыка — {keptForSpeech}, отклонено противоречий — {conflicts}."

private def checkVoiceExamples (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "## Пассивный залог")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [activeCell, passiveCell, anonymousCell] := row | none
    let [active] := codeSpans (activeCell.splitOn "`") | none
    let [passive] := codeSpans (passiveCell.splitOn "`") | none
    let [anonymous] := codeSpans (anonymousCell.splitOn "`") | none
    return (active, passive, anonymous)
  require (rows.length == 3) "Нужны все три примера залога в таблице пассива."
  for (active, passive, anonymous) in rows do
    let some (.active agent patient predicate) := Voice.parse (spokenTokens active) |
      throw (IO.userError s!"Не удалось разобрать актив «{active}».")
    let activeClause : Voice.Clause := .active agent patient predicate
    require (Voice.parse (spokenTokens passive) == some activeClause.toPassive &&
      Voice.parse (spokenTokens anonymous) == some (.passive patient none predicate))
      s!"В формах залога расходятся роли или действие для «{active}»."
  IO.println s!"Сверены примеры залога ({rows.length}): актив и две формы пассива."

private def checkVoiceTense (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Люблю или любил")
  let rows ← strictTableValues sectionLines.tail 4 fun row => do
    let [present, past, markedPresent, markedPast] := row | none
    return (← codeWord present, ← codeWord past, ← codeWord markedPresent, ← codeWord markedPast)
  require (rows.length == 1) "Нужна единственная пара настоящего и прошлого при слиянии согласных."
  for (present, past, markedPresent, markedPast) in rows do
    let now := spokenTokens present
    let before := spokenTokens past
    let some current := Voice.parse now |
      throw (IO.userError s!"Не разобрана реплика «{present}».")
    let some earlier := Voice.parse before |
      throw (IO.userError s!"Не разобрана реплика «{past}».")
    let reading := current.reading
    require (reading.predicate.time.resolved == .present &&
      earlier.reading == { reading with predicate := { reading.predicate with time := .past } } &&
      Voice.render current true == spokenTokens markedPresent &&
      Voice.render earlier true == spokenTokens markedPast)
      s!"В примере «{present} / {past}» должны меняться только время и наличие ас."
    let vowelOnly := Phonology.withoutVowelLength ∘ String.join
    let both := Phonology.withoutSoundLength ∘ String.join
    require (vowelOnly now != vowelOnly before && both now == both before &&
      both (spokenTokens markedPresent) != both (spokenTokens markedPast))
      s!"Ас должно восстанавливать различие времени в «{present} / {past}»."
  IO.println s!"Ас сохраняет различие времени. Проверено пар — {rows.length}."

private structure VoiceProfiles where
  readings : Std.HashMap String (Bool × (Bool × Voice.Reading)) := {}
  ambiguous : Std.HashSet String := {}

private def recordVoiceProfile (profiles : VoiceProfiles) (spoken : String)
    (key : Bool × Voice.Reading) (clear : Bool) (words : List String) : IO VoiceProfiles := do
  if let some (earlierClear, earlier) := profiles.readings[spoken]? then
    if (key != earlier && (earlierClear || clear)) || (clear && profiles.ambiguous.contains spoken) then
      throw (IO.userError s!"В слитной речи меняются залог, роли или действие в «{String.intercalate " " words}».")
    if key != earlier then
      return { profiles with ambiguous := profiles.ambiguous.insert spoken }
    if !clear then return profiles
  return { profiles with readings := profiles.readings.insert spoken (clear, key) }

private def checkVoiceProfiles : IO Unit := do
  checkDistinctWordSound Voice.passiveMarker
  checkDistinctWordSound Voice.agentMarker
  checkDistinctWordSound Voice.patientMarker
  checkDistinctWordSound Syntax.Person.inclusive.word
  checkDistinctWordSound Syntax.Person.exclusive.word
  let participants := personalPronouns.map Syntax.Person.word ++ ["там", "лап"]
  let places : List (Option (Syntax.Relation × Syntax.Place)) :=
    [none, some (.source, .house), some (.location, .house), some (.direction, .house)]
  let clauses : List Voice.Clause :=
    [Voice.Verb.see, .hear, .listen, .build, .love].flatMap fun verb =>
    [false, true].flatMap fun negative =>
    [Syntax.Phase.neutral, .starts, .stops].flatMap fun phase =>
    [Syntax.Time.implicit, .past, .present, .future].flatMap fun time =>
    [false, true].flatMap fun result =>
    places.flatMap fun spatial =>
    participants.flatMap fun patient =>
      let predicate : Voice.Predicate := ⟨verb, negative, phase, time, result, spatial⟩
      .passive patient none predicate :: (participants.flatMap fun agent =>
        let active : Voice.Clause := .active agent patient predicate
        [active, active.toPassive])
  let mut vowelProfiles : VoiceProfiles := {}
  let mut soundProfiles : VoiceProfiles := {}
  let mut total := 0
  for clause in clauses do
    let voice := match clause with
      | .active .. => false
      | .passive .. => true
    let reading := clause.reading
    let time := if reading.predicate.time == .present then .implicit else reading.predicate.time
    let key := (voice, { reading with
      agent := reading.agent.map Phonology.withoutVowelLength
      patient := Phonology.withoutVowelLength reading.patient
      predicate := { reading.predicate with time } })
    for marked in (if voice then [false] else [false, true]) do
      let words := Voice.render clause marked
      unless Voice.parse words == some clause do
        throw (IO.userError s!"Разбор залога не восстанавливает «{String.intercalate " " words}».")
      let text := String.join words
      let clear := voice || marked
      vowelProfiles ← recordVoiceProfile vowelProfiles (Phonology.withoutVowelLength text) key clear words
      soundProfiles ← recordVoiceProfile soundProfiles (Phonology.withoutSoundLength text) key clear words
      total := total + 1
  IO.println s!"Залог: {total} фраз и {vowelProfiles.readings.size} звуковых профилей без долготы гласных. Совпадения только в кратком активе ({vowelProfiles.ambiguous.size})."
  IO.println s!"Без долготы гласных и согласных: {soundProfiles.readings.size} профилей. Совпадения только в кратком активе ({soundProfiles.ambiguous.size})."
  let mut checked := 0
  let mut marked := 0
  let mut switched := 0
  let mut switchedFromMarked := 0
  let mut optionalMarkers := 0
  for clause in clauses do
    if let .active .. := clause then
      let bare := Voice.render clause
      let ambiguous := soundProfiles.ambiguous.contains (Phonology.withoutSoundLength (String.join bare))
      let selected := Voice.renderConversational clause
      unless Voice.needsPatientMarker clause == ambiguous && Voice.parse selected == some clause do
        throw (IO.userError s!"Правило выбора ас расходится с профилем «{String.intercalate " " bare}».")
      checked := checked + 1
      if ambiguous then marked := marked + 1
      let (alternative, useMarker) := Voice.voiceWithFewerJunctions clause
      if alternative != clause then
        switched := switched + 1
        if ambiguous then switchedFromMarked := switchedFromMarked + 1
      else if useMarker && !ambiguous then optionalMarkers := optionalMarkers + 1
      let spoken := Voice.render alternative useMarker
      unless alternative.reading == clause.reading && Voice.parse spoken == some alternative &&
        !soundProfiles.ambiguous.contains (Phonology.withoutSoundLength (String.join spoken)) do
        throw (IO.userError s!"Вариант с меньшим числом стыков потерял разбор «{String.intercalate " " bare}».")
  IO.println s!"Выбор ас проверен для {checked} активных фраз. Частица нужна в модели для {marked} из них."
  IO.println s!"Пассив уменьшает число стыков в {switched} случаях из {checked}; в {switchedFromMarked} из них ас требуется для ясности актива."
  IO.println s!"Актив с необязательным ас выбран по числу стыков для {optionalMarkers} реплик."

private def checkDeixis (markdown : String) : IO Unit := do
  let grammarRows := (markdown.splitOn "\n").map cells
  let table := grammarRows.dropWhile (· != ["На что указываем", "Рядом", "Вдали"])
  let rows := table.drop 2 |>.takeWhile (!·.isEmpty)
  let roles : List (String × Deixis.Use) :=
    [("Один предмет", .one), ("Несколько предметов", .many), ("Место", .place)]
  require (rows.length == roles.length) "Указательная таблица должна содержать три строки."
  for (row, (expectedLabel, role)) in rows.zip roles do
    let [label, nearby, distant] := row |
      throw (IO.userError "В указательной таблице нужны колонки «Рядом» и «Вдали».")
    require (label == expectedLabel) s!"В указательной таблице ожидается строка «{expectedLabel}»."
    for (cell, distance) in [(nearby, Deixis.Distance.near), (distant, .far)] do
      let some spelling := (cell.splitOn "`")[1]? |
        throw (IO.userError s!"Нет указательной формы в «{cell}».")
      require (Deixis.read spelling == some (distance, role))
        s!"В строке «{label}» ожидается форма «{Deixis.word distance role}»."
      checkDistinctWordSound spelling
  IO.println "Указательные формы: расстояние и назначение сверены с грамматикой."

private def checkConditionals (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Условная связь")
  let rows ← strictTableValues sectionLines.tail 4 fun row => do
    let [connector, kind, exampleText, _] := row | none
    return (← codeWord connector, kind, ← codeWord exampleText)
  let [(plain, _, first), (irrealis, _, second)] := rows |
    throw (IO.userError "Нужны две сопоставимые реплики с условием.")
  require (Logic.readConditional plain == some .openCondition &&
    Logic.readConditional irrealis == some .counterfactual)
    "Союзы условия расходятся со словарём Lean."
  for (marker, kind, utterance) in rows do
    checkDistinctWordSound marker
    let some connector := Logic.readConditional marker |
      throw (IO.userError s!"Неизвестный условный союз «{marker}».")
    let [opening, result] := (speechGroups utterance).filter (!·.isEmpty) |
      throw (IO.userError s!"Ожидаются условие и следствие в «{utterance}».")
    let expected := match connector with
      | .openCondition => "открытое"
      | .counterfactual => "контрфактическое"
    require (opening.head? == some marker && !opening.tail.isEmpty && !result.isEmpty &&
      expected == kind)
      s!"Тип условия или союз в «{utterance}» указан неверно."
  let content (utterance : String) := match speechGroups utterance with
    | opening :: rest => opening.tail :: rest
    | [] => []
  require (content first == content second)
    "Примеры должны различаться только условным союзом."
  IO.println "Условные союзы: реплики сверены с моделью и словарём."

private def checkChoices (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Сколько вариантов подходит")
  let table ← strictTableRows sectionLines.tail 3
  require (table.length == 3) "Таблица выбора должна содержать все три контрольных случая."
  let rows := (markdown.splitOn "\n").map cells
  let inclusive := Logic.Connector.any
  let exclusive := Logic.Connector.one
  require (rows.contains ["Сколько мест посетили", s!"Подходит для `{inclusive.word}`",
    s!"Подходит для `{exclusive.word}`"])
    "Заголовок таблицы выбора расходится с союзами в Lean."
  for connector in [inclusive, exclusive] do
    checkDistinctWordSound connector.word
  let observations ← table.mapM fun row => do
    let [count, anyResult, oneResult] := row |
      throw (IO.userError "В таблице выбора ожидаются три столбца.")
    let some count := count.toNat? |
      throw (IO.userError s!"Не распознано количество в таблице выбора: {count}")
    pure (count, anyResult, oneResult)
  require (observations.map (fun (count, _, _) => count) == [0, 1, 2])
    "В таблице выбора должны быть случаи с нулём, одним и двумя посещёнными местами."
  for (count, anyResult, oneResult) in observations do
    let choices := List.replicate count true ++ List.replicate (2 - count) false
    let expected (connector : Logic.Connector) := if connector.eval choices then "да" else "нет"
    require (anyResult == expected inclusive && oneResult == expected exclusive)
      s!"Ошибка в таблице союзов при числе выбранных мест {count}."
  IO.println "Союзы выбора: таблица маршрутов сверена с логикой."

private def checkCoordination (markdown : String) : IO Unit := do
  let lines := (markdown.splitOn "\n").dropWhile fun line =>
    line.trimAscii.toString != "### Несколько действий одного участника"
  let rows ← strictTableValues lines.tail 3 fun row => do
    let [full, short, _] := row | none
    return (← codeWord full, ← codeWord short)
  require (rows.length == 5) "Нужны все пять примеров с общим подлежащим."
  for (full, short) in rows do
    let words := tokens full
    let some connector := words.findSome? Logic.readConnector |
      throw (IO.userError s!"Не найден союз в «{full}».")
    let some chain := Coordination.parse connector words |
      throw (IO.userError s!"Не разобран полный ряд «{full}».")
    require (Coordination.renderFull connector chain == words &&
      Coordination.parse connector (tokens short) == some chain &&
      Coordination.compact connector chain == tokens short && words != tokens short)
      s!"В «{short}» меняется разбор или порядок действий «{full}»."
    checkSpeechGroup "Подчинительные союзы.md" (tokens short)
  IO.println s!"Общим подлежащим объединено рядов — {rows.length}; слова {(rows.map (fun (full, _) => (tokens full).length)).sum} / {(rows.map (fun (_, short) => (tokens short).length)).sum}."

private def checkDirectives (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "## Побуждение")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [address, full, short] := row | none
    return (← codeWord address, ← codeWord full, ← codeWord short)
  require (rows.length == 3) "Нужны все три примера кратких побуждений."
  for (address, full, short) in rows do
    let some addressee := Directives.readAddressee address |
      throw (IO.userError s!"Неизвестный адресат «{address}».")
    let active := some addressee
    let some clause := Directives.parse active (tokens full) |
      throw (IO.userError s!"Не удалось разобрать побуждение «{full}».")
    let shortened := tokens short
    require (Directives.parse active shortened == some clause && Directives.compact active clause == shortened)
      s!"«{short}» не сохраняет разбор «{full}» для адресата «{address}»."
  IO.println s!"Проверены примеры побуждений ({rows.length}). Адресат и действие сохраняются."

open MorphemeSemantics in
private def checkProductiveReadings : IO Unit := do
  let generated := generatedMeaningForms ++ twoSuffixMeaningForms ++ affectionateMeaningForms
  for (word, expected) in generated do
    require (decide (analyses word = [expected]))
      s!"«{word}» не восстанавливает единственное исходное дерево морфем."
  let nouns := (Morphology.nouns ++ (generated.filterMap fun (word, expected) =>
    if expected.1 == .noun then some word else none)).eraseDups
  for word in nouns do
    let some noun := Morphology.readNounForm word |
      throw (IO.userError s!"Не разобрано имя «{word}».")
    require (noun.word == word && Voice.isParticipant word)
      s!"Не восстановлен участник «{word}»."
    let phrase : Morphology.NounPhrase := ⟨[], noun⟩
    let want : YesNoQuestions.Predicate := .modal
      ⟨.listener, .desire, false, .neutral, .implicit, false, .noun phrase⟩
    let haveItem : YesNoQuestions.Predicate := .possession
      ⟨.listener, false, .neutral, .implicit, false, phrase⟩
    for (verb, expected) in [("ми", want), ("сум", haveItem)] do
      let question := ["а", verb, word, "эм"]
      require (YesNoQuestions.diagnose question == .unique ⟨expected, .neutral⟩)
        s!"Неоднозначная или потерянная форма «{String.intercalate " " question}»."
  IO.println s!"Словообразование: {generated.length} путей, {nouns.length} разных имён в двух вопросах."
  -- Search only pairs that can actually join into a noun, then check both parses.
  require (nouns == ModalSpeech.nouns) "Списки имён для пробы не совпадают."
  let mut vowelOnly := 0
  let mut exact := 0
  let mut reduced := 0
  let mut needsFrame := 0
  let mut witness := false
  let profiles := nouns.map fun n => (n, Phonology.withoutSoundLength n)
  for verb in Morphology.verbs do
    for obj in nouns do
      let joined := verb ++ obj
      let sound := Phonology.withoutSoundLength joined
      for (noun, profile) in profiles do
        if sound != profile then continue
        let bare := ["а", "ми", verb, obj]
        let some action := Modality.parse bare | continue
        let some item := Modality.parse ["а", "ми", noun] |
          throw (IO.userError s!"Не разобрано желание «{noun}».")
        let .action (.simple simple) := action.complement |
          throw (IO.userError s!"Ожидалось действие «{bare}».")
        let some proposed := ModalSpeech.suggest simple |
          throw (IO.userError s!"Нет различимого чтения «{bare}».")
        let clear := ["а", "ми", verb, Voice.patientMarker, obj]
        let some marked := Modality.parse clear |
          throw (IO.userError s!"Не разобран вариант с явным дополнением «{clear}».")
        require (action.formula != item.formula && marked.formula == action.formula &&
          marked.canonical? == some clear)
          s!"Изменилась формула при добавлении маркера в «{bare}»."
        let collision := fun words => profiles.find? fun entry =>
          entry.2 == Phonology.withoutSoundLength (String.join words)
        if let some other := collision [verb, Voice.patientMarker, obj] then
          let body := ["тэ", verb, obj, "эт"]
          let some framed := Modality.parse (["а", "ми"] ++ body) |
            throw (IO.userError s!"Не разобрана рамка «{body}».")
          require (framed.formula == action.formula && (collision body).isNone && proposed == body)
            s!"Рамка не устраняет столкновение «{bare}» с «{noun}»."
          IO.println s!"Требуется рамка: {verb} {obj} / {noun}, с ас / {other.1}."
          needsFrame := needsFrame + 1
        else
          require (proposed == [verb, Voice.patientMarker, obj]) s!"Лишняя рамка «{bare}»."
        if Phonology.withoutVowelLength joined == Phonology.withoutVowelLength noun then
          vowelOnly := vowelOnly + 1
        if noun == joined then exact := exact + 1
        if verb == "пи" && obj == "ур" && noun == "пиур" then witness := true
        reduced := reduced + 1
  require witness "Пропущено совпадение «пиур» / «пи ур»."
  IO.println s!"Желание имени или действия: {exact} совпадений без границ, {vowelOnly} без долготы гласных, {reduced} без любой долготы, из них {needsFrame} требуют рамки."

private def checkModalClocks : IO Unit := do
  let operators : List Modality.Operator := [.desire, .ability, .permission, .obligation, .attempt]
  let read (words : List String) : IO Modality.Formula := do
    let some clause := Modality.parse words | throw (IO.userError s!"Нет разбора «{words}».")
    require (clause.canonical? == some words) s!"Изменилась запись «{words}»."
    return clause.formula
  let mut checked := 0
  for op in operators do
    for parent in [Syntax.Time.implicit, .past, .present, .future] do
      let introWords := ["и", op.word] ++ parent.words
      let shared ← read (introWords ++ ["нум"])
      let inherited ← read (introWords ++ ["тэ", "нум", "эт"])
      let independent ← read (introWords ++ ["тэ", "и", "нум", "эт"])
      let now ← read (introWords ++ ["нум", "лэ"])
      require (shared == inherited && independent == now &&
          ((shared == now) == (parent.resolved == .present)))
        s!"Потеря привязки времени в «{introWords}»."
      let nested ← read (introWords ++ ["тэ", "нум", "на", "тэ", "и", "ву", "эт", "эт"])
      let explicitWord ← read (introWords ++ ["тэ", "нум", "на", "ву", "лэ", "эт"])
      require (nested == explicitWord) s!"Смена времени соседнего действия в «{introWords}»."
      for (adverb, particle) in [("лоло", "ло"), ("лэлэ", "лэ"), ("лулу", "лу")] do
        let alone ← read (introWords ++ ["нум", adverb])
        let both ← read (introWords ++ ["нум", particle, adverb])
        require (alone == both) s!"Наречие не задаёт время в «{introWords} {adverb}»."
        for other in ["ло", "лэ", "лу"] do
          if other != particle then
            require (Modality.parseCandidates (introWords ++ ["нум", other, adverb])).isEmpty
              s!"Приняты несовместимые указания времени «{other} {adverb}»."
      checked := checked + 1
  IO.println s!"Время зависимого действия: {checked} контекстов, 3 наречия и независимая вложенная группа."

private def checkModalRoundtrips : IO Unit := do
  let operators : List Modality.Operator := [.desire, .ability, .permission, .obligation, .attempt]
  for phrase in ["а ми му ил куа киур эм", "а ми му ил куа киурам эм", "а ми пиур эм",
      "а ми пи ас ур эм", "а ми пи ур эм", "а ми та саам эм", "а ми тэ та саам эт эм"] do
    let words := phrase.splitOn " "
    let .unique question := YesNoQuestions.diagnose words |
      throw (IO.userError s!"Нет единственного чтения «{phrase}».")
    require (question.render == words) s!"Изменилась запись «{phrase}»."
    checkSpeechGroup "Вопрос о действии или имени" words
  let mut count := 0
  for operator in operators do
    for outer in [[], ["ли"]] do
      for inner in [[], ["ли"]] do
        for phase in [[], ["тиа"], ["нэо"]] do
          for time in [[], ["ло"], ["лэ"], ["лу"]] do
            for (verb, tail) in [("ки", ["куа", "тив"]), ("му", ["ил", "куа", "а"]),
                ("кэ", ["ил", "эн", "а"]), ("пи", ["киурам"]), ("нум", ["ил"])] do
              for aspect in [[], ["ка"], [verb]] do
                let body := inner ++ phase ++ [verb] ++ time ++ aspect ++ tail
                let words := ["и"] ++ outer ++ [operator.word] ++ body
                let some clause := Modality.parse words |
                  throw (IO.userError s!"Нет разбора «{words}».")
                require (clause.canonical? == some words && clause.negative == !outer.isEmpty &&
                  clause.operator == operator) s!"Изменение модальной фразы «{words}»."
                let framed := ["и"] ++ outer ++ [operator.word, "тэ", "и"] ++ body ++ ["эт"]
                let some other := Modality.parse framed |
                  throw (IO.userError s!"Нет разбора рамки «{framed}».")
                require (other.canonical? == some framed && other.formula == clause.formula)
                  s!"Рамка изменила формулу «{words}»."
                count := count + 1
    for tail in [["нум", "ла"], ["о"], ["нум", "куа"], ["нум", "на"], ["му", "ил", "эн"],
        ["ки", "куа", "тив", "куа", "там"], ["нум", "ил", "ил"]] do
      for body in [tail, ["тэ"] ++ tail ++ ["эт"], ["тэ", "о", "ми", "тэ"] ++ tail ++ ["эт", "эт"]] do
        let words := ["а", operator.word] ++ body
        require (YesNoQuestions.parseCandidates words).isEmpty s!"Ложное принятие «{words}»."
  IO.println s!"Модальность: {count} пар с общей и явной ролью, 105 отрицательных проб."

private def checkNestedModalSpeech : IO Unit := do
  let operators : List Modality.Operator := [.desire, .ability, .permission, .obligation, .attempt]
  let mut checked := 0
  for outer in operators do
    for inner in operators do
      let phrase := ["и", outer.word, "тэ", "а", inner.word, "ки", "эт"]
      let some clause := Modality.parse phrase |
        throw (IO.userError s!"Не разобрана вложенная модальность «{String.intercalate " " phrase}».")
      let nestedOperator := match clause.complement with
        | .action (.embedded child) =>
          match child.formula with
          | .time .present (.phase .neutral (.modal operator .listener _)) => some operator
          | _ => none
        | _ => none
      let question := phrase ++ [Particles.Question.neutral.word]
      require (clause.subject == .speaker && clause.operator == outer &&
        nestedOperator == some inner &&
        (YesNoQuestions.parseCandidates phrase).length == 1 &&
        (YesNoQuestions.parse question).isSome)
        s!"В «{String.intercalate " " phrase}» потерялась область оператора или уникальность вопроса."
      checkSpeechGroup "Модальность.md" phrase
      checkSpeechGroup "Модальность.md" question
      checked := checked + 1
  IO.println s!"Вложенная модальность: структурно и синтетически проверено {checked} пар операторов."

private def checkNewRoot (root : String) (family : List String)
    (syllables : Nat := 2) (closedSyllables : Nat := 0)
    (expectedSplits : List (String × String) := []) : IO Unit := do
  let known := Morphology.reservedForms.eraseDups
  require (family.contains root && family.all known.contains && Phonology.syllableCount root == syllables &&
    Phonology.closedSyllableCount root == closedSyllables)
    s!"«{root}» или производные отсутствуют в словаре либо расходится слоговая структура."
  let oldProfiles := (known.filter (!family.contains ·)).map Phonology.withoutSoundLength
  for form in family do
    require (!oldProfiles.contains (Phonology.withoutSoundLength form))
      s!"«{form}» совпадает с прежней формой без долготы."
  let rootProfile := Phonology.withoutSoundLength root
  let shortProfiles := oldProfiles.filter (fun form => form.length ≤ rootProfile.length)
  let splits := (shortProfiles.eraseDups.flatMap fun left =>
    shortProfiles.eraseDups.filterMap fun right =>
      if Phonology.withoutSoundLength (left ++ right) == rootProfile then
        some (left, right) else none)
  require (splits.length == expectedSplits.length && splits.all expectedSplits.contains)
    s!"«{root}»: изменились двухсловные совпадения без долготы и границы слов: {repr splits}."
  IO.println s!"{root}: {family.length} форм без однословных совпадений; двухсловные профили: {repr splits}."

private def profileSplits (profile : String) : List (String × String) :=
  let sounds := profile.toList
  let splitAt i j := (String.ofList (sounds.take i), String.ofList (sounds.drop j))
  -- A boundary either falls between sounds or shares one sound that lost its duration.
  (List.range' 1 (sounds.length - 1)).map (fun i => splitAt i i) ++
    (List.range sounds.length).map (fun i => splitAt (i + 1) i)

private def matchesWords (known : Std.HashSet String) (profile : String) : Nat → Bool
  | 0 => false
  | 1 => known.contains profile
  | n + 2 => (profileSplits profile).any fun (left, right) =>
    known.contains left && matchesWords known right (n + 1)

private def checkRestrictions (grammar : String) : IO Unit := do
  let marker := Restriction.marker
  checkNewRoot marker [marker] (syllables := 1)
  for noun in ["бэ", "мон"] do
    checkNewRoot noun [noun, Morphology.attach noun "ам", Morphology.affectionateForm noun]
      1 (if noun == "мон" then 1 else 0)
  require (!Morphology.reservedForms.contains "бэло" && marker == "бу")
    "В активном словаре должна остаться только новая форма ограничения."
  let known := Morphology.reservedForms.filter (· != marker)
  let profiles : Std.HashSet String := .ofList (known.map Phonology.withoutSoundLength)
  require (!matchesWords profiles (Phonology.withoutSoundLength marker) 3)
    "Бу совпадает с цепочкой из трёх слов при потере границ и долготы."
  require (known.all (fun word => word.toList.getLast? != marker.toList.head?))
    "Бу образует стык одинаковых согласных с проверенной словарной формой."
  let sectionLines := (grammar.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Только одна группа")
  let lines := sectionLines.tail.takeWhile (!·.startsWith "#")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [exampleText, expected, _] := row | none
    return (← codeWord exampleText, expected)
  require (rows.map Prod.snd == ["исполнитель", "предмет", "получатель", "источник", "действие", "исполнитель"])
    "В таблице бу должны быть все области действия и пример с отрицанием."
  for (exampleText, expected) in rows do
    let words := tokens exampleText
    let some reading := Restriction.parse words |
      throw (IO.userError s!"«{exampleText}» не читается с бу.")
    require (reading.scope.map Restriction.Scope.name == some expected &&
      reading.event.negative == words.contains "ли" &&
      Restriction.render reading == some words)
      s!"«{exampleText}» меняет область действия, отрицание или порядок слов."
    checkSpeechGroup "Фразы с бу" words
  let questions := lines.flatMap (fun line => codeSpans (line.splitOn "`"))
    |>.filter (fun text => text.contains '?' && (spokenTokens text).contains marker)
  let [questionText] := questions | throw (IO.userError "Нужен один вопрос с бу в примерах.")
  let question := spokenTokens questionText
  require (question.getLast? == some "эм") "Вопрос с бу должен заканчиваться на эм."
  let read := Restriction.parse question.dropLast
  require (read.bind Restriction.Reading.scope == some .item)
    "В вопросе-предложении бу должно ограничивать предмет."
  checkSpeechGroup "Вопрос с бу" question
  IO.println s!"Бу: проверены {rows.length} утверждений и один вопрос из грамматики."

private def checkRestrictionProfiles : IO Unit := do
  let arrangements : List (Option Syntax.Person × Option Syntax.Person) :=
    (none, none) :: personalPronouns.flatMap fun person =>
      [(some person, none), (none, some person), (some person, some .speaker)]
  let joinsMarker (boundary : String × String) :=
    boundary.1 == Restriction.marker || boundary.2 == Restriction.marker
  let mut seen : Std.HashSet String := {}
  let mut marked := 0
  for actor in personalPronouns do
    for item in [TransferAnswers.Item.water, .food] do
      for action in [TransferAnswers.Action.take, .give] do
        for time in [Syntax.Time.past, .present, .future] do
          for negative in [false, true] do
            for (source, recipient) in arrangements do
              let event : Restriction.Event := ⟨actor, negative, .neutral, action, time, false,
                item, source, recipient⟩
              let base := (Restriction.render ⟨event, none⟩).getD []
              let scopes : List (Option Restriction.Scope) := [none, some .actor, some .action, some .item] ++
                (source.toList.map fun _ => some .source) ++ (recipient.toList.map fun _ => some .recipient)
              for scope in scopes do
                let reading : Restriction.Reading := ⟨event, scope⟩
                let some words := Restriction.render reading |
                  throw (IO.userError "Бу пропало после явно названной группы.")
                require (Restriction.parse words == some reading && words.length == base.length +
                  (if scope.isSome then 1 else 0))
                  s!"Неверное восстановление или длина фразы «{String.intercalate " " words}»."
                let profile := Phonology.withoutSoundLength (String.join words)
                require (!seen.contains profile &&
                  !(sharedVowelBoundaries words).any joinsMarker &&
                  !(Phonology.sharedConsonantBoundaries words).any joinsMarker)
                  s!"Совпадение или новый стык во фразе «{String.intercalate " " words}»."
                checkSpeechGroup "Фразы с бу" words
                seen := seen.insert profile
                if scope.isSome then marked := marked + 1
  IO.println s!"Бу в передаче: {marked} фраз с ограничением, {seen.size - marked} без него, все профили различны."

private def checkAffection (grammar : String) : IO Unit := do
  let adjective := "мэли"
  let degrees := [adjective, Morphology.superlative adjective]
  let family := degrees ++ (["ал", "у", "алам"].map (Morphology.attach adjective))
  require (["ви там", "мэли там", "мэли ир, и мил а."].all (fun phrase => grammar.contains ("`" ++ phrase ++ "`")))
    "Не совпадают примеры ласкового прилагательного."
  checkNewRoot adjective family
  let eye := "пэ"
  checkNewRoot eye [eye, Morphology.attach eye "ам", Morphology.affectionateForm eye]
    (syllables := 1) (closedSyllables := 0)
  let nicknameLines := sectionLines grammar "### Ласковые прозвища"
  let rows ← strictTableValues nicknameLines 3 fun row => do
    let [base, address, syllables] := row | none
    let noun ← (tokens base).head?.bind codeWord
    let nickname ← (tokens address).head?.bind codeWord
    return (noun, nickname, syllables)
  require (rows.length == 8 && (rows.map (·.1)).eraseDups.length == rows.length)
    "В справочнике должны быть разные примеры ласковых прозвищ."
  for (noun, nickname, syllables) in rows do
    require (Morphology.readAffectionateAddress [nickname] == some noun &&
        syllables.replace "·" "" == nickname &&
        (syllables.splitOn "·").length == Phonology.syllableCount nickname)
      s!"Неверная основа или число слогов у «{nickname}»."
  let examples := nicknameLines.flatMap (fun line => codeSpans (line.splitOn "`"))
    |>.filter (·.contains ',')
  let (phrases, contrast) := examples.splitAt 3
  let pair := contrast.map fun phrase => (speechGroups phrase).filter (!·.isEmpty)
  let walk := ["ила", "мо", "ки"]
  require (pair == [[["арун"], walk], [["арилун"], walk],
      [["мэли", "ари"], walk], [["мэли", "ар"], walk]])
    "Нужны обращения к солнцу и звезде с тем же приглашением."
  let heard := fun phrase => Phonology.withoutSoundLength (String.join (spokenTokens phrase))
  let [sun, star, longStar, longSun] := contrast.map heard |
    throw (IO.userError "Для сопоставления нужны четыре приглашения.")
  require (sun != star && longStar == longSun && longSun == "мэлиариламоки")
    "Проверь стык с начальным и в приглашении."
  require (phrases.length == 3) "В блоке ласковых реплик должны быть три фразы."
  let addressed ← phrases.mapM fun phrase => do
    let [address, message] := (speechGroups phrase).filter (!·.isEmpty) |
      throw (IO.userError s!"Неверно разделены ласковое обращение и реплика «{phrase}».")
    let some noun := Morphology.readAffectionateAddress address |
      throw (IO.userError s!"Не разобрано ласковое обращение «{String.intercalate " " address}».")
    pure (noun, message)
  require (addressed == [("ну", ["и", "мил", "а"]), ("вим", ["мо", "но"]),
      ("ари", ["ила", "мо", "ки"])])
    "Изменились прозвища или содержание ласковых реплик."
  for (_, message) in addressed do
    checkSpeechGroup "Ласковые реплики" message
    require (message.all Morphology.nonAffectionateForms.contains &&
        (sharedVowelBoundaries message).isEmpty &&
        (Phonology.sharedConsonantBoundaries message).isEmpty)
      s!"Проверь слова и стыки в «{String.intercalate " " message}»."
  IO.println s!"Ласковые обращения: {Morphology.affectionateForms.length} форм короче на один слог, {rows.length} примеров и {addressed.length} реплики."

private def checkRepetitions (numbers modality questions : String) : IO Unit := do
  let family := Morphology.repetitionForms
  let wordProfile := Phonology.withoutSoundLength
  let known := Morphology.reservedForms.eraseDups
  let earlier : Std.HashSet String := .ofList ((known.filter (!family.contains ·)).map wordProfile)
  require (family.all known.contains && (family.map wordProfile).eraseDups.length == family.length)
    "Повторы должны однообразно кодировать числительное и вопрос."
  for form in family do
    require (!(matchesWords earlier (wordProfile form) 1 || matchesWords earlier (wordProfile form) 2))
      s!"Счёт «{form}» совпадает с прежней формой или сочетанием двух слов."
  let examples ← strictTableValues (sectionLines numbers "## Сколько раз") 2 fun row => do
    let [first, quantity] := row | none
    let text ← codeWord first
    return (tokens text, ← (quantity.replace " " "").toNat?)
  require (examples.length == 5 && examples.all (fun (parts, number) =>
      Repetitions.parse parts == some number && Repetitions.spell number == parts))
    "Таблица числа повторений расходится с Lean."
  let attemptExamples ← strictTableValues (sectionLines modality "### Сколько было попыток") 2 fun row => do
    let [first, _] := row | none
    codeWord first
  let countedAttempts ← attemptExamples.mapM fun phrase => do
    let parts := tokens phrase
    let some reading := Repetitions.parseAttempt parts |
      throw (IO.userError s!"Не разобран пример счёта попыток «{phrase}».")
    pure (reading.attempts, reading.targetOccurrences)
  require (countedAttempts == [(some 2, none), (none, some 1), (some 2, some 1)])
    "Примеры счёта попыток меняют область действия."
  let question := (questions.splitOn "\n").flatMap (fun line => codeSpans (line.splitOn "`")) |>.find?
    (fun exampleText => exampleText.startsWith (Repetitions.questionWord ++ " "))
  require ((question.bind (Repetitions.parseMovementQuestion ∘ spokenTokens)).isSome)
    "Вопрос о повторениях не читается."
  IO.println s!"Счёт повторений: {family.length} форм, {examples.length} примеров числа и {countedAttempts.length} примера области действия."

private def checkRepetitionProfiles : IO Unit := do
  let times : List Syntax.Time := [.past, .present, .future]
  let clauses := (movementPhrases times).filter fun clause =>
    clause.phase == .neutral && (clause.spatial == none || clause.spatial == some (.direction, .garden))
  let numbers := List.range 11 ++ [21, 202, 10_000_002]
  let mut profiles : Std.HashMap String (Syntax.Phrase × Nat) := {}
  let mut checked := 0
  for clause in clauses do
    let subject := clause.person.clearWord
    let negative := if clause.negative then ["ли"] else []
    let body := (Syntax.render { clause with negative := false }).tail
    for number in numbers do
      let words := [subject] ++ negative ++ Repetitions.spell number ++ body
      require (Repetitions.parseMovement words == some (clause, some number))
        s!"Счёт меняет действие в «{String.intercalate " " words}»."
      let profile := Phonology.withoutSoundLength (String.join words)
      if let some previous := profiles[profile]? then
        require (previous == (clause, number)) s!"Сливаются реплики со счётом «{String.intercalate " " words}»."
      else
        profiles := profiles.insert profile (clause, number)
      checkSpeechGroup "Фразы со счётом повторений" words
      checked := checked + 1
  IO.println s!"Повторения в модели движения: {checked} фраз, {profiles.size} разных профилей."

private def checkRecurrence (adverbs modality : String) : IO Unit := do
  let root := Repetitions.againWord
  -- The approved root ро creates two lexical splits. Keep them explicit;
  -- checkNamedPreferences still requires disjoint complete predicate profiles.
  checkNewRoot root [root] (expectedSplits := [("ро", "лу"), ("ро", "олу")])
  let movementExamples ← strictTableValues (sectionLines adverbs "### Снова и всё ещё") 2 fun row => do
    let [written, _] := row | none
    codeWord written
  let movementRows := movementExamples.filter (fun phrase => (tokens phrase).contains root)
  let rows ← movementRows.mapM fun phrase => do
    let some (movement, modifiers) := Repetitions.parseModifiedMovement (tokens phrase) |
      throw (IO.userError s!"Не разобран пример повторного действия «{phrase}».")
    pure (movement.time, movement.negative, modifiers.again)
  require (rows == [(.past, false, true), (.future, false, true), (.future, true, true)] &&
      adverbs.contains "`и ки ки`")
    "В примерах со словом «снова» перепутаны время, отрицание или продолжение."
  let attemptExamples ← strictTableValues (sectionLines modality "### Ещё одна попытка") 2 fun row => do
    let [written, _] := row | none
    codeWord written
  let attempts ← attemptExamples.mapM fun phrase => do
    let some reading := Repetitions.parseModifiedAttempt (tokens phrase) |
      throw (IO.userError s!"Не разобран пример повторной попытки «{phrase}».")
    pure (reading.attempts.again, reading.target.again, reading.clause.target.person)
  require (attempts == [(true, false, .speaker), (false, true, .speaker), (false, true, .listener)])
    "Область действия «снова» в примерах попытки расходится с разбором."
  let invitation := (modality.splitOn "\n").flatMap (fun line => codeSpans (line.splitOn "`")) |>.find?
    (fun phrase => phrase.startsWith ("ила " ++ root ++ " "))
  let some invitation := invitation | throw (IO.userError "Не найдена реплика с предложением повторить попытку.")
  let [proposal, condition] := (speechGroups invitation).filter (!·.isEmpty) |
    throw (IO.userError "Не разделены предложение повторить попытку и условие.")
  let first :: rest := proposal | throw (IO.userError "Не читается предложение повторить попытку.")
  require ((Repetitions.parseModifiedAttempt proposal).map
      (fun reading => (reading.attempts.again, reading.clause.head.person, reading.clause.head.time)) ==
      some (true, .inclusive, .future) &&
    Preference.parse (some ⟨first, rest⟩) condition == some (.one, ⟨first, rest⟩))
    "В приглашении повторить попытку изменились участники, время или выбор собеседника."

private def checkRecurrenceProfiles : IO Unit := do
  let clauses := movementPhrases [.implicit, .past, .present, .future]
  let wordProfile (words : List String) := Phonology.withoutSoundLength (String.join words)
  let subjectAndNegation (clause : Syntax.Phrase) :=
    clause.person.clearWord :: if clause.negative then ["ли"] else []
  let body (clause : Syntax.Phrase) := (Syntax.render {clause with negative := false}).tail
  let count := Repetitions.spell 2
  let original : Std.HashSet String := .ofList <| clauses.flatMap fun clause =>
    [wordProfile (subjectAndNegation clause ++ body clause), wordProfile (subjectAndNegation clause ++ count ++ body clause),
      wordProfile (Syntax.render clause)]
  let continuing : Std.HashSet String := .ofList <|
    (clauses.filter (fun clause => clause.phase == .neutral && !clause.result)).map fun clause =>
      wordProfile (subjectAndNegation clause ++ [clause.travel.word] ++ clause.time.words ++
        [clause.travel.word] ++ Syntax.spatialWords clause.spatial)
  let mut profiles : Std.HashMap String (Syntax.Phrase × Repetitions.Modifiers) := {}
  let mut checked := 0
  for clause in clauses do
    for number in [none, some 2] do
      let group := (number.map Repetitions.spell).getD []
      let words := subjectAndNegation clause ++ group ++ [Repetitions.againWord] ++ body clause
      let expected : Syntax.Phrase × Repetitions.Modifiers := (clause, ⟨number, true⟩)
      let profile := wordProfile words
      require (Repetitions.parseModifiedMovement words == some expected)
        s!"«{String.intercalate " " words}» меняет действие или число повторов."
      require (!original.contains profile && !continuing.contains profile)
        s!"«{String.intercalate " " words}» сливается с прежней репликой о движении."
      if let some previous := profiles[profile]? then
        require (previous == expected) s!"Повторения сливаются в «{String.intercalate " " words}»."
      else
        profiles := profiles.insert profile expected
      checkSpeechGroup "Новый случай действия" words
      checked := checked + 1
  IO.println s!"Ролу: {checked} фраз, {profiles.size} разных профилей; {original.size} обычных и {continuing.size} продолжительных для сравнения."

private def checkRepeatQuestions (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Ещё раз")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [action, short, full] := row | none
    return (← codeWord action, ← codeWord short, ← codeWord full)
  require (rows.length == 8) "В разделе «Ещё раз» нужны вопросы о движении и передаче."
  let mut saved := 0
  for (action, short, full) in rows do
    let some reference := Dialogue.Clause.parse (tokens action) |
      throw (IO.userError s!"Не читается контекст «{action}».")
    let some expected := RepeatQuestions.parse [] (tokens full) |
      throw (IO.userError s!"Не читается полный вопрос «{full}».")
    let ambiguous := [reference, .movement ⟨.speaker, false, .neutral, .move, .present, false, none⟩]
    require (RepeatQuestions.compact [reference] expected == tokens short &&
      RepeatQuestions.parse [reference] (tokens short) == some expected &&
      (RepeatQuestions.parse [] (tokens short)).isNone &&
      (RepeatQuestions.parse ambiguous (tokens short)).isNone)
      s!"«{short}» не восстанавливает «{full}» или допускает неясный контекст."
    saved := saved + ((tokens full).length - (tokens short).length)
  IO.println s!"Короткие вопросы о повторе: {rows.length} примеров, сэкономлено {saved} слов."

private def checkRepeatProfiles (label : String) (contexts : List Dialogue.Clause) : IO Unit := do
  let times : List Syntax.Time := [.past, .present, .future]
  let mut count := 0
  let mut saved := 0
  for reference in contexts do
    let mut profiles : Std.HashSet String := {}
    for time in times do
      for negative in [false, true] do
        let expected := reference.withTimeAndPolarity time negative
        let full := RepeatQuestions.full expected
        let short := RepeatQuestions.compact [reference] expected
        let profile := Phonology.withoutSoundLength (String.join short)
        require (RepeatQuestions.parse [] full == some expected &&
          RepeatQuestions.parse [reference] short == some expected &&
          short.length == 2 + (if negative then 1 else 0) + (if time == reference.time then 0 else 1) &&
          !profiles.contains profile && (sharedVowelBoundaries short).isEmpty)
          s!"В контексте «{String.intercalate " " reference.render}» короткий вопрос «{String.intercalate " " short}» меняет разбор, длину или звук."
        checkSpeechGroup "Короткий вопрос о повторе" short
        profiles := profiles.insert profile
        count := count + 1
        saved := saved + (full.length - short.length)
  IO.println s!"Вопросы о повторе в модели {label}: {count} фраз, сэкономлено {saved} слов."

private def checkRepeatQuestionProfiles : IO Unit := do
  let contexts := (movementPhrases [.past, .present, .future]).filter fun clause =>
    clause.spatial == none || clause.spatial == some (.location, .garden)
  checkRepeatProfiles "движения" (contexts.map .movement)
  for context in contexts do
    let other := {context with person := if context.person == .listener then .speaker else .listener}
    require (RepeatQuestions.compact [.movement context] (.movement other) ==
      RepeatQuestions.full (.movement other)) "В вопросе с другим исполнителем пропущено подлежащее."

private def checkQuantifiedRepeatQuestions (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "#### Повтор с квантором")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [reference, short, full] := row | none
    return (← codeWord reference, ← codeWord short, ← codeWord full)
  require (rows.length == 5) "Нужно пять примеров повторных вопросов с кванторами."
  for (reference, short, full) in rows do
    let some before@(.quantified _) := Dialogue.Clause.parse (tokens reference) |
      throw (IO.userError s!"Не разобран контекст «{reference}».")
    let some after@(.quantified _) := RepeatQuestions.readFullClause (tokens full) |
      throw (IO.userError s!"Не разобран вопрос «{full}».")
    require (RepeatQuestions.recover [before] (tokens short) == some (RepeatQuestions.resolved after) &&
      RepeatQuestions.compact [before] after == tokens short)
      s!"В «{short}» меняются группы, область отрицания, совместность или время."
    for form in [short, full] do
      checkSpeechGroup "Повтор с квантором" (tokens form)

  let arguments (quantities : List Quantifiers.Quantity) (named : String) :=
    Quantifiers.Argument.named named :: quantities.flatMap fun quantity =>
      [.quantified quantity "ир" false, .quantified quantity "ир" true]
  let agents := arguments [.participation .all, .participation .each, .some] "а"
  let patients := arguments [.participation .all, .some] "ти"
  let times := [Syntax.Time.past, .present, .future]
  let mut checked := 0
  let mut saved := 0
  for passive in [false, true] do
    for agent in agents do
      for patient in patients do
        let groupings := match agent with
          | .quantified (.participation .all) _ _ => [false, true]
          | _ => [false]
        for jointly in groupings do
          for verb in [Voice.Verb.see, .build] do
            for start in [Syntax.Time.implicit, .past, .future] do
              for oldPolarity in [false, true] do
                let phase := if verb == .see then Syntax.Phase.neutral
                  else if oldPolarity then .starts else .stops
                let clause : Quantifiers.Clause := ⟨passive, agent, patient,
                  ⟨verb, oldPolarity, phase, start, false, none⟩, jointly⟩
                let context : Dialogue.Clause := .quantified clause
                require (Dialogue.Clause.parse context.render == some context)
                  "Исходное действие должно сохранять порядок участников."
                let different : Dialogue.Clause := .quantified { clause with patient := .named "там" }
                require (RepeatQuestions.compact [context] different == RepeatQuestions.full different)
                  "При смене предмета нужно назвать его в вопросе."
                for time in times do
                  for negative in [false, true] do
                    let wanted : Dialogue.Clause := .quantified { clause with predicate :=
                      { clause.predicate with time, negative } }
                    let expected : PolarityAnswers.QuestionedAction := .event wanted true none
                    let full := RepeatQuestions.full wanted
                    let short := RepeatQuestions.compact [context] wanted
                    let expectedTime := if start.resolved == time.resolved then Syntax.Time.implicit else time
                    require (RepeatQuestions.readFullClause full == some wanted &&
                      short == RepeatQuestions.short negative expectedTime && short.length < full.length &&
                      RepeatQuestions.recover [context] short == some wanted &&
                      (RepeatQuestions.recover [] short).isNone &&
                      RepeatQuestions.recover [context, context] short == some wanted &&
                      Voice.junctionCount short == 0)
                      "Короткий вопрос должен восстанавливать исходную область действия без стыков."
                    for marker in [Particles.Question.neutral, .biased .confirm, .biased .deny] do
                      require (PolarityAnswers.readQuestionedAction [] (full.dropLast ++ [marker.word]) == some expected &&
                        PolarityAnswers.readQuestionedAction [context] (short.dropLast ++ [marker.word]) == some expected)
                        "Полный и короткий вопросы должны допускать один и тот же ответ."
                    checked := checked + 1
                    saved := saved + (full.length - short.length)

  for wrong in ["ам ролу ир пи ти эм", "ам ир ролу ли пи ти эм", "ам ир пи ти ролу эм"] do
    require ((RepeatQuestions.readFullClause (tokens wrong)).isNone)
      s!"В «{wrong}» повтор разрывает группу или меняет позицию отрицания."
  let affirmative := RepeatQuestions.readFullClause (tokens "ам ир ролу пи ти эм")
  require (affirmative.isSome &&
    RepeatQuestions.readFullClause (tokens "ли ли ам ир ли ли ролу пи ти эм") == affirmative)
    "Двойное отрицание в группе и у глагола должно читаться по отдельности."
  let yesNo := PolarityAnswers.readQuestionedAction [] (tokens "ам ир ролу пи лу ти эм")
  let answer := PolarityAnswers.readAgreement yesNo ["ли"]
  let spelled := answer.bind ConditionalReplies.anchor
  require (spelled.map Preference.Action.words == some (tokens "ли ам ир ролу пи лу ти"))
    "Отказ на весь вопрос должен отрицать первый квантор и сохранять ролу."
  IO.println s!"Повтор с кванторами: {rows.length} примеров, {checked} сокращений, убрано слов — {saved}."

private def checkContinuingQuestions (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "### Всё ещё?")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [reference, short, full] := row | none
    return (← codeWord reference, ← codeWord short, ← codeWord full)
  require (rows.length == 6) "Нужно шесть примеров короткого вопроса о продолжении."
  for (reference, short, full) in rows do
    let some before := Dialogue.Clause.parse (tokens reference) |
      throw (IO.userError s!"Не разобран контекст «{reference}».")
    let some after := RepeatQuestions.readContinuingClause (tokens full) |
      throw (IO.userError s!"Не разобран вопрос «{full}».")
    require (RepeatQuestions.continuingFull after == tokens full &&
      RepeatQuestions.compactContinuing [before] after == tokens short &&
      RepeatQuestions.parseContinuing [before] (tokens short) == some (RepeatQuestions.resolved after))
      s!"«{short}» должно сохранять продолжение, группы, отрицание и время."
    for form in [short, full] do
      checkSpeechGroup "Вопрос о продолжении" (tokens form)

  let contexts := [
    "а ки ин тив", "ила роки куа там", "инэ ру эн тив", "а тиа ки ин тив", "у нэо ру",
    "у му ил куа о", "о кэ ил эн а", "у бу му ил эн и куа о", "а кэ ил бу эн о",
    "ам ир пи ти", "иам там сэ пи рэн ам ир", "ли ам ир мил а", "о сэ мил рэн нэ ир",
    "ам ир ко там наау", "там сэ ко рэн мэви ир", "иам ир ли пи нэ там"]
  let times := [Syntax.Time.past, .present, .future]
  let mut checked := 0
  let mut shortened := 0
  let mut retainedCount := 0
  let mut saved := 0
  for text in contexts do
    let some original := Dialogue.Clause.parse (tokens text) |
      throw (IO.userError s!"Не разобрано «{text}».")
    for start in .implicit :: times do
      let context := original.withTimeAndPolarity start original.negative
      for time in times do
        let expectedTime := if start.resolved == time.resolved then Syntax.Time.implicit else time
        for negative in [false, true] do
          let wanted := context.withTimeAndPolarity time negative
          let full := RepeatQuestions.continuingFull wanted
          let candidate := RepeatQuestions.continuingShort wanted.verb negative expectedTime
          let retained := RepeatQuestions.continuingShort wanted.verb negative expectedTime
            (RepeatQuestions.continuingDependents wanted)
          let selected := RepeatQuestions.compactContinuing [context] wanted
          let usable (words : List String) := words.length < full.length &&
            Voice.junctionCount words ≤ Voice.junctionCount full && (Phonology.unwantedResemblance words).isNone
          let alternatives := [candidate, retained].filter usable
          require (RepeatQuestions.readContinuingClause full == some wanted &&
            RepeatQuestions.recoverContinuing [context] candidate == some wanted &&
            RepeatQuestions.recoverContinuing [context] retained == some wanted &&
            (RepeatQuestions.parseContinuing [] candidate).isNone &&
            RepeatQuestions.parseContinuing [context, context] candidate == some wanted &&
            (if alternatives.isEmpty then selected == full else
              alternatives.contains selected && alternatives.all fun other =>
                Voice.junctionCount selected < Voice.junctionCount other ||
                  (Voice.junctionCount selected == Voice.junctionCount other && selected.length ≤ other.length)))
            s!"«{String.intercalate " " full}» должно сохранять роли и отличие продолжения от нового случая."
          let expected : PolarityAnswers.QuestionedAction := ⟨wanted, .continuing, none⟩
          for marker in [Particles.Question.neutral, .biased .confirm, .biased .deny] do
            let question := PolarityAnswers.readQuestionedAction [context] (selected.dropLast ++ [marker.word])
            let fullQuestion := PolarityAnswers.readQuestionedAction [] (full.dropLast ++ [marker.word])
            let again := PolarityAnswers.readQuestionedAction [] ((RepeatQuestions.full wanted).dropLast ++ [marker.word])
            require (question == some expected && question == fullQuestion &&
              again == some (.event wanted true none))
              "У продолжения и нового случая должна различаться область вопроса."
            for answer in [Particles.Answer.confirm, .deny] do
              let agreement : PolarityAnswers.Agreement := ⟨expected, answer, false⟩
              require (PolarityAnswers.readAgreement question agreement.words == some agreement &&
                PolarityAnswers.compactAgreement again agreement == none)
                "Короткий ответ должен сохранять, продолжается ли действие."
          checked := checked + 1
          if selected != full then
            shortened := shortened + 1
            saved := saved + (full.length - selected.length)
            if selected != candidate then
              require (Voice.junctionCount selected < Voice.junctionCount candidate)
                "Сохранённые слова должны убирать стык в проверенных репликах."
              retainedCount := retainedCount + 1

  let some visible := Dialogue.Clause.parse (tokens "а пи ти") |
    throw (IO.userError "Не разобран контекст вопроса о дереве.")
  let active := PolarityAnswers.readQuestionedAction [visible] (tokens "пи пи эм")
  let yes := (PolarityAnswers.readAgreement active ["ла"]).bind ConditionalReplies.anchor
  let no := (PolarityAnswers.readAgreement active ["ли"]).bind ConditionalReplies.anchor
  require (yes.map Preference.Action.words == some (tokens "и пи лэ пи ти") &&
    no.map Preference.Action.words == some (tokens "и ли пи лэ пи ти") &&
    (RepeatQuestions.recoverContinuing [visible] (tokens "ко ко эм")).isNone &&
    (RepeatQuestions.recoverContinuing [visible] (tokens "пи пи там эм")).isNone)
    "При развёртывании ответа должны сохраняться продолжение, действие и участники."
  IO.println s!"Вопросы о продолжении: {rows.length} примеров и {checked} форм, сокращено — {shortened}, уточнения сохранены в {retainedCount}, убрано слов — {saved}."

private def checkSeveralActions (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "#### Несколько действий в разговоре")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [context, short, full] := row | none
    return (← codeWord context, ← codeWord short, ← codeWord full)
  let read (words : List String) : IO Dialogue.Clause :=
    match Dialogue.Clause.parse words with
    | some clause => pure clause
    | none => throw (IO.userError s!"Не разобран контекст «{String.intercalate " " words}».")
  require (rows.length == 4) "Нужно четыре примера с несколькими действиями в разговоре."
  for (context, short, full) in rows do
    let active ← ((speechGroups context).filter (!·.isEmpty)).mapM read
    let words := tokens short
    let again := words.contains Repetitions.againWord
    let expand := if again then RepeatQuestions.parse else RepeatQuestions.parseContinuing
    let compact := if again then RepeatQuestions.compact else RepeatQuestions.compactContinuing
    let some wanted := expand [] (tokens full) | throw (IO.userError s!"Не разобран «{full}».")
    let expected : PolarityAnswers.QuestionedAction := ⟨wanted, if again then .again else .continuing, none⟩
    require (active.length == 2 && expand active words == some wanted && expand active.reverse words == some wanted &&
      compact active wanted == words && PolarityAnswers.readQuestionedAction active words == some expected)
      s!"«{short}» должно однозначно восстанавливать «{full}»."
    checkSpeechGroup "Несколько действий в разговоре" words

  let sources ← ([
    "а ки ин тив", "ила роки куа там", "инэ ру эн тив", "у му ил куа о",
    "а кэ ил", "ам ир пи ти", "там сэ ко рэн мэви ир", "ли ам ир мил а"].map tokens).mapM read
  let mut separated := 0
  let mut joined := 0
  for source in sources do
    let past := source.withTimeAndPolarity .past true
    let present := source.withTimeAndPolarity .present false
    let ambiguousTime := [past, present]
    for time in [Syntax.Time.past, .present, .future] do
      for negative in [false, true] do
        let wanted := source.withTimeAndPolarity time negative
        let still := RepeatQuestions.continuingShort wanted.verb negative time
        let again := RepeatQuestions.short negative time
        let shortStill := RepeatQuestions.compactContinuing ambiguousTime wanted
        require ((RepeatQuestions.recover ambiguousTime (RepeatQuestions.short negative .implicit)).isNone &&
          (RepeatQuestions.recoverContinuing ambiguousTime
            (RepeatQuestions.continuingShort wanted.verb negative .implicit)).isNone &&
          RepeatQuestions.recover ambiguousTime again == some wanted &&
          RepeatQuestions.recoverContinuing ambiguousTime still == some wanted &&
          RepeatQuestions.compact ambiguousTime wanted == again &&
          RepeatQuestions.parseContinuing ambiguousTime shortStill == some wanted &&
          shortStill.length < (RepeatQuestions.continuingFull wanted).length)
          "Явное время должно снимать временную неоднозначность и сохранять роли."
        joined := joined + 1
        for other in sources do
          if source.verb == other.verb then continue
          let context := [other, source, source]
          let compact := RepeatQuestions.compactContinuing context wanted
          require (RepeatQuestions.recoverContinuing context still == some wanted &&
            RepeatQuestions.recoverContinuing context.reverse still == some wanted &&
            RepeatQuestions.parseContinuing context compact == some wanted &&
            compact.length < (RepeatQuestions.continuingFull wanted).length &&
            (RepeatQuestions.recover context again).isNone &&
            RepeatQuestions.compact context wanted == RepeatQuestions.full wanted)
            "Удвоенный глагол должен выбирать действие, а ролу оставаться неоднозначным при разных глаголах."
          separated := separated + 1

  let first ← read (tokens "а ки ин тив")
  let second ← read (tokens "у ки ин тив")
  let wanted := RepeatQuestions.resolved first
  let context := [first, second]
  require ((RepeatQuestions.parseContinuing context (tokens "ки ки эм")).isNone &&
    (RepeatQuestions.parseContinuing context (tokens "ки ки ин тив эм")).isNone &&
    RepeatQuestions.compactContinuing context wanted == RepeatQuestions.continuingFull wanted &&
    (RepeatQuestions.recover context (tokens "лу ролу эм")).isNone)
    "При разных исполнителях полная форма должна сохраняться даже при совпадающем месте."
  let all ← read (tokens "ам ир пи ти")
  let somePeople ← read (tokens "иам ир пи ти")
  require ((RepeatQuestions.recoverContinuing [all, somePeople] (tokens "пи пи ти эм")).isNone)
    "Совпадающий предмет не должен скрывать смену квантора."
  IO.println s!"Несколько действий: {rows.length} примера, {separated} сочетаний с разными глаголами, {joined} сочетаний с явным временем."

private def checkDialogueTurns (markdown : String) : IO Unit := do
  let rows ← strictTableValues (sectionLines markdown "#### Когда говорит другой") 4 fun row => do
    let [first, reply, full, _] := row | none
    return (← codeWord first, ← codeWord reply, ← codeWord full)
  require (rows.length == 9) "Проверь девять диалогов со сменой говорящего."
  let mut saved := 0
  for (first, reply, full) in rows do
    let prev := tokens first
    let answer := tokens reply
    let expected := tokens full
    let some target := YesNoQuestions.readPredicate expected.tail |
      throw (IO.userError s!"Нет разбора «{full}».")
    require (TurnReplies.expand [prev] answer == some expected &&
        TurnReplies.recover [prev] answer == some target &&
        (TurnReplies.recover [] answer).isNone &&
        (TurnReplies.recover [prev, ["?"]] answer).isNone &&
        (TurnReplies.recover [prev ++ ["эм"]] answer).isNone &&
        (answer != ["на", "и"] || TurnReplies.compact [prev] target == some answer))
      s!"Смена говорящего изменила смысл «{first}. {reply}.»"
    for words in [prev, answer, expected] do checkSpeechGroup "Смена говорящего" words
    saved := saved + (expected.length - answer.length)
  for (question, yes, no) in [
      ("мил и эм", "и мил а", "и ли мил а"),
      ("мил сии эм", "и мил сии", "и ли мил сии"),
      ("а ли мил и эм", "и ли мил а", "и мил а"),
      ("ила мил наа эм", "ила мил наа", "ила ли мил наа"),
      ("ила ли мил наа эм", "ила ли мил наа", "ила мил наа")] do
    let answer := TurnReplies.relationAnswer (some .one) (tokens question)
    require (answer ["ла"] == some (tokens yes) && answer ["ли"] == some (tokens no) &&
      (answer ["на", "и"]).isNone) s!"Сменился адресат или знак ответа на «{question}»."
  require ((TurnReplies.relationAnswer none ["мил", "и", "эм"] ["ла"]).isNone &&
    (TurnReplies.relationAnswer (some .one) ["мил", "и"] ["ла"]).isNone &&
    (TurnReplies.relationAnswer (some .one) ["ии", "мил", "наа", "эм"] ["ла"]).isNone)
    "Для восстановления личности или группы не хватает контекста."
  for first in ["а ки лу", "ила ки лу", "и мил а", "у мил а", "и му ил куа а",
      "и ми тэ и ки эт", "и ми тэ а ки эт", "и ми тэ а лип ки эт", "у пи у"] do
    require (TurnReplies.recover [tokens first] ["на", "и"]).isNone
      s!"Нельзя автоматически достроить «на и» после «{first}»."
  require ((TurnReplies.recover [tokens "и му ло ил куа о бу"] ["на", "куа", "и"]).isNone &&
    TurnReplies.expand [tokens "и мил сии"] ["на", "и"] == some (tokens "на и мил сии") &&
    TurnReplies.expand [tokens "у мил и"] ["на", "и"] == some (tokens "на и мил а") &&
    TurnReplies.expand [tokens "и ми тэ о лип ки эт"] ["на", "и"] ==
      some (tokens "на и ми тэ о лип ки эт"))
    "Короткий ответ меняет область только, участника или зависимое действие."
  IO.println s!"Смена говорящего: {rows.length} диалогов, убрано слов — {saved}."

private def checkBinding (voice : String) : IO Unit := do
  let verbs : List Voice.Verb := [.see, .hear, .listen, .build, .love, .know]
  let mut accepted := 0
  let mut rejected := 0
  for p in Syntax.Person.all do
    for v in verbs do
      for t in [Syntax.Time.implicit, .past, .present, .future] do
        for neg in [false, true] do
          for link in [Binding.Link.self, .eachOther] do
            let expected : Binding.Clause := ⟨p, ⟨v, neg, .neutral, t, false, none⟩, link⟩
            for marked in [false, true] do
              let words := [p.word] ++ (if neg then ["ли"] else []) ++ [v.word] ++ t.words ++
                (if marked then ["ас"] else []) ++ [link.word]
              let question := YesNoQuestions.parse (words ++ ["эм"])
              if link == .eachOther && !["ии", "ила", "инэ", "аа", "уу", "оо", "ээ"].contains p.word then
                require question.isNone s!"Для взаимности не хватает группы в «{words}»."
                rejected := rejected + 1
              else
                require (question == some ⟨.bound expected, .neutral⟩ &&
                    YesNoQuestions.readPredicate expected.render == some (.bound expected))
                  s!"Не сохранилась связь с подлежащим в «{words}»."
                accepted := accepted + 1
  let confession := tokens "и мил а"
  let some report := TurnReplies.summarize confession confession |
    throw (IO.userError "Не удалось выразить взаимность.")
  require (report.render == tokens "ила мил наа" && Binding.parse report.render == some report &&
    voice.contains "`ила мил наа.`" && voice.contains "`и ми тэ а пи сии эт.`" &&
    (report.render.map Phonology.syllableCount).sum == 4 &&
    (report.render.map Phonology.vowelBeats).sum == 5)
    "Проверь пересказ двух признаний и ритм фразы."
  for other in ["а мил и", "и мил сии", "и мил ло а", "и ли мил а", "и пи а", "и мил а эм"] do
    require (TurnReplies.summarize confession (tokens other)).isNone
      "Из разных действий или одного направления выведена взаимность."
  for bad in ["и мил и", "а пи а", "и ми мил и", "а ми тэ и мил и эт",
              "и ми тэ о лип тэ а пи а эт эт", "и ми пи наа", "и пи сии а"] do
    require (YesNoQuestions.parseCandidates (tokens bad)).isEmpty s!"Принято «{bad}»."
  for good in ["у пи у", "а мил сии", "у та сии", "и ми тэ а пи сии эт", "ила ми мил наа"] do
    require ((YesNoQuestions.parseCandidates (tokens good)).length == 1)
      s!"В «{good}» должно быть одно чтение."
  IO.println s!"Связь с субъектом: {accepted} принятых форм, {rejected} отказов."

private def checkAdditionReplies (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (fun line =>
    line.trimAscii.toString != "### Я тоже")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [reference, reply, full] := row | none
    return (← codeWord reference, ← codeWord reply, ← codeWord full)
  require (rows.length == 7) "В разделе «Я тоже» нужны семь примеров."
  let mut saved := 0
  for (reference, reply, full) in rows do
    let some before := Dialogue.Clause.parse (tokens reference) |
      throw (IO.userError s!"Не читается утверждение «{reference}».")
    let "на" :: explicit := tokens full |
      throw (IO.userError s!"Полная реплика «{full}» должна начинаться с на.")
    let some after := Dialogue.Clause.parse explicit |
      throw (IO.userError s!"Не читается полное добавление «{full}».")
    let words := tokens reply
    require (AdditionReplies.compact [before] after == some words &&
      AdditionReplies.recover [before] words == some after &&
      (AdditionReplies.recover [] words).isNone &&
      (AdditionReplies.recover [before, before] words).isNone)
      s!"«{reply}» меняет смысл «{full}» или читается без однозначного контекста."
    saved := saved + (explicit.length + 1 - words.length)
  IO.println s!"«Тоже»: {rows.length} примера, сэкономлено {saved} слов."

private def additionContexts : List Dialogue.Clause :=
  let moves := (movementPhrases [.past, .present, .future]).filter fun phrase =>
    phrase.spatial == none || phrase.spatial == some (.location, .garden)
  let settings : List (Option Syntax.Person × Option Syntax.Person) :=
    [(none, none), (some .man, none), (none, some .woman), (some .man, some .woman)]
  let transfers := personalPronouns.flatMap fun actor =>
    [false, true].flatMap fun negative =>
    [Syntax.Time.past, .present, .future].flatMap fun time =>
    [TransferAnswers.Action.take, .give].flatMap fun action =>
    [TransferAnswers.Item.water, .food].flatMap fun item =>
    settings.map fun (source, recipient) =>
      Dialogue.Clause.transfer ⟨⟨actor, negative, .neutral, action, time, false, item, source, recipient⟩, none⟩
  moves.map .movement ++ transfers

private def scopedAdditionContexts : List Dialogue.Clause :=
  additionContexts.flatMap fun
    | .transfer reading =>
      let scopes : List Restriction.Scope := [.actor, .action, .item, .source, .recipient]
      (scopes.filter (·.hasTarget reading.event)).map fun scope =>
        .transfer { reading with scope := some scope }
    | _ => []

private def checkTransferRepeatProfiles : IO Unit := do
  let transfers := (additionContexts ++ scopedAdditionContexts).filterMap fun
    | .transfer reading => some reading
    | _ => none
  checkRepeatProfiles "передачи" (transfers.map .transfer)
  let mut count := 0
  for reading in transfers do
    let event := reading.event
    let changed := [
      { reading with event := { event with actor := if event.actor == .speaker then .listener else .speaker } },
      { reading with event := { event with source := some (if event.source == some .speaker then .listener else .speaker) } },
      { reading with event := { event with recipient := some (if event.recipient == some .speaker then .listener else .speaker) } },
      { reading with event := { event with item := if event.item == .water then .food else .water } },
      { reading with event := { event with result := !event.result } },
      { reading with scope := if reading.scope == some .item then none else some .item }
    ]
    for revised in changed do
      let target := Dialogue.Clause.transfer revised
      let full := RepeatQuestions.full target
      require (RepeatQuestions.compact [.transfer reading] target == full &&
        RepeatQuestions.parse [] full == some (RepeatQuestions.resolved target))
        s!"Вопрос «{String.intercalate " " full}» теряет изменившуюся подробность."
      count := count + 1
  IO.println s!"Вопросы о повторе: {count} изменений в передаче потребовали полной формы."

private def checkAdditionContextCases (label : String) (contexts : List Dialogue.Clause) :
    IO Unit := do
  let roles : List AdditionReplies.Role := [.actor, .source, .recipient]
  let mut casesChecked := 0
  let mut shortened := 0
  let mut conflicts := 0
  let mut saved := 0
  for context in contexts do
    for role in roles do
      for person in personalPronouns do
        let words := AdditionReplies.short role person
        let target := AdditionReplies.addParticipant context role person
        let allowed := AdditionReplies.clearInSpeech words
        if let .transfer original := context then
          if original.scope == some role.scope then
            require target.isNone "Краткое добавление затрагивает группу с бу."
            conflicts := conflicts + 1
          if let some (.transfer result) := target then
            require (result.scope == original.scope) "При добавлении участника переместилось или пропало бу."
        require (AdditionReplies.recover [context] words == (if allowed then target else none))
          s!"Короткое добавление «{String.intercalate " " words}» меняет участника или грамматику."
        if let some clause := target then
          require (AdditionReplies.compact [context] clause == (if allowed then some words else none))
            s!"Сокращение не соответствует звуковой проверке для «{String.intercalate " " words}»."
          if allowed then
            shortened := shortened + 1
            saved := saved + ((AdditionReplies.full clause).length - words.length)
        casesChecked := casesChecked + 1
  IO.println s!"«Тоже» {label}: {casesChecked} сочетаний, {shortened} сокращений, убрано {saved} слов."
  if conflicts > 0 then
    IO.println s!"«Тоже»: {conflicts} сочетаний с ограничением той же группы отклонены."

private def checkAdditionReplyProfiles : IO Unit := do
  let roles : List AdditionReplies.Role := [.actor, .source, .recipient]
  let mut profiles : Std.HashSet String := {}
  for role in roles do
    for person in personalPronouns do
      let words := AdditionReplies.short role person
      if AdditionReplies.clearInSpeech words then
        let profile := Phonology.withoutSoundLength (String.join words)
        require (!profiles.contains profile) s!"Сливаются короткие добавления «{String.intercalate " " words}»."
        profiles := profiles.insert profile
  IO.println s!"«Тоже»: {profiles.size} разных звуковых профилей."
  checkAdditionContextCases "без бу" additionContexts
  checkAdditionContextCases "с бу" scopedAdditionContexts

private def checkActivityRoles (markdown : String) : IO Unit := do
  let roles := Morphology.activityRoles
  let forms := roles.map Morphology.ActivityRole.word
  let known := Morphology.reservedForms.eraseDups
  let sound := Phonology.withoutSoundLength
  let older := (known.filter (!forms.contains ·)).map sound |>.eraseDups
  let profiles : Std.HashSet String := .ofList older
  let ambiguous (word : String) := [1, 2, 3].any (matchesWords profiles (sound word))
  require (roles.all (fun role => known.contains role.word &&
      Morphology.readActivityRole role.word == some role) &&
    (forms.map sound).eraseDups.length == forms.length)
    "Формы роли должны однозначно сохранять исходный глагол и число."
  let mut phraseCount := 0
  for form in forms do
    require (!ambiguous form) s!"Роль «{form}» совпадает с другими словами без границ и долготы."
    for earlier in older do
      for adjacent in [form ++ earlier, earlier ++ form] do
        require (!matchesWords profiles (sound adjacent) 2)
          s!"Роль со смежным словом «{adjacent}» совпадает с последовательностью из двух других слов."
        phraseCount := phraseCount + 1
  let suffixes := Lexicon.vowels.flatMap fun first =>
    ['р', 'л', 'м', 'в', 'н'].flatMap fun consonant =>
      Lexicon.vowels.map fun last => String.ofList [first, consonant, last]
  let fits (suffix : String) :=
    let singular := Morphology.verbs.map (Morphology.attach · suffix)
    let readings := singular.flatMap fun word => [word, word ++ "ам"]
    (readings.map sound).eraseDups.length == readings.length &&
      singular.all (fun word => Phonology.closedSyllableCount word == 0) &&
      readings.all (fun word => Phonology.hasSyllableShape word &&
        (Phonology.unwantedResemblance [word]).isNone && !ambiguous word)
  let fitting := suffixes.filter fits
  require (fitting.contains Morphology.activityRoleSuffix)
    "Окончание роли не прошло перебор форм из гласной, сонорного или в и гласной."
  let alphabet := Lexicon.vowels ++ Phonology.consonants
  let shorter := "" :: (alphabet.map String.singleton ++ alphabet.flatMap fun first =>
    alphabet.map fun second => String.ofList [first, second])
  require (!shorter.any fits) "Для ролей в действующем словаре найдено более короткое окончание."
  let examples ← strictTableValues (sectionLines markdown "## Суффикс -эвэ (роль)") 3 fun row => do
    let [action, agent, role] := row | none
    let [verb] := codeSpans (action.splitOn "`") | none
    let [agent] := codeSpans (agent.splitOn "`") | none
    let [role] := codeSpans (role.splitOn "`") | none
    return (verb, agent, role)
  require (examples.length == 4 && examples.all (fun (verb, agent, role) =>
    agent == verb ++ "ур" && Morphology.readActivityRole role == some ⟨verb, false⟩))
    "Таблица ролей в разделе словообразования расходится с Lean."
  let legacy := Morphology.verbs.map (Morphology.attach · "урри")
  let singular := roles.filter (!·.plural) |>.map Morphology.ActivityRole.word
  let baseSigns (words : List String) := (words.map Phonology.glyphBases).sum
  IO.println s!"Роли: {examples.length} примеров, {forms.length} форм, {phraseCount} сочетаний со смежным словом."
  IO.println s!"Окончания роли: {shorter.length} более коротких вариантов, подходят 0; {suffixes.length} трёхбуквенных, подходят {fitting}."
  IO.println s!"Запись ролей в единственном числе: букв {(legacy.map String.length).sum} / {(singular.map String.length).sum}; основных знаков {baseSigns legacy} / {baseSigns singular}."

private def checkAttempt (markdown : String) : IO Unit := do
  let root := Attempt.word
  let family := Morphology.basicReservedForms.filter (·.startsWith root) |>.eraseDups
  require (family.length == 13) "В словаре не совпадают производные глагола попытки."
  checkNewRoot root family
  let attemptSection := sectionLines markdown "## Попытка"
  let attemptTable := tableAfterHeader attemptSection "| Полная запись | Краткая запись | Значение |"
  let rows ← strictTableValues attemptTable 3 fun row => do
    let [fullCell, shortCell, _] := row | none
    let full ← codeWord fullCell
    return (full, codeWord shortCell)
  require (rows.length == 8 && rows.filter (·.2.isNone) ==
    [("и мэру тэ а ки лу эт", none)]) "В таблице попытки должны быть семь сокращений и одна рамка с другим исполнителем."
  let mut saved := 0
  for (full, shortened) in rows do
    let expanded := tokens full
    let some clause := Attempt.parse expanded |
      throw (IO.userError s!"Не удалось разобрать попытку «{full}».")
    match shortened with
    | some short =>
      let words := tokens short
      require (Attempt.parse words == some clause && words.length + 2 ≤ expanded.length &&
        clause.head.person == clause.target.person)
        s!"Сокращение «{short}» меняет значение «{full}»."
      checkSpeechGroup "Модальность.md" words
      saved := saved + (expanded.length - words.length)
    | none =>
      require (full == "и мэру тэ а ки лу эт" && clause.head.person != clause.target.person && (Attempt.compact clause).contains "тэ" &&
        Attempt.parse (expanded.filter (!["тэ", "эт"].contains ·)) == none)
        s!"«{full}» допускает смену исполнителя без рамки."
  IO.println s!"Попытка в справочнике: {rows.length} примеров, сэкономлено {saved} слов."

private def checkPreference (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "### Если хочешь")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [proposalCell, shortCell, fullCell] := row | none
    let [full] := codeSpans (fullCell.splitOn "`") | none
    return (← codeWord proposalCell, ← codeWord shortCell, full)
  require (rows.length == 4) "Нужны четыре примера краткого условия «если хочешь»."
  let mut totalSaved := 0
  for (proposal, short, full) in rows do
    let first :: rest := tokens proposal |
      throw (IO.userError s!"Пустое предложение перед «{short}».")
    let reference := some (⟨first, rest⟩ : Preference.Action)
    let shortened := tokens short
    let expanded := tokens full
    let some (address, wanted) := Preference.parse none expanded |
      throw (IO.userError s!"Не удалось разобрать явное условие «{full}».")
    require (Preference.parse reference shortened == some (address, wanted) &&
      Preference.compact reference address wanted == shortened &&
      Preference.parse none shortened == none &&
      Preference.parse (some ⟨"и", ["но"]⟩) shortened != some (address, wanted))
      s!"«{short}» меняет адресата или действие в «{full}»."
    require ((tokens proposal ++ shortened ++ expanded).all Morphology.reservedForms.contains)
      s!"В условии «{full}» есть неизвестное слово."
    require ((sharedVowelBoundaries shortened).isEmpty)
      s!"В условии «{short}» есть стык одинаковых гласных."
    checkSpeechGroup "Модальность.md" shortened
    totalSaved := totalSaved + (expanded.length - shortened.length)
  IO.println s!"Условие «если хочешь»: {rows.length} примера, сэкономлено {totalSaved} слов."

private def checkNamedPreferences (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "#### Одно названное действие")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [short, full, _] := row | none
    return (← codeWord short, ← codeWord full)
  require (rows.length == 4) "Нужны четыре примера с одним названным действием."
  let offered : Preference.Action := ⟨"и", ["му", "лу", "ил", "куа", "а"]⟩
  let reference := some offered
  for (short, full) in rows do
    let some (address, wanted) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    let predicate := spokenTokens short
    require (Preference.parse none predicate == some (address, wanted) &&
      Preference.parse reference predicate == some (address, wanted) &&
      Preference.compact reference address wanted == predicate &&
      predicate.length + 3 == (spokenTokens full).length)
      s!"В «{short}» поменялось названное действие или его участник."
    checkSpeechGroup "Модальность.md" predicate

  let mut checked := 0
  let mut shortened := 0
  let mut shared := 0
  let mut profiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let sound := Phonology.withoutSoundLength ∘ String.join
  for address in [Directives.Addressee.one, .group, .polite] do
    let subject := address.person.word
    let inherited := Preference.short address
    for verb in Morphology.verbs do
      for negative in [false, true] do
        for repeated in [false, true] do
          for phase in [Syntax.Phase.neutral, .starts, .stops] do
            for time in [Syntax.Time.implicit, .past, .present, .future] do
              for result in [false, true] do
                let predicate := (if negative then ["ли"] else []) ++
                  (if repeated then [Repetitions.againWord] else []) ++ phase.words ++ [verb] ++
                  time.words ++ (if result then ["ка"] else [])
                let action : Preference.Action := ⟨subject, predicate⟩
                let other := { action with first := "о" }
                let pair := some (address, action)
                let named := Preference.named address action
                let sharedFrame := Preference.sharedFrame address action
                let full := Preference.full address action
                let selected := Preference.compact reference address action
                let profile := sound selected
                let expectedNamed := if verb == "ми" then none else pair
                require (Preference.parse none named == expectedNamed && Preference.parse reference named == expectedNamed &&
                  Preference.parse reference sharedFrame == pair &&
                  Preference.parse reference selected == pair && Preference.parse reference full == pair &&
                  profile != sound inherited &&
                  Preference.compact (some action) address action == inherited &&
                  Preference.compact reference address other == Preference.full address other)
                  "Названное действие смешалось с контекстом или сменило исполнителя."
                require ((profiles[profile]?).all (· == (address, action)))
                  s!"В слитной речи «{String.intercalate " " selected}» совпадает с другим названным действием."
                profiles := profiles.insert profile (address, action)
                if selected == named then
                  require (selected.length + 3 == full.length) "Краткое условие должно убрать три слова."
                  shortened := shortened + 1
                else if selected == sharedFrame then
                  require (selected.length + 1 == full.length) "Общее подлежащее должно убрать одно повторение."
                  shared := shared + 1
                else require (selected == full) "Условие использует неизвестную форму."
                require ((sharedVowelBoundaries selected).length ≤ (sharedVowelBoundaries full).length &&
                  (Phonology.sharedConsonantBoundaries selected).length ≤ (Phonology.sharedConsonantBoundaries full).length)
                  "Выбранное условие добавляет стык одинаковых звуков."
                checked := checked + 1
  IO.println s!"Одно названное действие: проверено — {checked}, убрана рамка — {shortened}, общее подлежащее в рамке — {shared}, звуковых профилей — {profiles.size}."

  let mut continuations : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut continued := 0
  let mut withoutFrame := 0
  for address in [Directives.Addressee.one, .group, .polite] do
    for verb in Morphology.verbs do
      for negative in [false, true] do
        for time in [Syntax.Time.implicit, .past, .present, .future] do
          let words := (if negative then ["ли"] else []) ++ [verb] ++ time.words ++ [verb]
          let action : Preference.Action := ⟨address.person.word, words⟩
          let selected := Preference.compactAt .present reference address action
          let reading := (address, Preference.normalizeTime .present address action)
          let profile := sound selected
          require (Preference.parseAt .present reference selected == some reading &&
            selected.length ≤ (Preference.full address action).length)
            s!"Продолжительное условие «{String.intercalate " " selected}» меняет действие или время."
          require (!profiles.contains profile && (continuations[profile]?).all (· == reading))
            s!"Продолжительное условие «{String.intercalate " " selected}» смешивается с другим действием."
          checkSpeechGroup "Продолжительное условие" selected
          continuations := continuations.insert profile reading
          if !selected.contains "тэ" then withoutFrame := withoutFrame + 1
          continued := continued + 1
  IO.println s!"Продолжительные условия: {continued} форм, из них {withoutFrame} без рамки, {continuations.size} звуковых профилей."

private def checkContinuingPreferenceExamples (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Продолжение действия")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [short, full, _] := row | none
    return (← codeWord short, ← codeWord full)
  require (rows.length == 4) "Нужны четыре примера продолжения действия в условии."
  for (short, full) in rows do
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    let selected := spokenTokens short
    require (Preference.compactAt .present none address action == selected &&
      sameSuccessfulParse (Preference.parseAt .present none selected)
        (Preference.parseAt .present none (spokenTokens full)))
      s!"Продолжительное условие «{short}» меняет смысл полной формы."
    checkSpeechGroup "Модальность.md" selected

  let see : Preference.Action := ⟨"а", ["пи", "пи", "ар"]⟩
  for (anchor, time) in [(Logic.Tense.past, "ло"), (.present, "лэ"), (.future, "лу")] do
    let marked : Preference.Action := ⟨"а", ["пи", time, "пи", "ар"]⟩
    let selected := Preference.compactAt anchor none .one marked
    require (selected == ["им", "а", "ми", "пи", "пи", "ар"] &&
      Preference.parseAt anchor none selected == some (.one, see))
      "Повтор должен наследовать время без лишней частицы."
  let futureSee : Preference.Action := ⟨"а", ["пи", "лу", "пи", "ар"]⟩
  require (Preference.compactAt .present none .one futureSee == ["им", "а", "ми", "пи", "лу", "пи", "ар"])
    "Частица нужна, если действие происходит в другое время."
  let markedSee : Preference.Action := ⟨"а", ["пи", "лэ", "пи", "ар"]⟩
  require (Preference.compactAt .present (some see) .one markedSee == Preference.short .one &&
    Preference.compactAt .present (some markedSee) .one see == Preference.short .one)
    "Уже названное продолжение должно восстанавливаться из краткого условия."
  let actions : Preference.Action := ⟨"а", ["ки", "лэ", "ки", "на", "но", "лу"]⟩
  require (Preference.compactAt .present none .one actions ==
    ["им", "а", "ми", "тэ", "ки", "ки", "на", "но", "лу", "эт"])
    "Продолжение ходьбы должно наследовать настоящее, а сон сохранять будущее."

private def checkSharedPreferenceFrames (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "#### Рамка с общим подлежащим")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [short, full, _] := row | none
    return (← codeWord short, ← codeWord full)
  require (rows.length == 4) "Нужны четыре примера рамки с общим подлежащим."
  for (short, full) in rows do
    let shortWords := spokenTokens short
    let fullWords := spokenTokens full
    let some (address, wanted) := Preference.parse none fullWords |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    require (Preference.parse none shortWords == some (address, wanted) &&
      Preference.compact none address wanted == shortWords && wanted.first == address.person.word &&
      shortWords.length + 1 == fullWords.length)
      s!"«{short}» меняет состав действий или их общего исполнителя."
    checkSpeechGroup "Модальность.md" shortWords

  let markedLines := sectionLines.dropWhile (·.trimAscii.toString != "##### Как выделить одно действие")
  let markedRows ← strictTableValues markedLines.tail 3 fun row => do
    let [selected, full, _] := row | none
    return (← codeWord selected, ← codeWord full)
  require (markedRows.length == 3) "Нужны три примера выделения одного действия."
  for (selected, full) in markedRows do
    let selectedWords := spokenTokens selected
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    require (Preference.parse none selectedWords == some (address, action) &&
      Preference.compact none address action == selectedWords)
      s!"«{selected}» меняет действие, его время или исполнителя."
    checkSpeechGroup "Модальность.md" selectedWords

  let times : List Syntax.Time := [.implicit, .past, .present, .future]
  let mut checked := 0
  let mut shared := 0
  let mut marked := 0
  let mut fullProfiles : Std.HashSet String := {}
  let mut compactProfiles : Std.HashSet String := {}
  let mut consonantProfiles : Std.HashSet String := {}
  let mut timedProfiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut timedShorter := 0
  let mut savedTimes := 0
  for address in [Directives.Addressee.one, .group, .polite] do
    let subject := address.person.word
    for connector in [Logic.Connector.all, .any, .one] do
      for first in Morphology.verbs do
        for second in Morphology.verbs do
          for firstTime in times do
            for secondTime in times do
              let action : Preference.Action := ⟨subject,
                first :: firstTime.words ++ (connector.word :: second :: secondTime.words)⟩
              let ownSubject := { action with first := "о" }
              let compact := Preference.compact none address action
              let sharedFrame := Preference.sharedFrame address action
              let explicit := Preference.full address action
              require (Preference.parse none explicit == some (address, action) &&
                Preference.parse none sharedFrame == some (address, action) &&
                Preference.parse none compact == some (address, action) &&
                (Preference.parse none (Preference.named address action)).isNone &&
                Preference.compact none address ownSubject == Preference.full address ownSubject)
                "Рамка теряет союз, время или собственное подлежащее."
              if compact == sharedFrame then shared := shared + 1
              else if compact != explicit then
                require ((compact.length == explicit.length + 1 || compact.length == explicit.length + 3) &&
                  (sharedVowelBoundaries compact).length ≤ (sharedVowelBoundaries explicit).length &&
                  (Phonology.sharedConsonantBoundaries compact).length ≤
                    (Phonology.sharedConsonantBoundaries explicit).length)
                  s!"Вложенная рамка добавляет лишние слова или стыки в «{String.intercalate " " compact}»."
                marked := marked + 1
              let fullProfile := Phonology.withoutSoundLength (String.join explicit)
              let profile := Phonology.withoutSoundLength (String.join compact)
              require (!compactProfiles.contains profile)
                s!"«{String.intercalate " " compact}» совпадает с другим условием при потере обеих долгот."
              fullProfiles := fullProfiles.insert fullProfile
              compactProfiles := compactProfiles.insert profile
              let withConsonantLength := Phonology.withoutVowelLength (String.join compact)
              require (!consonantProfiles.contains withConsonantLength)
                s!"Даже с сохранённой долготой согласных «{String.intercalate " " compact}» смешивается с другой формой."
              consonantProfiles := consonantProfiles.insert withConsonantLength
              let hidePresent := fun time : Syntax.Time => if time == .present then [] else time.words
              let wantedTime : Preference.Action :=
                ⟨subject, first :: hidePresent firstTime ++ (connector.word :: second :: hidePresent secondTime)⟩
              let repeatsPresent := firstTime == .present || secondTime == .present
              let atPresent := if repeatsPresent then
                Preference.compactAt .present none address action else compact
              let timed := some (address, wantedTime)
              if repeatsPresent then
                require (Preference.parseAt .present none atPresent == timed && atPresent.length ≤ compact.length)
                  s!"«{String.intercalate " " atPresent}» меняет время зависимого действия."
              let timedSound := Phonology.withoutSoundLength (String.join atPresent)
              require ((timedProfiles[timedSound]?).all (· == (address, wantedTime)))
                s!"«{String.intercalate " " atPresent}» звучит как условие с другим временем или действием."
              timedProfiles := timedProfiles.insert timedSound (address, wantedTime)
              if atPresent.length < compact.length then timedShorter := timedShorter + 1
              savedTimes := savedTimes + (compact.length - atPresent.length)
              checked := checked + 1
  IO.println s!"Два действия в условии: проверено — {checked}, сокращено — {shared}, вложенная рамка — {marked}, звуковые профили полной и выбранной форм — {fullProfiles.size} / {compactProfiles.size}, с долготой согласных — {consonantProfiles.size}."
  IO.println s!"Условия с известным настоящим: короче — {timedShorter}, убрано слов — {savedTimes}, звуковых профилей — {timedProfiles.size}."

private def checkModalTime (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Когда можно не повторять время")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [full, shorter, _] := row | none
    return (← codeWord full, ← codeWord shorter)
  require (rows.length == 4) "Нужны четыре примера опущенного времени внутри условия."
  for (full, shorter) in rows do
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    let selected := spokenTokens shorter
    require (Preference.compactAt .present none address action == selected &&
      sameSuccessfulParse (Preference.parseAt .present none selected)
        (Preference.parseAt .present none (spokenTokens full)) &&
      selected.length < (spokenTokens full).length)
      s!"«{shorter}» меняет условие или сохраняет лишнее слово."
    checkSpeechGroup "Модальность.md" selected

  let independent : Preference.Action := ⟨"а", ["ву", "лэ", "на", "тэ", "о", "нум", "лэ", "эу", "но", "лэ", "эт"]⟩
  let conflict : Preference.Action := ⟨"а", ["нум", "лэ", "лулу"]⟩
  let shifted : Preference.Action := ⟨"а", ["ву", "ло", "на", "нум", "лу"]⟩
  let threeClosings : Preference.Action := ⟨"а", ["ки", "на", "тэ", "но", "эу", "мил", "лэ", "эт"]⟩
  let earlierTime : Preference.Action := { threeClosings with
    rest := "ки" :: "лэ" :: threeClosings.rest.tail }
  let closingBoundary := ["им", "а", "ми", "тэ", "ки", "на", "тэ", "но", "эу", "тэ", "мил", "эт", "лэ", "эт", "эт"]
  let independentRepeat : Preference.Action :=
    ⟨"а", ["ки", "лэ", "ки", "на", "тэ", "о", "пи", "лэ", "пи", "ар", "эт"]⟩
  require (Preference.compactAt .present none .one independent ==
      ["им", "а", "ми", "тэ", "ву", "на", "тэ", "о", "нум", "лэ", "эу", "но", "лэ", "эт", "эт"] &&
    Preference.normalizeTime .present .one conflict == conflict &&
    (Preference.normalizeTime .past .one shifted).rest == ["ву", "на", "нум", "лу"] &&
    (Preference.normalizeTime .future .one shifted).rest == ["ву", "ло", "на", "нум"] &&
    Preference.compactAt .present none .one threeClosings == closingBoundary &&
    Preference.compactAt .present none .one earlierTime == closingBoundary &&
    Preference.compactAt .present none .one independentRepeat ==
      ["им", "а", "ми", "тэ", "ки", "ки", "на", "тэ", "о", "пи", "лэ", "пи", "ар", "эт", "эт"])
    "Условие теряет границу самостоятельной части либо меняет время при другом временном ориентире."

private def checkScopedModalTime (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Время всей группы")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [full, short, _] := row | none
    return (← codeWord full, ← codeWord short)
  require (rows.length == 3) "Нужны три примера времени всей группы."
  for (full, short) in rows do
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    let selected := spokenTokens short
    require (Preference.compactAt .present none address action == selected &&
      sameSuccessfulParse (Preference.parseAt .present none selected)
        (Preference.parseAt .present none (spokenTokens full)))
      s!"«{short}» меняет время группы или глагола в «{full}»."

  for (full, short) in [
    ("ки лэ на тэ ву лу эу тэ нум ло на но ло эт ло эт лу", "ки на тэ ву эу тэ нум на но эт ло эт лу"),
    ("ки лэ на тэ о ву лэ эу нум лу ил эт лу", "ки на тэ о ву лэ эу нум лу ил эт лу"),
    ("ки лэ на тэ нум лэ лулу эу но лу эт лу", "ки на тэ нум лэ лулу эу но эт лу")
  ] do
    let action : Preference.Action := ⟨"а", spokenTokens full⟩
    let expected : Preference.Action := ⟨"а", spokenTokens short⟩
    require (Preference.parseAt .present none (Preference.compactAt .present none .one action) == some (.one, expected) &&
      Preference.normalizeAt .present .one action == expected)
      s!"В «{full}» должно сохраниться собственное время группы, участника или глагола."

  let times := [(Logic.Tense.past, "ло"), (.present, "лэ"), (.future, "лу")]
  let timeUnless (word inherited : String) : List String := if word == inherited then [] else [word]
  let join (groupFirst : Bool) (action group : List String) : List String :=
    if groupFirst then group ++ "на" :: action else action ++ "на" :: group
  let mut profiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut checked := 0
  let mut shorter := 0
  let mut saved := 0
  for (parent, parentWord) in times do
    for (_, groupTime) in times do
      for (_, outsideTime) in times do
        for (_, eatTime) in times do
          for (_, drinkTime) in times do
            for address in [Directives.Addressee.one, .group, .polite] do
              for groupFirst in [false, true] do
                let written := join groupFirst ["ки", outsideTime]
                  ["тэ", "ву", eatTime, "эу", "нум", drinkTime, "ил", "эт", groupTime]
                let expectedTime := if groupTime == parentWord && eatTime == drinkTime then eatTime else groupTime
                let nested := ["тэ", "ву"] ++ timeUnless eatTime expectedTime ++ ["эу", "нум"] ++
                  timeUnless drinkTime expectedTime ++ ["ил", "эт"] ++ timeUnless expectedTime parentWord
                let expected : Preference.Action := ⟨address.person.word,
                  join groupFirst ("ки" :: timeUnless outsideTime parentWord) nested⟩
                let action : Preference.Action := ⟨address.person.word, written⟩
                let baseline := Preference.compact none address action
                let selected := Preference.compactAt parent none address action
                let profile := parentWord ++ ":" ++ Phonology.withoutSoundLength (String.join selected)
                require ((Preference.normalizeAt parent address action == expected) &&
                  Preference.normalizeAt parent address expected == expected &&
                  Preference.parseAt parent none selected == some (address, expected) &&
                  (profiles[profile]?).all (· == (address, expected)) && selected.length ≤ baseline.length &&
                  Preference.repeatedFrameTriples selected ≤ Preference.repeatedFrameTriples baseline)
                  s!"В «{String.intercalate " " selected}» изменились время группы, время действия или звуковая граница."
                checkSpeechGroup "Время всей группы" selected
                profiles := profiles.insert profile (address, expected)
                checked := checked + 1
                if selected.length < baseline.length then shorter := shorter + 1
                saved := saved + (baseline.length - selected.length)
  IO.println s!"Время группы: {checked} форм, короче — {shorter}, убрано слов — {saved}, звуковых профилей — {profiles.size}."

private def checkCommonGroupTime (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Одна частица на несколько действий")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [full, short, _] := row | none
    return (← codeWord full, ← codeWord short)
  require (rows.length == 3) "Нужны три примера общей частицы времени."
  for (full, short) in rows do
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    let some (_, context) := Preference.parse none (spokenTokens short) |
      throw (IO.userError s!"Не разобрано условие «{short}».")
    let selected := spokenTokens short
    require (Preference.compactAt .present none address action == selected &&
      sameSuccessfulParse (Preference.parseAt .present none selected)
        (Preference.parseAt .present none (spokenTokens full)) &&
      Preference.compactAt .present (some context) address action == Preference.short address)
      s!"«{short}» меняет порядок, союз или время в «{full}»."

  for full in ["ки на тэ ву лу эу нум ло ил эт", "ки на тэ о ву лу эу нум лу ил эт",
      "ки на тэ нум ло лулу эу но ло эт"] do
    let action : Preference.Action := ⟨"а", spokenTokens full⟩
    require (Preference.normalizeAt .present .one action == action)
      s!"В «{full}» разные времена или самостоятельная группа требуют явной записи."

  let grouped : Preference.Action := ⟨"а", spokenTokens "ки на тэ ву лу на нум лу эт"⟩
  let flat := Preference.normalizeGroups .one grouped
  require (Preference.compactAt .present none .one grouped == Preference.sharedFrame .one flat &&
    Preference.compactAt .present (some flat) .one grouped == Preference.short .one)
    "Вложенный ряд с тем же союзом должен сокращаться так же, как плоский."

  let times := [(Logic.Tense.past, "ло"), (.present, "лэ"), (.future, "лу")]
  let connectors := [Logic.Connector.all, .any, .one]
  let actions : List (List (List String × String × List String)) := [
    [([], "ву", []), ([], "нум", ["ил"])],
    [(["ли"], "пи", ["пи", "ар"]), ([], "роки", ["эн", "тив"])],
    [([], "но", []), ([], "му", ["ил", "куа", "о"])],
    [([], "ву", []), ([], "нум", ["ил"]), ([], "но", [])]
  ]
  let join (outside : Logic.Connector) (groupFirst : Bool) (group : List String) : List String :=
    if groupFirst then group ++ [outside.word, "ки"] else "ки" :: outside.word :: group
  let mut profiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut checked := 0
  let mut shortened := 0
  let mut saved := 0
  for (parent, parentWord) in times do
    for (time, word) in times do
      if time != parent then
        for address in [Directives.Addressee.one, .group, .polite] do
          for outside in connectors do
            for inside in connectors.filter (fun inner => inner != outside || inner == .one) do
              for groupFirst in [false, true] do
                for operands in actions do
                  let written := [inside.word].intercalate (operands.map fun (prefixWords, verb, tail) =>
                    prefixWords ++ verb :: word :: tail)
                  let single := [inside.word].intercalate (operands.map fun (prefixWords, verb, tail) =>
                    prefixWords ++ verb :: tail)
                  let action : Preference.Action := ⟨address.person.word,
                    join outside groupFirst ("тэ" :: (written ++ ["эт"]))⟩
                  let expected : Preference.Action := ⟨address.person.word,
                    join outside groupFirst ("тэ" :: (single ++ ["эт", word]))⟩
                  let baseline := Preference.compact none address action
                  let selected := Preference.compactAt parent none address action
                  let profile := parentWord ++ ":" ++ Phonology.withoutSoundLength (String.join selected)
                  require (Preference.normalizeAt parent address action == expected &&
                    Preference.normalizeAt parent address expected == expected &&
                    Preference.parseAt parent none selected == some (address, expected) &&
                    (profiles[profile]?).all (· == (address, expected)) && selected.length ≤ baseline.length &&
                    Preference.repeatedFrameTriples selected ≤ Preference.repeatedFrameTriples baseline)
                    s!"В «{String.intercalate " " selected}» сдвинулись время или граница группы."
                  checkSpeechGroup "Одна частица на несколько действий" selected
                  profiles := profiles.insert profile (address, expected)
                  checked := checked + 1
                  if selected.length < baseline.length then shortened := shortened + 1
                  saved := saved + (baseline.length - selected.length)
  IO.println s!"Общее время после рамки: {checked} форм, короче — {shortened}, убрано слов — {saved}, звуковых профилей — {profiles.size}."

private def checkLongTimeRuns (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Когда выгодна новая рамка")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [full, short, _] := row | none
    return (← codeWord full, ← codeWord short)
  require (rows.length == 2) "Нужны примеры длинных рядов с на и эу."
  for (full, short) in rows do
    let some (address, flat) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобран ряд «{full}».")
    let some (_, framed) := Preference.parse none (spokenTokens short) |
      throw (IO.userError s!"Не разобрана рамка «{short}».")
    require (Preference.compactAt .present none address flat == spokenTokens short &&
      Preference.parseAt .present none (spokenTokens short) == some (address, flat) &&
      Preference.compactAt .present (some framed) address flat == Preference.short address &&
      Preference.compactAt .present (some flat) address framed == Preference.short address)
      s!"«{short}» меняет ряд или повторяет уже названное действие."

  let twice : Preference.Action := ⟨"а",
    spokenTokens "ву лу на нум лу ил на но лу на роки лу на ки ло на му ло ил куа о на пи ло пи ар на ко ло там"⟩
  let twoGroups := spokenTokens
    "им а ми тэ тэ ву на нум ил на но на роки эт лу на тэ ки на му ил куа о на пи пи ар на ко там эт ло эт"
  require (Preference.compactAt .present none .one twice == twoGroups &&
    Preference.parseAt .present none twoGroups == some (.one, twice))
    "Два соседних ряда должны сохранить своё время отдельно."

  let times := [(Logic.Tense.past, "ло"), (.present, "лэ"), (.future, "лу")]
  let places : List (List (List String) × List (List String)) :=
    [([], []), ([["ки"]], []), ([], [["ру"]]), ([["ки"]], [["ру"]])]
  let actions := [("ву", []), ("нум", ["ил"]), ("но", []), ("роки", ["куа", "тив"]),
    ("му", ["ил", "куа", "о"]), ("пи", ["пи", "ар"])]
  let mut profiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut checked := 0
  let mut shortened := 0
  let mut saved := 0
  for (parent, parentWord) in times do
    for (time, word) in times do
      if time != parent then
        for connector in [Logic.Connector.all, .any, .one] do
          for address in [Directives.Addressee.one, .group, .polite] do
            for (before, after) in places do
              for count in [2, 3, 4, 5, 6] do
                let timed := (actions.take count).map fun (verb, tail) => verb :: word :: tail
                let plain := (actions.take count).map fun (verb, tail) => verb :: tail
                let join := [connector.word].intercalate
                let flat : Preference.Action := ⟨address.person.word, join (before ++ timed ++ after)⟩
                let grouped : Preference.Action := ⟨address.person.word,
                  join (before ++ ["тэ" :: (join plain ++ ["эт", word])] ++ after)⟩
                let baseline := Preference.compact none address flat
                let selected := Preference.compactAt parent none address flat
                let profile := parentWord ++ ":" ++ Phonology.withoutSoundLength (String.join selected)
                let eligible := count ≥ 4 && connector != .one
                require ((if eligible then
                    Preference.parseAt parent none (Preference.sharedFrame address grouped) == some (address, flat)
                  else selected == baseline) &&
                  Preference.parseAt parent none selected == some (address, flat) &&
                  selected.length ≤ baseline.length && (profiles[profile]?).all (· == (address, flat)) &&
                  Preference.repeatedFrameTriples selected ≤ Preference.repeatedFrameTriples baseline)
                  s!"В «{String.intercalate " " selected}» изменились время, граница или смысл ряда."
                checkSpeechGroup "Когда выгодна новая рамка" selected
                profiles := profiles.insert profile (address, flat)
                checked := checked + 1
                if selected.length < baseline.length then shortened := shortened + 1
                saved := saved + (baseline.length - selected.length)
  IO.println s!"Ряды с общей частицей: {checked} форм, короче — {shortened}, убрано слов — {saved}, звуковых профилей — {profiles.size}."

private def checkSelectiveModalTime : IO Unit := do
  let signature := Phonology.withoutSoundLength ∘ String.join
  let mut profiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut checked := 0
  let mut shorter := 0
  for verb in Morphology.verbs do
    for time in [Syntax.Time.implicit, .past, .present, .future] do
      for seeTime in [Syntax.Time.implicit, .present] do
        let see := ["пи"] ++ seeTime.words ++ ["пи", "ар"]
        for address in [Directives.Addressee.one, .group, .polite] do
          for connector in [Logic.Connector.all, .any, .one] do
            for seesFirst in [false, true] do
              for negative in [false, true] do
                let other := (if negative then ["ли"] else []) ++ [verb] ++ time.words ++ [verb]
                let rest := if seesFirst then see ++ connector.word :: other else other ++ connector.word :: see
                let action : Preference.Action := ⟨address.person.word, rest⟩
                let baseline := Preference.compact none address action
                let chosen := Preference.compactAt .present none address action
                let meaning := (address, Preference.normalizeTime .present address action)
                let profile := signature chosen
                require (Preference.parseAt .present none chosen == some meaning &&
                  (profiles[profile]?).all (· == meaning))
                  s!"«{String.intercalate " " chosen}» меняет смысл цепочки или совпадает с другим смыслом."
                require ((sharedVowelBoundaries chosen).length ≤ (sharedVowelBoundaries baseline).length &&
                  (Phonology.sharedConsonantBoundaries chosen).length ≤
                    (Phonology.sharedConsonantBoundaries baseline).length &&
                  Preference.repeatedFrameTriples chosen ≤ Preference.repeatedFrameTriples baseline &&
                  chosen.length ≤ baseline.length)
                  s!"«{String.intercalate " " chosen}» добавляет стыки, тройные рамки или лишнее слово."
                checkSpeechGroup "Продолжительные действия в цепочке" chosen
                profiles := profiles.insert profile meaning
                checked := checked + 1
                if chosen.length < baseline.length then shorter := shorter + 1
  IO.println s!"Продолжительные действия в цепочке: {checked} форм, {profiles.size} звуковых профилей, короче — {shorter}."

private def checkHomogeneousPreferenceExamples (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Когда можно снять вложенную рамку")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [short, full, _] := row | none
    return (← codeWord short, ← codeWord full)
  require (rows.length == 2) "Нужны примеры объединения рядов с на и эу."
  for (short, full) in rows do
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрана вложенная форма «{full}».")
    let selected := spokenTokens short
    require (Preference.compactAt .present none address action == selected &&
      sameSuccessfulParse (Preference.parseAt .present none selected)
        (Preference.parseAt .present none (spokenTokens full)) &&
      selected.length + 2 ≤ (spokenTokens full).length)
      s!"«{short}» меняет смысл вложенной формы «{full}»."
    checkSpeechGroup "Модальность.md" selected

  let same : Preference.Action := ⟨"а", ["ки", "на", "тэ", "ву", "на", "нум", "эт"]⟩
  let flat : Preference.Action := ⟨"а", ["ки", "на", "ву", "на", "нум"]⟩
  require (Preference.compactAt .present (some flat) .one same == Preference.short .one)
    "Уже названный ряд должен читаться по контексту независимо от лишней рамки."
  for rest in [
    ["ки", "эла", "тэ", "ву", "эла", "нум", "эт"],
    ["ки", "на", "тэ", "ву", "эу", "нум", "эт"],
    ["ки", "на", "тэ", "о", "ву", "на", "нум", "эт"],
    ["ки", "на", "тэ", "ву", "на", "нум", "эт", "лу"]
  ] do
    let action : Preference.Action := ⟨"а", rest⟩
    require (Preference.normalizeGroups .one action == action)
      s!"Рамка в «{String.intercalate " " rest}» меняет область союза, участника или время."

private def checkSinglePreferenceScopes (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Одна рамка вокруг одной группы")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [short, full, _] := row | none
    return (← codeWord short, ← codeWord full)
  require (rows.length == 3) "Нужны примеры повторной рамки вокруг действия, выбора и части ряда."
  for (short, full) in rows do
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрана повторная рамка в «{full}».")
    let selected := spokenTokens short
    require (Preference.compactAt .present none address action == selected &&
      sameSuccessfulParse (Preference.parseAt .present none selected)
        (Preference.parseAt .present none (spokenTokens full)) &&
      selected.length + 2 ≤ (spokenTokens full).length)
      s!"«{short}» меняет смысл формы «{full}»."
    checkSpeechGroup "Модальность.md" selected

  for rest in [["тэ", "ву", "на", "нум", "эт", "лу"], ["тэ", "о", "нум", "эт"],
      ["тэ", "ву", "на", "о", "нум", "эт"]] do
    let action : Preference.Action := ⟨"а", rest⟩
    require (Preference.normalizeAt .present .one action == action)
      s!"Рамка в «{String.intercalate " " rest}» меняет время или исполнителя."

  for (fallback, time) in [(Logic.Tense.past, "ло"), (.present, "лэ"), (.future, "лу")] do
    for stated in ["ло", "лэ", "лу"] do
      let action : Preference.Action := ⟨"а", ["роки", "на", "тэ", "тэ", "ву", "эт", "эт", stated]⟩
      let rest := ["роки", "на", "ву"] ++ (if stated == time then [] else [stated])
      let expected : Preference.Action := ⟨"а", rest⟩
      let selected := Preference.compactAt fallback none .one action
      require (selected == Preference.sharedFrame .one expected &&
        Preference.parseAt fallback none selected == some (.one, expected) &&
        Preference.parseAt fallback none (Preference.full .one action) == some (.one, expected))
        s!"Время «{stated}» меняет смысл после снятия рамки при общем времени «{time}»."

  let connectors := [Logic.Connector.all, .any, .one]
  let parts := [["ву"], ["нум"], ["ки", "лу"], ["ли", "но"], ["пи", "пи", "ар"]]
  let groups := parts ++ connectors.flatMap (fun connector => parts.flatMap (fun left =>
    parts.map fun right => left ++ connector.word :: right))
  let surround := [([], [])] ++ connectors.flatMap fun connector =>
    [(["роки", connector.word], []), ([], [connector.word, "роки"])]
  let frame (body : List String) : List String := "тэ" :: (body ++ ["эт"])
  let mut profiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut checked := 0
  let mut shortened := 0
  let mut fewerTriples := 0
  for address in [Directives.Addressee.one, .group, .polite] do
    for (before, after) in surround do
      for group in groups do
        let body := if before.isEmpty && after.isEmpty then group else frame group
        let clean := Preference.full address ⟨address.person.word, before ++ body ++ after⟩
        let expected := Preference.parseAt .present none clean
        for nested in [frame body, frame (frame body)] do
          let full := Preference.full address ⟨address.person.word, before ++ nested ++ after⟩
          let some (_, action) := Preference.parse none full |
            throw (IO.userError s!"Не разобрана повторная рамка в «{String.intercalate " " full}».")
          let baseline := Preference.compact none address action
          let selected := Preference.compactAt .present none address action
          let meaning := (address, Preference.normalizeAt .present address action)
          let profile := Phonology.withoutSoundLength (String.join selected)
          require (expected == some meaning && Preference.parseAt .present none selected == expected &&
            Preference.normalizeAt .present address meaning.2 == meaning.2 &&
            (profiles[profile]?).all (· == meaning) && selected.length ≤ baseline.length &&
            Preference.repeatedFrameTriples selected ≤ Preference.repeatedFrameTriples baseline)
            s!"Смысл или звуковая граница меняются в «{String.intercalate " " selected}»."
          checkSpeechGroup "Одна рамка вокруг одной группы" selected
          profiles := profiles.insert profile meaning
          checked := checked + 1
          if selected.length < baseline.length then shortened := shortened + 1
          if Preference.repeatedFrameTriples selected < Preference.repeatedFrameTriples baseline then
            fewerTriples := fewerTriples + 1
  require (shortened > 0 && fewerTriples > 0) "Сокращение повторной рамки должно уменьшать повторы."
  IO.println s!"Повторные рамки: {checked} форм, короче — {shortened}, меньше тройных рамок — {fewerTriples}, звуковых профилей — {profiles.size}."

private def checkTimedPreferenceOperands (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Время действия с дополнением")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [short, full, _] := row | none
    return (← codeWord short, ← codeWord full)
  require (rows.length == 3) "Нужны три примера времени после рамки с дополнением."
  for (short, full) in rows do
    let some (address, action) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрана рамка в «{full}».")
    let selected := spokenTokens short
    require (Preference.compactAt .present none address action == selected &&
      sameSuccessfulParse (Preference.parseAt .present none selected)
        (Preference.parseAt .present none (spokenTokens full)))
      s!"«{short}» меняет смысл формы «{full}»."

  for rest in [["тэ", "о", "нум", "ил", "эт", "лу"], ["тэ", "ву", "эу", "нум", "ил", "эт", "лу"],
      ["тэ", "нум", "ло", "ил", "эт", "лу"]] do
    let action : Preference.Action := ⟨"а", "ки" :: "на" :: rest⟩
    require (Preference.parseAt .present none (Preference.full .one action) == some (.one, action))
      s!"Рамка в «{String.intercalate " " rest}» меняет исполнителя или область времени."

  for before in [[], ["ки", "на"]] do
    let love : Preference.Action := ⟨"а", before ++ ["тэ", "мил", "о", "эт", "лэ"]⟩
    let want : Preference.Action := ⟨"а", before ++ ["ми", "ло"]⟩
    let some (_, read) := Preference.parse none (Preference.sharedFrame .one love) |
      throw (IO.userError "Не разобрано условие с дополнением у «мил».")
    let chosen := Preference.compactAt .present none .one read
    require (Preference.parseAt .present none chosen ==
      some (.one, ⟨"а", before ++ ["мил", "о"]⟩) &&
      Phonology.withoutSoundLength (String.join chosen) !=
        Phonology.withoutSoundLength (String.join (Preference.compactAt .present none .one want)))
      "После переноса времени должны различаться «мил о» и «ми ло»."

  let parts : List (List String × String × List String) := [([], "нум", ["ил"]), (["ли"], "нум", ["ил"]),
    (["ролу"], "нум", ["ка", "ил"]), (["тиа"], "ки", ["куа", "тив"]), (["нэо"], "пи", ["ар"]),
    ([], "пи", ["пи", "ар"]), (["ли", "ролу"], "пи", ["пи", "ар"]), ([], "му", ["ил", "куа", "о"])]
  let connectors := [Logic.Connector.all, .any, .one]
  let surround := [([], [])] ++ connectors.flatMap fun connector =>
    [(["роки", connector.word], []), ([], [connector.word, "роки"])]
  let times := [(Logic.Tense.past, "ло"), (.present, "лэ"), (.future, "лу")]
  let mut profiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut checked := 0
  let mut omitted := 0
  for (fallback, inherited) in times do
    for (_, time) in times do
      for address in [Directives.Addressee.one, .group, .polite] do
        for (before, after) in surround do
          for (modifiers, verb, tail) in parts do
            let restWithTime := before ++ modifiers ++ verb :: time :: tail ++ after
            let action : Preference.Action := ⟨address.person.word, restWithTime⟩
            let framed := before ++ ["тэ"] ++ modifiers ++ (verb :: tail) ++ ["эт", time] ++ after
            let full := Preference.sharedFrame address ⟨address.person.word, framed⟩
            let stated := if time == inherited then [] else [time]
            let expected : Preference.Action := ⟨address.person.word, before ++ modifiers ++ (verb :: stated) ++ tail ++ after⟩
            let selected := Preference.compactAt fallback none address action
            let profile := inherited ++ ":" ++ Phonology.withoutSoundLength (String.join selected)
            require (Preference.parse none full == some (address, action) &&
              Preference.parseAt fallback none selected == some (address, expected) &&
              (profiles[profile]?).all (· == (address, expected)) && selected.length + 2 ≤ full.length)
              s!"«{String.intercalate " " selected}» меняет время, дополнение или звуковую границу."
            checkSpeechGroup "Время внутри действия" selected
            profiles := profiles.insert profile (address, expected)
            checked := checked + 1
            if !selected.contains time then omitted := omitted + 1
  IO.println s!"Время после рамки с дополнением: {checked} форм короче, убрано повторов времени — {omitted}, звуковых профилей с учётом времени контекста — {profiles.size}."

private def checkNestedPreferenceFrames (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "##### Действие внутри группы")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [selected, full, _] := row | none
    return (← codeWord selected, ← codeWord full)
  require (rows.length == 4) "Нужны четыре примера выделения внутри группы."
  for (selected, full) in rows do
    let some (address, wanted) := Preference.parse none (spokenTokens full) |
      throw (IO.userError s!"Не разобрано условие «{full}».")
    let words := spokenTokens selected
    require (Preference.parse none words == some (address, wanted) &&
      Preference.compact none address wanted == words)
      s!"В «{selected}» изменились действия или область союза."
    checkSpeechGroup "Модальность.md" words

  let connectors := [Logic.Connector.all, .any, .one]
  let parts := [["ми"], ["ми", "лэ"], ["мил"], ["мил", "лэ"],
    ["та"], ["та", "лэ"], ["тал"], ["тал", "лэ"], ["ву", "ло"], ["но", "лу"]]
  let joinGroup (connector : Logic.Connector) (groupFirst : Bool) (group other : List String) : List String :=
    let framed := "тэ" :: (group ++ ["эт"])
    if groupFirst then framed ++ (connector.word :: other) else other ++ (connector.word :: framed)
  let mut three : Array (Directives.Addressee × List String) := #[]
  let mut four : Array (Directives.Addressee × List String) := #[]
  for address in [Directives.Addressee.one, .group, .polite] do
    for outer in connectors do
      for inner in connectors do
        for groupFirst in [false, true] do
          for first in parts do
            for second in parts do
              for outside in [["ки"], ["ки", "ло"], ["нум", "лэ"], ["но", "лу"]] do
                three := three.push (address, joinGroup outer groupFirst (first ++ (inner.word :: second)) outside)
            for deepest in connectors do
              for innerFirst in [false, true] do
                let pair := first ++ [deepest.word, "но"]
                let trio := joinGroup inner innerFirst pair ["ву", "ло"]
                four := four.push (address, joinGroup outer groupFirst trio ["ки"])

  let mut timedProfiles : Std.HashMap String (Directives.Addressee × Preference.Action) := {}
  let mut merged := 0
  let mut subjects := 0
  for cases in [three, four] do
    let mut fullProfiles : Std.HashSet String := {}
    let mut compactProfiles : Std.HashSet String := {}
    for (address, rest) in cases do
      let action : Preference.Action := ⟨address.person.word, rest⟩
      let full := Preference.full address action
      let selected := Preference.compact none address action
      let reading := some (address, action)
      require (Preference.parse none full == reading && Preference.parse none selected == reading &&
        selected != full)
        s!"Вложенное условие «{String.intercalate " " selected}» теряет разбор или выделение."
      require ((sharedVowelBoundaries selected).length ≤ (sharedVowelBoundaries full).length &&
        (Phonology.sharedConsonantBoundaries selected).length ≤ (Phonology.sharedConsonantBoundaries full).length)
        s!"Вложенное условие «{String.intercalate " " selected}» добавляет стык одинаковых звуков."
      let sound := Phonology.withoutSoundLength (String.join selected)
      require (!compactProfiles.contains sound)
        s!"Вложенное условие «{String.intercalate " " selected}» совпадает по звуковому профилю."
      fullProfiles := fullProfiles.insert (Phonology.withoutSoundLength (String.join full))
      compactProfiles := compactProfiles.insert sound
      let shortened := Preference.compactAt .present none address action
      let meaning := (address, Preference.normalizeAt .present address action)
      let profile := Phonology.withoutSoundLength (String.join shortened)
      require (Preference.parseAt .present none shortened == some meaning &&
        (timedProfiles[profile]?).all (· == meaning) && shortened.length ≤ selected.length &&
        (sharedVowelBoundaries shortened).length ≤ (sharedVowelBoundaries selected).length &&
        (Phonology.sharedConsonantBoundaries shortened).length ≤ (Phonology.sharedConsonantBoundaries selected).length &&
        Preference.repeatedFrameTriples shortened ≤ Preference.repeatedFrameTriples selected)
        s!"Сокращённая цепочка «{String.intercalate " " shortened}» теряет смысл или границу."
      checkSpeechGroup "Вложенное условие" shortened
      timedProfiles := timedProfiles.insert profile meaning
      if meaning.2.rest.count "тэ" < action.rest.count "тэ" then
        let some (_, spoken) := Preference.parse none shortened |
          throw (IO.userError "Короткую форму нельзя разобрать.")
        require (spoken.rest.count "тэ" < action.rest.count "тэ")
          s!"У «{String.intercalate " " shortened}» сохранилась лишняя вложенная рамка."
        merged := merged + 1
      if selected[4]? == some address.person.word && shortened[4]? != some address.person.word then
        subjects := subjects + 1
    IO.println s!"Условия с вложенными группами: {cases.size}, звуковые профили — {fullProfiles.size} / {compactProfiles.size}."
  IO.println s!"Снято вложение в {merged} из {three.size + four.size} форм, убрано повторных подлежащих — {subjects}, звуковых профилей — {timedProfiles.size}."

private def checkQuantifiedClauses (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "### Кванторы")
  let rows ← strictTableValues sectionLines.tail 2 fun row => do
    let [written, _] := row | none
    codeWord written
  let all := Quantifiers.Quantity.participation .all
  let each := Quantifiers.Quantity.participation .each
  let someone := Quantifiers.Quantity.some
  let people (quantity : Quantifiers.Quantity) (negative := false) : Quantifiers.Argument :=
    .quantified quantity "ир" negative
  let predicate (verb : Voice.Verb) (negative := false) : Voice.Predicate :=
    ⟨verb, negative, .neutral, .implicit, false, none⟩
  let expected : List Quantifiers.Clause := [
    ⟨false, people all, people someone, predicate .love, false⟩,
    ⟨true, people all, people someone, predicate .love, false⟩,
    ⟨false, people all true, people someone, predicate .see, false⟩,
    ⟨false, people all, people someone, predicate .see true, false⟩]
  require (rows.length == expected.length) "Нужны четыре примера области кванторов и отрицания."
  for (written, clause) in rows.zip expected do
    require (Quantifiers.parse (spokenTokens written) == some clause && clause.render == spokenTokens written)
      s!"В «{written}» должны сохраняться порядок, участники и отрицание."

  for (text, mode, jointly) in [("ам ир ко там", all, false), ("мэви ир ко там", each, false),
      ("ам ир ко там наау", all, true)] do
    let clause : Quantifiers.Clause := ⟨false, people mode, .named "там", predicate .build, jointly⟩
    require (Quantifiers.parse (spokenTokens text) == some clause)
      s!"«{text}» меняет способ участия."

  for (long, short) in [("и пи ли иам ир", "и пи нэ ир"), ("и пи ли нэ ир", "и пи ас иам ир"),
      ("ли иам ир мил ам ир", "нэ ир мил ам ир")] do
    let some clause := Quantifiers.parse (spokenTokens long) | throw (IO.userError s!"Не разобрано «{long}».")
    require (clause.renderForSpeech == spokenTokens short &&
      Quantifiers.parse (spokenTokens short) == some clause.compactArguments)
      s!"В «{short}» меняется область отрицания либо теряется граница дополнения."

  let sound := Phonology.withoutSoundLength ∘ String.join
  require (sound ["и", "пи", "иам", "ир"] == sound ["и", "пи", "ам", "ир"] &&
    sound ["и", "пи", "ас", "иам", "ир"] != sound ["и", "пи", "ам", "ир"])
    "Ас должен сохранять различие «кого-нибудь» и «всех» после пи."
  let names := [all, each, someone, .none]
  let phrases := names.flatMap fun quantity => Morphology.nouns.map fun noun => [quantity.word, noun]
  require ((phrases.map sound).eraseDups.length == phrases.length)
    "Кванторы с именами должны различаться при слитном произношении."
  let target := each.word
  let lexicon := Morphology.reservedForms.filter (· != target)
  let splits := lexicon.filter fun word => target.startsWith (Phonology.withoutSoundLength word)
  require (splits.all fun first => lexicon.all fun second => sound [first, second] != target)
    "Мэви совпало с двумя словарными формами подряд."

  let nouns := ["ир", "иру", "ти", "ил", "там", "тив"]
  let mut profiles : Std.HashMap String Quantifiers.Clause := {}
  let mut preferredProfiles : Std.HashMap String Quantifiers.Clause := {}
  let mut marked := 0
  let mut checked := 0
  let mut shorter := 0
  let mut saved := 0
  let mut smoother := 0
  for passive in [false, true] do
    for verb in [Voice.Verb.see, .hear, .listen, .build, .love] do
      for time in [Syntax.Time.implicit, .past, .future] do
        for agent in names do
          for patient in [all, someone, .none] do
            for actor in nouns do
              for item in nouns do
                let clause : Quantifiers.Clause := ⟨passive, .quantified agent actor false,
                  .quantified patient item false, { predicate verb with time := time }, false⟩
                let selected := clause.renderForSpeech
                let profile := sound selected
                require (Quantifiers.parse selected == some clause &&
                  (profiles[profile]?).all (· == clause))
                  s!"«{String.intercalate " " selected}» теряет время, порядок групп или квантор."
                checkSpeechGroup "Порядок кванторов" selected
                profiles := profiles.insert profile clause
                checked := checked + 1
                if selected.contains "ас" then marked := marked + 1
                let (preferred, delimiter) := clause.compactVoice
                let spoken := preferred.render delimiter
                let spokenProfile := sound spoken
                let before := Voice.junctionCount selected
                let after := Voice.junctionCount spoken
                require (({ preferred with passive := clause.passive } : Quantifiers.Clause) == clause &&
                  (preferred.passive == clause.passive || clause.voiceMayChange) &&
                  Quantifiers.parse spoken == some preferred && after ≤ before &&
                  (after < before || spoken.length ≤ selected.length) &&
                  (preferredProfiles[spokenProfile]?).all (· == preferred))
                  s!"«{String.intercalate " " spoken}» меняет квантор или неудачно переставляет участников."
                checkSpeechGroup "Выбор залога с кванторами" spoken
                preferredProfiles := preferredProfiles.insert spokenProfile preferred
                if spoken.length < selected.length then
                  shorter := shorter + 1
                  saved := saved + (selected.length - spoken.length)
                if after < before then smoother := smoother + 1
  IO.println s!"Кванторы с именами: {phrases.length} разных профилей. Кванторы в предложениях: {checked} форм, {profiles.size} звуковых профилей, границу ас получили {marked}."
  IO.println s!"Выбор залога с кванторами: короче — {shorter}, убрано слов — {saved}, меньше стыков — {smoother}, звуковых профилей — {preferredProfiles.size}."

private def checkQuantifiedVoice (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "#### Короткая запись кванторов")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [first, second, _] := row | none
    return (← codeWord first, ← codeWord second)
  require (rows.length == 4) "Нужны четыре примера выбора залога с кванторами."
  for ((first, chosen), mode) in rows.zip [0, 1, 2, 3] do
    let some source := Quantifiers.parse (spokenTokens first) |
      throw (IO.userError s!"Не разобрана фраза «{first}».")
    let selected := source.renderPreferredVoice
    let base := source.renderForSpeech
    require (selected == spokenTokens chosen && source.voiceMayChange &&
      if mode == 3 then Voice.junctionCount selected < Voice.junctionCount base
      else selected.length < base.length)
      s!"«{chosen}» должно сохранять смысл и улучшать звучание или краткость."

  for text in ["иам ир сэ мил рэн ам ир", "иам ир ли сэ пи рэн и", "иам ир сэ пи рэн ли ам ир",
      "нэ ир сэ пи рэн нэ ир"] do
    let some clause := Quantifiers.parse (spokenTokens text) | throw (IO.userError s!"Не разобрано «{text}».")
    require (!clause.voiceMayChange && clause.renderPreferredVoice == clause.renderForSpeech)
      s!"Смена залога меняет область квантора или отрицания в «{text}»."

private def checkRepeatedNegation (markdown : String) : IO Unit := do
  let agrees {α : Type} [BEq α] (read : List String → Option α) (long short : List String) : IO Unit := do
    let expected := read short
    require (expected.isSome && read long == expected)
      s!"«{String.intercalate " " long}» и «{String.intercalate " " short}» должны иметь один разбор."
  let rows := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "### Два `ли` подряд")
    |>.tail
  let rows ← strictTableValues rows 3 fun row => do
    let [long, short, _] := row | none
    return (← codeWord long, ← codeWord short)
  require (rows.length == 5) "Нужны пять примеров с повторением ли."
  for (long, short) in rows do
    let source := spokenTokens long
    let compact := spokenTokens short
    require (source.length == compact.length + 2 || source.length == compact.length + 4)
      s!"В «{long}» сокращаются только целые пары ли."
    if (Syntax.parse compact).isSome then agrees Syntax.parse source compact
    else if (Attribution.parse compact).isSome then agrees Attribution.parse source compact
    else agrees Quantifiers.parse source compact
    checkSpeechGroup "Двойное отрицание" compact

  let some action := Dialogue.Clause.parse ["а", "бу", "му", "ло", "ил", "куа", "и"] |
    throw (IO.userError "Не разобран контекст вопроса о повторной передаче.")
  let some asked := Syntax.parse ["и", "ки"] |
    throw (IO.userError "Не разобран контекст отрицательного ответа.")
  for count in List.range 7 do
    let long := List.replicate count "ли"
    let short := List.replicate (count % 2) "ли"
    let exercise {α : Type} [BEq α] (read : List String → Option α) (before after : List String) : IO Unit :=
      agrees read (before ++ long ++ after) (before ++ short ++ after)
    exercise Syntax.parse ["и"] ["ки"]
    exercise Voice.parse ["там"] ["сэ", "ко", "ло", "рэн", "а"]
    exercise Attempt.parse ["и"] ["мэру", "ло", "ки"]
    exercise Attempt.parse ["и", "мэру", "ло", "тэ", "о"] ["ки", "эт"]
    exercise (Directives.parse (some .one)) ["мо"] ["ки"]
    exercise (Directives.parse none) ["а", "мо"] ["ки"]
    exercise Restriction.parse ["а", "бу"] ["му", "ло", "ил", "куа", "и"]
    exercise Repetitions.parseModifiedMovement ["и"] ["ролу", "ки"]
    exercise (RepeatQuestions.parse [action]) [] ["ролу", "эм"]
    exercise (RepeatQuestions.parse []) ["а", "бу"] ["ролу", "му", "ло", "ил", "куа", "и", "эм"]
    exercise (fun words => TransferAnswers.readQuestion words) ["эмкуа", "а"] ["му", "лу", "ил"]
    exercise (Preference.parse none) ["им", "а", "ми"] ["нум"]
    exercise (Preference.parse none) ["им", "а", "ми", "тэ", "о"] ["нум", "на", "ли", "ки", "эт"]
    exercise (Preference.parse none) ["им", "а", "ми", "тэ", "ли", "ву", "на", "тэ"] ["нум", "эт", "эт"]
    exercise (PolarityAnswers.readReply (some asked)) [] ["ки"]
    exercise Attribution.parse [] ["эли", "у", "ки", "лу"]
    exercise Attribution.parse ["мэн", "о", ","] ["эли", "у", "ли", "ки", "лу"]
    exercise Attribution.parse ["мэн", "о", ",", "ли", "эли", "у"] ["ки", "лу"]

  let positions := List.range 5
  for outer in positions do
    for verb in positions do
      for inner in positions do
        let phrase (negations : Nat → List String) (predicate : List String) :=
          negations outer ++ ["ам", "ир"] ++ negations verb ++ predicate ++ negations inner ++ ["иам", "ир"]
        for predicate in [["пи"], ["сэ", "пи", "рэн"]] do
          agrees Quantifiers.parse (phrase (List.replicate · "ли") predicate)
            (phrase (fun count => List.replicate (count % 2) "ли") predicate)

  require (Quantifiers.parse ["ли", "ли", "и", "пи", "ам", "ир"] == none &&
    Quantifiers.parse ["ам", "ир", "пи", "ли", "ли", "а"] == none)
    "Пара ли перед именной группой требует квантора."
  require ((Repetitions.parseModifiedMovement ["и", "ли", "ролу", "ли", "ки"]).isNone &&
    (RepeatQuestions.parse [] ["а", "бу", "ли", "ролу", "ли", "му", "ло", "ил", "куа", "и", "эм"]).isNone)
    "Ролу разделяет два ли. Отрицание допустимо только до ролу."
  require (PolarityAnswers.readReply (some asked) ["ли"] == some { asked with negative := true } &&
    (PolarityAnswers.readReply (some asked) ["ли", "ли"]).isNone)
    "Ответ ли должен сохранять самостоятельное значение."
  IO.println "Двойное отрицание: 5 примеров, 126 разборов конструкций и 250 комбинаций трёх областей."

private def checkQuantifiedNegation (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "#### Отрицание внутри квантора")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [first, second, _] := row | none
    return (← codeWord first, ← codeWord second)
  require (rows.length == 4) "Нужны четыре примера сокращённого отрицания."
  for (first, short) in rows do
    let some clause := Quantifiers.parse (spokenTokens first) | throw (IO.userError s!"Не разобрано «{first}».")
    let some changed := Quantifiers.parse (spokenTokens short) | throw (IO.userError s!"Не разобрано «{short}».")
    require (clause.renderForSpeech == spokenTokens short && clause.predicate.negative &&
      !changed.predicate.negative && clause.passive == changed.passive &&
      (if clause.passive then clause.patient == changed.patient else clause.agent == changed.agent))
      s!"Сокращение в «{short}» меняет первую группу или её область действия."

  for unchanged in ["иам вус ли сэ пи рэн иам ир", "ли ам ир пи иам ир", "иам ир ли сэ пи рэн и",
      "ам ир ли пи ам ир", "иам там ли сэ ко рэн ам ир наау"] do
    let some clause := Quantifiers.parse (spokenTokens unchanged) |
      throw (IO.userError s!"Не разобрано «{unchanged}».")
    require (Quantifiers.parse clause.renderForSpeech == some clause)
      s!"Сокращение в «{unchanged}» меняет область действия или ухудшает стык."

  let original := spokenTokens "а ли сэ пи рэн иам ир"
  let some passive := Quantifiers.parse original | throw (IO.userError "Не разобран пассив с известным дополнением.")
  require (passive.renderForSpeech == original && passive.renderPreferredVoice == spokenTokens "нэ ир пи а")
    "Смена залога должна позволить сократить отрицание без стыка рэн нэ."

  let all := Quantifiers.Quantity.participation .all
  let outerArguments : List Quantifiers.Argument := [.named "а", .named "вус", .quantified all "ир" false,
    .quantified all "там" false, .quantified .some "ир" false, .quantified .none "там" false,
    .quantified all "ир" true]
  let sound := Phonology.withoutSoundLength ∘ String.join
  let mut profiles : Std.HashMap String Quantifiers.Clause := {}
  let mut voiceProfiles : Std.HashMap String Quantifiers.Clause := {}
  let mut checked := 0
  let mut changed := 0
  let mut shorter := 0
  let mut saved := 0
  let mut voiceShorter := 0
  let mut voiceSaved := 0
  for passive in [false, true] do
    for verb in [Voice.Verb.see, .hear, .listen, .build, .love] do
      for time in [Syntax.Time.implicit, .past, .future] do
        for (written, opposite) in [(Quantifiers.Quantity.some, Quantifiers.Quantity.none), (.none, .some)] do
          for noun in ["ир", "там", "тив", "вус"] do
            for outer in outerArguments do
              let inner : Quantifiers.Argument := .quantified written noun false
              let shorterInner : Quantifiers.Argument := .quantified opposite noun false
              let predicate : Voice.Predicate := ⟨verb, true, .neutral, time, false, none⟩
              let source : Quantifiers.Clause := if passive then ⟨true, inner, outer, predicate, false⟩
                else ⟨false, outer, inner, predicate, false⟩
              let expected := if passive then { source with agent := shorterInner, predicate.negative := false }
                else { source with patient := shorterInner, predicate.negative := false }
              let base := source.render source.markPatientForSpeech
              let selected := source.renderForSpeech
              let read := Quantifiers.parse selected
              let profile := sound selected
              require ((read == some source || read == some expected) && selected.length ≤ base.length &&
                Voice.junctionCount selected ≤ Voice.junctionCount base &&
                (profiles[profile]?).all (· == expected))
                s!"В «{String.intercalate " " selected}» изменились время, квантор или звуковая граница."
              checkSpeechGroup "Отрицание внутри квантора" selected
              profiles := profiles.insert profile expected
              checked := checked + 1
              if read == some expected then changed := changed + 1
              if selected.length < base.length then
                shorter := shorter + 1
                saved := saved + (base.length - selected.length)
              let preferred := source.renderPreferredVoice
              let preferredProfile := sound preferred
              let spokenJunctions := Voice.junctionCount selected
              let preferredJunctions := Voice.junctionCount preferred
              let sameVoice := Quantifiers.parse preferred == read
              let oppositeVoice := Quantifiers.parse preferred == some { expected with passive := !passive }
              require ((sameVoice || (expected.voiceMayChange && oppositeVoice)) &&
                preferredJunctions ≤ spokenJunctions &&
                (preferredJunctions < spokenJunctions || preferred.length ≤ selected.length) &&
                (voiceProfiles[preferredProfile]?).all (fun earlier => earlier == expected ||
                  (expected.voiceMayChange && { earlier with passive := expected.passive } == expected)))
                s!"В «{String.intercalate " " preferred}» смена залога меняет область отрицания либо ухудшает стык."
              checkSpeechGroup "Отрицание при смене залога" preferred
              voiceProfiles := voiceProfiles.insert preferredProfile expected
              if preferred.length < selected.length then
                voiceShorter := voiceShorter + 1
                voiceSaved := voiceSaved + (selected.length - preferred.length)
  IO.println s!"Отрицание при кванторах: {checked} форм, квантор изменён в {changed}, короче — {shorter}, убрано слов — {saved}, звуковых профилей — {profiles.size}."
  IO.println s!"Отрицание при смене залога: ещё короче — {voiceShorter}, убрано слов — {voiceSaved}, звуковых профилей — {voiceProfiles.size}."

private def checkAgreements (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "### Согласие и отказ")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [question, response, _] := row | none
    return (← codeWord question, ← codeWord response)
  let readings : List (Particles.Answer × Bool × Bool) := [
    (.confirm, true, false), (.deny, true, false), (.confirm, false, false),
    (.deny, false, false), (.confirm, false, true)]
  require (rows.length == readings.length) "В модальности нужны примеры согласия и отказа."
  for ((question, response), (answer, thanks, repeated)) in rows.zip readings do
    let words := spokenTokens response
    let questioned := PolarityAnswers.readQuestionedAction [] (spokenTokens question)
    let some action := questioned |
      throw (IO.userError s!"Не читается вопрос «{question}».")
    require (action.repeated == repeated &&
      PolarityAnswers.readAgreement questioned words == some ⟨action, answer, thanks⟩)
      s!"Ответ «{response}» на «{question}» меняет вопрос, согласие или благодарность."
    checkSpeechGroup "Модальность.md" words

  let mut questions := 0
  let mut answers := 0
  for clause in additionContexts ++ scopedAdditionContexts do
    for repeated in [false, true] do
      let action : PolarityAnswers.QuestionedAction :=
        .event (if repeated then RepeatQuestions.resolved clause else clause) repeated none
      let body := if repeated then (RepeatQuestions.full clause).dropLast else clause.render
      let changed : PolarityAnswers.QuestionedAction :=
        .event (if repeated then RepeatQuestions.resolved clause else clause) (!repeated) none
      require ((PolarityAnswers.readQuestionedAction [] body).isNone)
        "Утверждение прочитано как вопрос без вопросительной частицы."
      if repeated then
        let short := RepeatQuestions.short clause.negative clause.time
        require (PolarityAnswers.readQuestionedAction [clause] short == some action &&
          (PolarityAnswers.readQuestionedAction [] short).isNone &&
          PolarityAnswers.readQuestionedAction [clause, clause] short == some action)
          "Короткий вопрос о повторе читается без однозначного контекста или меняет смысл."
      for marker in [Particles.Question.neutral, .biased .confirm, .biased .deny] do
        let context := PolarityAnswers.readQuestionedAction [] (body ++ [marker.word])
        require (context == some action && (PolarityAnswers.readAgreement context ["малу"]).isNone)
          "Общий вопрос теряет содержание или принимает одну благодарность за ответ."
        questions := questions + 1
        for answer in [Particles.Answer.confirm, .deny] do
          for thanks in [false, true] do
            let agreement : PolarityAnswers.Agreement := ⟨action, answer, thanks⟩
            let words := agreement.words
            require (PolarityAnswers.readAgreement context words == some agreement &&
              PolarityAnswers.compactAgreement context agreement == some words &&
              (PolarityAnswers.compactAgreement (some changed) agreement).isNone &&
              (PolarityAnswers.readAgreement none words).isNone &&
              (Phonology.sharedVowelBoundaries words).isEmpty &&
              (Phonology.sharedConsonantBoundaries words).isEmpty)
              "Краткий ответ меняет вопрос, благодарность или добавляет повторный стык."
            answers := answers + 1
  IO.println s!"Согласие и отказ: проверено вопросов — {questions}, ответов — {answers}, примеров — {rows.length}."

private def checkQuantifiedAgreements (markdown : String) : IO Unit := do
  let rows ← strictTableValues (sectionLines markdown "#### Ответ на вопрос с квантором") 4 fun row => do
    let [question, answer, full, _] := row | none
    return (← codeWord question, ← codeWord answer, ← codeWord full)
  require (rows.length == 5) "Нужно пять примеров короткого ответа на вопрос с квантором."
  for (question, answer, full) in rows do
    let active := PolarityAnswers.readQuestionedAction [] (spokenTokens question)
    let some agreement := PolarityAnswers.readAgreement active (spokenTokens answer) |
      throw (IO.userError s!"Не разобран ответ «{answer}» на «{question}».")
    let some wanted := ConditionalReplies.anchor agreement |
      throw (IO.userError s!"Не восстановлен ответ на «{question}».")
    require (wanted.words == spokenTokens full && wanted.words.length > 1)
      s!"«{full}» должно сохранять смысл и точку зрения отвечающего."
    let reply : ConditionalReplies.Reply := ⟨agreement, .one, wanted⟩
    let shortCondition := agreement.words ++ ["им", "а", "ми"]
    require (ConditionalReplies.read active shortCondition == some reply &&
      ConditionalReplies.read active (ConditionalReplies.full reply) == some reply &&
      ConditionalReplies.compact active reply == some shortCondition)
      s!"Краткий ответ с условием меняет смысл «{full}»."
    for words in [spokenTokens question, spokenTokens answer, wanted.words] do
      checkSpeechGroup "Ответ с квантором" words
      require ((sharedVowelBoundaries words).isEmpty && (Phonology.sharedConsonantBoundaries words).isEmpty)
        s!"В «{String.intercalate " " words}» есть стык одинаковых звуков."

  let named : List Quantifiers.Argument := [.named "а", .named "и", .named "там"]
  let arguments (quantities : List Quantifiers.Quantity) :=
    named ++ quantities.flatMap fun quantity =>
      [Quantifiers.Argument.quantified quantity "ир" false, .quantified quantity "ир" true]
  let agents := arguments [.participation .all, .participation .each, .some, .none]
  let patients := arguments [.participation .all, .some, .none]
  let switch : Quantifiers.Argument → Quantifiers.Argument
    | .named "а" => .named "и"
    | .named "и" => .named "а"
    | argument => argument
  let mut rejected := 0
  let mut questions := 0
  let mut answers := 0
  for passive in [false, true] do
    for agent in agents do
      for patient in patients do
        let groupings := match agent with
          | .quantified (.participation .all) _ _ => [false, true]
          | _ => [false]
        for jointly in groupings do
          for verb in [Voice.Verb.see, .hear, .listen, .build, .love, .know] do
            for time in [Syntax.Time.implicit, .past] do
              for negative in [false, true] do
                let spatial := if time == .past then some (Syntax.Relation.location, Syntax.Place.garden) else none
                let clause : Quantifiers.Clause := ⟨passive, agent, patient,
                  ⟨verb, negative, .neutral, time, false, spatial⟩, jointly⟩
                let body := clause.render clause.markPatientForSpeech
                let original : PolarityAnswers.QuestionedAction := .quantified clause none
                let different : PolarityAnswers.QuestionedAction := .quantified clause.complement none
                let respondent := { clause with agent := switch agent, patient := switch patient }
                for marker in [Particles.Question.neutral, .biased .confirm, .biased .deny] do
                  let active := PolarityAnswers.readQuestionedAction [] (body ++ [marker.word])
                  if agent == patient && [.named "и", .named "а"].contains agent then
                    require (active.isNone && (YesNoQuestions.parse (body ++ [marker.word])).isNone)
                      "Один и тот же собеседник в двух ролях требует сии."
                    rejected := rejected + 1
                    continue
                  require (active == some original && (PolarityAnswers.readAgreement active ["малу"]).isNone)
                    s!"В вопросе «{String.intercalate " " body}» изменились время, роли или кванторы."
                  questions := questions + 1
                  for answer in [Particles.Answer.confirm, .deny] do
                    let expected := if answer == .confirm then respondent else respondent.complement
                    for thanks in [false, true] do
                      let agreement : PolarityAnswers.Agreement := ⟨original, answer, thanks⟩
                      let words := agreement.words
                      require (PolarityAnswers.readAgreement active words == some agreement &&
                        agreement.quantifiedReply == some (expected, none) &&
                        PolarityAnswers.compactAgreement active agreement == some words &&
                        (PolarityAnswers.compactAgreement (some different) agreement).isNone &&
                        (PolarityAnswers.readAgreement none words).isNone &&
                        (sharedVowelBoundaries words).isEmpty && (Phonology.sharedConsonantBoundaries words).isEmpty)
                        "Короткий ответ меняет область вопроса, участников или благодарность."
                      answers := answers + 1

  require (questions == 16560 && answers == 66240 && rejected == 288)
    "Сверь матрицу вопросов с двумя участниками и отрицательные пробы."
  let soon := PolarityAnswers.readQuestionedAction [] ["лулу", "ам", "ир", "пи", "а", "эм"]
  let final := PolarityAnswers.readQuestionedAction [] ["ам", "ир", "пи", "а", "лулу", "эм"]
  let expected := PolarityAnswers.readQuestionedAction [] ["ли", "ам", "ир", "пи", "лу", "и", "лулу", "эм"]
  let reply := (PolarityAnswers.readAgreement soon ["ли"]).bind ConditionalReplies.anchor
  require (soon.isSome && soon == final && expected.isSome &&
    (reply.bind (fun action => PolarityAnswers.readQuestionedAction [] (action.words ++ ["эм"]))) == expected &&
    (PolarityAnswers.readQuestionedAction [] ["лулу", "ам", "ир", "пи", "ло", "а", "эм"]).isNone)
    "При развёртывании ответа должно сохраняться близкое будущее."
  let uncertain := PolarityAnswers.readQuestionedAction [] ["аа", "пи", "иам", "там", "эм"]
  let uncertainReply := PolarityAnswers.readAgreement uncertain ["ли"]
  require (uncertainReply.isSome && (uncertainReply.bind ConditionalReplies.anchor).isNone)
    "Неясное местоимение допускает ответ на вопрос, а развёртывание требует ясного участника."
  IO.println s!"Ответы на вопросы с кванторами: {rows.length} примеров, {questions} вопросов и {answers} ответов."

private def checkConditionalReplyExamples (markdown : String) : IO Unit := do
  let sectionLines := (markdown.splitOn "\n").dropWhile (·.trimAscii.toString != "#### Да, если хочешь")
  let rows ← strictTableValues sectionLines.tail 3 fun row => do
    let [question, short, full] := row | none
    return (← codeWord question, ← codeWord short, ← codeWord full)
  require (rows.length == 4) "Нужны четыре примера условных ответов."
  let mut saved := 0
  for (question, short, full) in rows do
    let context := PolarityAnswers.readQuestionedAction [] (spokenTokens question)
    let shortWords := spokenTokens short
    let fullWords := spokenTokens full
    let some reply := ConditionalReplies.read context fullWords |
      throw (IO.userError s!"Не разбирается полное условие «{full}».")
    require (ConditionalReplies.read context shortWords == some reply &&
      ConditionalReplies.compact context reply == some shortWords &&
      fullWords.length == shortWords.length + reply.wanted.words.length + 2)
      s!"В «{short}» меняется условие из «{full}»."
    checkSpeechGroup "Модальность.md" shortWords
    saved := saved + (fullWords.length - shortWords.length)
  IO.println s!"Условные ответы в справочнике: примеров — {rows.length}, убрано слов — {saved}."

private def conditionalReplyClauses : List Dialogue.Clause :=
  let movement := (movementPhrases [.past, .present, .future]).filter fun phrase =>
    phrase.travel == .go && (phrase.spatial == none || phrase.spatial == some (.location, .garden))
  let rolePeople : List (Option Syntax.Person) := [none, some .speaker, some .listener, some .man, some .we]
  let transfers := Syntax.Person.all.flatMap fun actor =>
    rolePeople.flatMap fun source => rolePeople.flatMap fun recipient =>
    [TransferAnswers.Action.take, .give].flatMap fun action =>
    [false, true].flatMap fun negative =>
      let event : Restriction.Event := ⟨actor, negative, .neutral, action, .future, false, .water, source, recipient⟩
      let scopes : List Restriction.Scope := [.actor, .action, .item, .source, .recipient]
      let restrictions := none :: (scopes.filter (·.hasTarget event)).map some
      restrictions.map fun restriction => Dialogue.Clause.transfer ⟨event, restriction⟩
  movement.map .movement ++ transfers

private def checkConditionalReplyProfiles : IO Unit := do
  let switch : Syntax.Person → Syntax.Person := fun person =>
    if person == .speaker then .listener else if person == .listener then .speaker else person
  let known : Syntax.Person → Bool := fun person =>
    !([.we, .exclusive, .youPlural, .polite] : List Syntax.Person).contains person
  let namedDifferent : Preference.Action := ⟨"и", ["нум"]⟩
  let mut checked := 0
  let mut shortened := 0
  for clause in conditionalReplyClauses do
    let (peopleKnown, switched, hasRestriction) ← match clause with
      | .movement phrase =>
        pure (known phrase.person, Dialogue.Clause.movement { phrase with person := switch phrase.person }, false)
      | .transfer reading =>
        let event := reading.event
        let source := event.source.map switch
        let recipient := event.recipient.map switch
        pure (known event.actor && event.source.all known && event.recipient.all known,
          Dialogue.Clause.transfer { reading with event := { event with actor := switch event.actor, source, recipient } },
          reading.scope.isSome)
      | .quantified _ => throw (IO.userError "В этом переборе нужны движение и передача.")
    for repeated in [false, true] do
      let timing : Option TemporalAdverbs.Adverb :=
        if repeated && clause.time == .future then some (.brieflyAt .soon) else none
      let action : PolarityAnswers.QuestionedAction := .event clause repeated timing
      let active := some action
      for answer in [Particles.Answer.confirm, .deny] do
        for thanks in [false, true] do
          let agreement : PolarityAnswers.Agreement := ⟨action, answer, thanks⟩
          let anchor := ConditionalReplies.anchor agreement
          let address := if thanks then Directives.Addressee.polite else .one
          let bare := agreement.words ++ Preference.short address
          let available := peopleKnown && !(answer == .deny && hasRestriction)
          require (anchor.isSome == available)
            "Короткое условие разрешено без понятных участников или потеряно при ясном вопросе."
          let explicit : ConditionalReplies.Reply := ⟨agreement, address, namedDifferent⟩
          require (ConditionalReplies.compact active explicit == some (ConditionalReplies.full explicit) &&
            ConditionalReplies.read active (ConditionalReplies.full explicit) == some explicit)
            "Краткий ответ скрывает другое названное желание."
          if let some wanted := anchor then
            let reply : ConditionalReplies.Reply := ⟨agreement, address, wanted⟩
            let polarity := if answer == .confirm then clause.negative else !clause.negative
            let corrected := switched.withTimeAndPolarity clause.time polarity
            let expected : PolarityAnswers.QuestionedAction := .event corrected repeated timing
            let changed : PolarityAnswers.QuestionedAction := .event clause (!repeated) timing
            require (PolarityAnswers.readQuestionedAction [] (wanted.words ++ ["эм"]) == some expected &&
              ConditionalReplies.read active bare == some reply &&
              ConditionalReplies.read active (ConditionalReplies.full reply) == some reply &&
              ConditionalReplies.compact active reply == some bare &&
              (ConditionalReplies.compact (some changed) reply).isNone && (ConditionalReplies.read none bare).isNone &&
              [agreement.words, Preference.short address].all (fun group =>
                (sharedVowelBoundaries group).isEmpty && (Phonology.sharedConsonantBoundaries group).isEmpty))
              "При сокращении меняются участники, условия или область отрицания."
            shortened := shortened + 1
          else
            require ((ConditionalReplies.read active bare).isNone)
              "Восстановлено условие без однозначного действия."
          checked := checked + 1
  IO.println s!"Условные ответы: проверено — {checked}, краткая форма подошла в {shortened} случаях."

private def dialogueTurns (markdown : String) : IO (List String) := do
  let rows ← strictTableByHeader (markdown.splitOn "\n") ["Кто", "Laiu", "По-русски"]
  require (!rows.isEmpty) "Таблица диалога не содержит реплик."
  rows.mapM fun row => do
    let [speaker, written, _] := row | throw (IO.userError s!"Неверный формат реплики: {row}.")
    require (speaker == "А" || speaker == "Б") s!"Неизвестный участник диалога: {speaker}."
    let ["", text, ""] := written.splitOn "**" | throw (IO.userError s!"Не читается реплика: {written}.")
    pure text

private def checkGardenDialogue (turns : List String) : IO Unit := do
  require (!turns.isEmpty) "В разговоре в саду не найдены реплики."
  let known := Morphology.reservedForms
  let mut boundaries := []
  let mut consonantBoundaries := []
  let mut wordCount := 0
  let mut temporalQuestion := none
  let mut spatialQuestion := none
  let mut spatialReplies := 0
  for text in turns do
    let groups := (speechGroups text).filter (!·.isEmpty)
    let phrase := groups.flatten
    wordCount := wordCount + phrase.length
    for word in phrase do
      require (known.contains word) s!"Реплика «{text}»: неизвестное слово «{word}»."
    require (Frames.balances phrase) s!"Реплика «{text}»: нарушены границы рамки."
    for group in groups do
      checkSpeechGroup "Разговор в саду.md" group
      if temporalQuestion.isSome then
        let event := if group.head? == some "луа" then group.tail else group
        require ((TimeAnswers.recover temporalQuestion event).isSome)
          s!"Не удалось понять ответ о времени «{String.intercalate " " group}»."
      temporalQuestion := TimeAnswers.readQuestion group
      if group != ["мали"] then
        if spatialQuestion.isSome then
          let some full := SpatialAnswers.recover spatialQuestion group |
            throw (IO.userError s!"Не разобран ответ о месте «{String.intercalate " " group}».")
          require (SpatialAnswers.compact spatialQuestion full == group)
            s!"В разговоре в саду ответ «{String.intercalate " " group}» можно сократить."
          spatialReplies := spatialReplies + 1
        spatialQuestion := SpatialAnswers.readQuestion group (some .one)
      match group.head? with
      | some "эмбо" | some "эмкуа" | some "эмэн" =>
        require (spatialQuestion.isSome)
          s!"В разговоре в саду не удалось прочитать вопрос «{String.intercalate " " group}»."
      | _ => pure ()
    boundaries := boundaries ++ groups.flatMap sharedVowelBoundaries
    consonantBoundaries := consonantBoundaries ++ groups.flatMap Phonology.sharedConsonantBoundaries
  require (spatialReplies == 2 && spatialQuestion.isNone) "В саду нужны два ответа о месте."
  IO.println s!"Разговор в саду: {turns.length} реплик, восстановлены {spatialReplies} ответа о месте."
  IO.println s!"Слов в диалоге: {wordCount}."
  let detail := if boundaries.isEmpty then "" else s!" ({formatBoundaries boundaries})"
  IO.println s!"Стыков одинаковых гласных внутри реплик — {boundaries.length}{detail}."
  IO.println s!"Стыков одинаковых согласных внутри реплик — {consonantBoundaries.length} ({formatBoundaries consonantBoundaries})."

private def laiuSyllables (text : String) : Nat :=
  ((tokens text).map Phonology.syllableCount).sum

private def russianSyllables (text : String) : Nat :=
  (text.toLower.toList.filter ("аеёиоуыэюя".toList.contains ·)).length

private def checkBenchmarks (markdown : String) : IO (List String) := do
  let table ← strictTableByHeader (sectionLines markdown "## Краткость в сопоставимых фразах")
    ["Laiu", "По-русски", "Буквы", "Слова", "Слоги"]
  let totals := table.filter (fun row => row.head? == some "Всего")
  let examples := table.filter (fun row => row.head? != some "Всего")
  let rows ← examples.mapM fun row => do
    let [laiu, russian, letters, words, syllables] := row |
      throw (IO.userError s!"Неверная строка сравнения: {row}.")
    let some laiu := codeWord laiu | throw (IO.userError s!"Фраза Laiu не заключена в кодовые отметки: {laiu}.")
    return (laiu, russian, letters, words, syllables)
  require (rows.length == 24 && totals.length == 1) "Ожидаются 24 фразы и одна строка итогов."
  for (laiu, russian, letters, words, syllables) in rows do
    let expectedLetters := comparison (cyrillicLetters laiu) (cyrillicLetters russian)
    let expectedWords := comparison (tokens laiu).length (tokens russian).length
    let expectedSyllables := comparison (laiuSyllables laiu) (russianSyllables russian)
    require (letters == expectedLetters && words == expectedWords && syllables == expectedSyllables)
      s!"Фраза «{laiu}»: ожидается {expectedLetters} букв, {expectedWords} слов и {expectedSyllables} слогов."
    require (Frames.balances (tokens laiu)) s!"Разорванная рамка тэ … эт: «{laiu}»."
    for token in tokens laiu do
      require (Morphology.reservedForms.contains token) s!"Фраза «{laiu}»: неизвестное слово «{token}»."
  let left := rows.map (fun (laiu, _, _, _, _) => laiu)
  let right := rows.map (fun (_, russian, _, _, _) => russian)
  let totalLetters := comparison (left.map cyrillicLetters).sum (right.map cyrillicLetters).sum
  let totalWords := comparison (left.flatMap tokens).length (right.flatMap tokens).length
  let totalSyllables := comparison (left.map laiuSyllables).sum (right.map russianSyllables).sum
  require (totals == [["Всего", toString rows.length, totalLetters, totalWords, totalSyllables]])
    s!"Строка «Всего»: ожидается {rows.length} фраз, {totalLetters} букв, {totalWords} слов и {totalSyllables} слогов."
  let laiuWords := left.flatMap tokens
  let boundaries := left.flatMap (sharedVowelBoundaries ∘ tokens)
  IO.println s!"Краткость: {rows.length} фраз, буквы {totalLetters}, слова {totalWords}, слоги {totalSyllables} (Laiu / русский)."
  IO.println s!"Laiu: {(laiuWords.map Phonology.glyphBases).sum} основных знаков письма, {(laiuWords.map Phonology.vowelBeats).sum} гласных долей."
  let syllables := (laiuWords.map Phonology.syllableCount).sum
  let closed := (laiuWords.map Phonology.closedSyllableCount).sum
  IO.println s!"Слоги Laiu: {syllables - closed} открытых и {closed} закрытых."
  IO.println s!"Стыки одинаковых гласных ({boundaries.length}): {formatBoundaries boundaries}."
  return left

private def checkSpokenChallenge (markdown : String) (benchmark : List String) : IO Unit := do
  let table ← strictTableByHeader (sectionLines markdown "### Сопоставление с английским и мандаринским")
    ["Laiu", "English", "普通话", "Pīnyīn", "Слоги"]
  let totals := table.filter (fun row => row.head? == some "Всего")
  let examples := table.filter (fun row => row.head? != some "Всего")
  let rows ← examples.mapM fun row => do
    let [laiu, english, hanzi, pinyin, syllables] := row |
      throw (IO.userError s!"Неверная строка сравнения с другими языками: {row}.")
    let some laiu := codeWord laiu | throw (IO.userError s!"Фраза Laiu не заключена в кодовые отметки: {laiu}.")
    return (laiu, english, hanzi, pinyin, syllables)
  let forms := rows.map (·.1)
  require (rows.length == 12 && totals.length == 1 && forms.eraseDups.length == forms.length &&
      forms.all benchmark.contains)
    "Для сравнения нужны 12 разных фраз из основной таблицы."
  let mut totalLaiu := 0
  let mut totalEnglish := 0
  let mut totalMandarin := 0
  for (laiu, english, hanzi, pinyin, syllables) in rows do
    let laiuCount := laiuSyllables laiu
    let englishCount := (tokens (english.replace "·" " ")).length
    let mandarinCount := (tokens pinyin).length
    let characters := (hanzi.toList.filter (fun c => 0x4E00 ≤ c.toNat && c.toNat ≤ 0x9FFF)).length
    let expected := s!"{laiuCount} / {englishCount} / {mandarinCount}"
    require (mandarinCount == characters && englishCount > 0 && syllables == expected)
      s!"Фраза «{laiu}»: ожидается {expected} слогов. Иероглифов в мандаринском варианте: {characters}."
    totalLaiu := totalLaiu + laiuCount
    totalEnglish := totalEnglish + englishCount
    totalMandarin := totalMandarin + mandarinCount
  let expected := s!"{totalLaiu} / {totalEnglish} / {totalMandarin}"
  require (totals == [["Всего", toString rows.length, "", "", expected]])
    s!"Сопоставление речи: ожидается {expected} слогов."
  IO.println s!"Краткость речи: {rows.length} фраз, {expected} слогов (Laiu / английский / мандаринский)."

private def writtenWithPairs (pairs : List (Char × Char)) : List Script.Glyph → Nat
  | first :: second :: rest =>
    if first.count == .single && second.count == .single && pairs.contains (first.sound, second.sound)
    then 1 + writtenWithPairs pairs rest
    else 1 + writtenWithPairs pairs (second :: rest)
  | rest => rest.length

private def firstThreeLigatures : List (Char × Char) := [('к', 'и'), ('л', 'и'), ('э', 'м')]

private def checkLigatures (phrases : List String) : IO Unit := do
  let mut counts : Std.HashMap (Char × Char) Nat := {}
  let mut ordinary := 0
  let mut initial := 0
  let mut compact := 0
  for word in phrases.flatMap spokenTokens do
    let some glyphs := Script.encode word |
      throw (IO.userError s!"Слово «{word}» не представимо обычными знаками.")
    let joined := Script.compactGlyphs glyphs
    require (Script.decodeCompact joined == some word)
      s!"Связки меняют чтение слова «{word}»."
    for (first, second) in glyphs.zip glyphs.tail do
      if first.count == .single && second.count == .single && first.sound != second.sound then
        let pair := (first.sound, second.sound)
        counts := counts.insert pair (counts.getD pair 0 + 1)
    ordinary := ordinary + glyphs.length
    initial := initial + writtenWithPairs firstThreeLigatures glyphs
    compact := compact + joined.length
  let byFrequency := counts.toList.mergeSort fun first second => first.2 ≥ second.2
  let best := byFrequency.take 3
  require (ordinary - initial == (best.map Prod.snd).sum)
    "Первоначальный набор из трёх связок не достигает верхней границы для этого корпуса."
  let cutoff := (best.getLast?.map Prod.snd).getD 0
  let ranked := (byFrequency.takeWhile (fun pair => pair.2 ≥ cutoff)).map
    fun ((first, second), count) => s!"{String.ofList [first, second]} ({count})"
  IO.println s!"Связки: {phrases.length} фраз, {ordinary} / {initial} / {compact} знаков. {String.intercalate ", " ranked}."

private def checkLuLigature (phrases : List String) : IO Unit := do
  let four := firstThreeLigatures ++ [('в', 'э')]
  let chosen := ('л', 'у')
  let letters := Lexicon.vowels ++ Phonology.consonants
  let candidates := letters.flatMap fun first =>
    (letters.filter fun second => first != second && !four.contains (first, second)).map
      fun second => (first, second)
  let glyphs := (phrases.flatMap spokenTokens).filterMap Script.encode
  require (glyphs.length == (phrases.flatMap spokenTokens).length) "В пробе связок есть неизвестные знаки."
  let cost (pairs : List (Char × Char)) := (glyphs.map (writtenWithPairs pairs)).sum
  let baseline := cost four
  let withLu := cost (chosen :: four)
  let actual := (glyphs.map (fun word => (Script.compactGlyphs word).length)).sum
  require (withLu == actual && withLu < baseline &&
    candidates.all (fun candidate => withLu ≤ cost (candidate :: four)))
    "Лу не даёт наибольшего сокращения среди проверенных пар разных звуков."
  IO.println s!"Связка лу: {candidates.length} вариантов, {phrases.length} фраз, {baseline} / {withLu} знаков с четырьмя и пятью связками."

private def checkVeLigature : IO Unit := do
  let roles := Morphology.activityRoles
  let courtesy := Syntax.Person.polite
  let forms := roles.map Morphology.ActivityRole.word ++
    [courtesy.clearWord, Morphology.clearPossessiveForm courtesy] ++ Morphology.repetitionForms
  for word in forms do
    let some glyphs := Script.encodeCompact word |
      throw (IO.userError s!"Слово «{word}» не представимо компактными знаками.")
    let joined := glyphs.filter (· == .joined .ve)
    require (joined.length == 1 && Script.decodeCompact glyphs == some word)
      s!"Связка вэ не сохраняет «{word}» с экономией одного знака."
  let singular := roles.filter (!·.plural) |>.map Morphology.ActivityRole.word
  let ordinary := (singular.map Phonology.glyphBases).sum
  let glyphs := singular.filterMap Script.encode
  let three := (glyphs.map (writtenWithPairs firstThreeLigatures)).sum
  let four := (glyphs.map (writtenWithPairs (firstThreeLigatures ++ [('в', 'э')]))).sum
  IO.println s!"Связка вэ: {forms.length} форм; роли в единственном числе — {ordinary} / {three} / {four} знаков (обычное письмо, три и четыре связки)."

private def lengthCollisions (forms : List String) (normalize : String → String) : List (List String) :=
  let profiles := forms.map normalize
  profiles.eraseDups.filterMap fun profile =>
    let words := (forms.zip profiles).filterMap fun (word, signature) =>
      if signature == profile then some word else none
    if words.length > 1 then some words else none

private def showLengthContrasts : IO Unit := do
  let groups := lengthCollisions (Lexicon.forms Lexicon.entries) Phonology.withoutVowelLength
  IO.println s!"Словарные ряды, различимые только по долготе: {groups.length}."
  for group in groups do
    IO.println (String.intercalate " / " group)
  let forms := Morphology.reservedForms.eraseDups
  let consonantOnly := lengthCollisions forms Phonology.withoutConsonantLength
  let jointly := (lengthCollisions forms Phonology.withoutSoundLength).filter fun group =>
    ((group.map Phonology.withoutVowelLength).eraseDups).length > 1
  IO.println s!"Среди {forms.length} форм совпадения при потере только долготы согласных — {consonantOnly.length}."
  IO.println s!"Дополнительные совпадения при потере обеих долгот — {jointly.length}."
  for group in consonantOnly ++ jointly do
    IO.println (String.intercalate " / " group)

private def showSoundMergers : IO Unit := do
  let noWitness := fun pairs => pairs.filter fun (first, second) =>
    (Phonology.mergerCollisionWitness first second).isNone
  let vowelSafe := noWitness Phonology.vowelPairs
  let consonantSafe := noWitness Phonology.consonantPairs
  require vowelSafe.isEmpty "Для слияния гласных не найдено столкновение в нынешнем инвентаре."
  require consonantSafe.isEmpty "Для слияния согласных не найдено столкновение в нынешнем инвентаре."
  IO.println s!"Слияния гласных: {Phonology.vowelPairs.length} пары, каждая сталкивает формы текущего инвентаря."
  IO.println s!"Слияния согласных: {Phonology.consonantPairs.length} пары, каждая сталкивает формы текущего инвентаря."
  let exactBoundaries := Phonology.lexicalBoundaryCollisions id
  let lostDuration := Phonology.lexicalBoundaryCollisions Phonology.withoutSoundLength
  require (exactBoundaries == [("ики", ["и", "ки"]), ("иру", ["и", "ру"]),
      ("уки", ["у", "ки"]), ("оки", ["о", "ки"])])
    "Изменился список точных коллизий границ в коротких фразах движения."
  require (lostDuration.length == 11) "Изменилось число совпадений при потере границ и долготы."
  IO.println s!"Границы в 39 простых фразах: точных коллизий — {exactBoundaries.length}, при потере долготы — {lostDuration.length}."

private def checkEmotionalSpeech (markdown : String) : IO Unit := do
  let roots := [("тим", 1, 1, [("ти", "им")]), ("ро", 1, 0, []), ("мэло", 2, 0, []),
    ("рэл", 1, 1, []), ("нэм", 1, 1, [("нэ", "эм")]), ("мэу", 2, 0, [])]
  require (roots.map Prod.fst == Modality.emotionalVerbs) "Неполный набор глаголов чувств."
  for (verb, syllables, closed, splits) in roots do
    let family := verb :: Morphology.verbNounSuffixes.flatMap fun suffix =>
      [verb ++ suffix, verb ++ suffix ++ "ам"]
    require ((family.map Phonology.withoutSoundLength).eraseDups.length == 13)
      s!"Внутри семьи «{verb}» есть совпадение."
    checkNewRoot verb family syllables closed splits
  let rows ← strictTableValues (sectionLines markdown "## Как сокращать реплики") 3 fun row => do
    let [full, short, _] := row | none
    return (← codeWord full, ← codeWord short)
  require (rows.length == 12 && rows.eraseDups.length == 12) "Проверь таблицу кратких реплик."
  for (full, short) in rows do
    let words := spokenTokens full
    let reduced := spokenTokens short
    let valid := match EmotionalContent.parseUtterance words, FlatSpeech.parse words with
      | some u, none =>
        let chosen := (EmotionalContent.compactAddressed? (some .one) u).orElse fun _ => u.compact?
        chosen == some reduced && EmotionalContent.parseAddressed (some .one) reduced == some u
      | none, some c => c.renderFull == words && c.compact? == some reduced &&
          FlatSpeech.parseFinished reduced == some c
      | _, _ => false
    require valid s!"Не восстановлена реплика «{short}» из «{full}»."
  let mut replies := 0
  for verb in Modality.emotionalVerbs do
    for negative in [false, true] do
      for time in [Syntax.Time.implicit, .past, .present, .future] do
        for marker in ["эм", "лам", "лим"] do
          for obj in [[], ["и"], ["ил"]] do
            let verbal := verb :: time.words
            let short := (if negative then ["ли"] else []) ++ verbal ++ obj ++ [marker]
            let full := "а" :: short
            let active := some Directives.Addressee.one
            if verb == "мэу" && !obj.isEmpty then
              require ((YesNoQuestions.parseAddressed active short).isNone &&
                (EmotionalContent.parseAddressed active short).isNone &&
                (Modality.parse (["а", "ми"] ++ short.dropLast)).isNone)
                s!"Неожиданное прямое дополнение «{short}»."
              continue
            let some parsed := YesNoQuestions.parse full |
              throw (IO.userError s!"Не разобран вопрос «{full}».")
            let .emotion action := parsed.predicate |
              throw (IO.userError s!"Чужой предикат «{full}».")
            require (YesNoQuestions.parseAddressed active short == some parsed &&
              YesNoQuestions.renderAddressed active parsed == short &&
              EmotionalContent.parseAddressed active short ==
                some (.question (.simple action) parsed.question) &&
              (YesNoQuestions.parseAddressed (some .group) short).isNone &&
              (YesNoQuestions.parseAddressed (some .polite) short).isNone &&
              (YesNoQuestions.parseAddressed none short).isNone)
              s!"Разошлись разборы «{short}»."
            for answer in ["ла", "ли"] do
              let target := ["и"] ++ (if negative == (answer == "ла") then ["ли"] else []) ++
                verbal ++ (if obj == ["и"] then ["а"] else obj)
              let context : EmotionalReplies.Context := ⟨[short], true⟩
              let some recovered := EmotionalReplies.recover context [answer] |
                throw (IO.userError s!"Не принят ответ «{answer}» на «{short}».")
              require (EmotionalReplies.compact? context recovered == some [answer] &&
                EmotionalReplies.expand context [answer] == some target &&
                EmotionalReplies.expand ⟨[full], true⟩ [answer] == some target)
                s!"Сбой смены лиц или отрицания «{short}» / «{answer}»."
              replies := replies + 1
  let mut accepted := 0
  let turns : List EmotionalReplies.Turn := [0,1,2].flatMap fun a =>
    [0,1,2].flatMap fun b => if a == b then [] else [⟨a,b,0⟩, ⟨a,b,1⟩]
  for q in turns do
    for a in turns do
      let result := EmotionalReplies.answerTurn [(q, ["тим","и","эм"])] a ["ла"]
      if a == { q with speaker := q.listener, listener := q.speaker } then
        require (result == some ["и","тим","а"]) "Потерян собеседник."
        accepted := accepted + 1
      else require result.isNone "Восстановлен чужой ответ."
  require (accepted == 12 && turns.length == 12 && replies == 768) "Неполный перебор диалогов."
  IO.println s!"Чувства: {rows.length} пар из заметки, {replies} ответов, {accepted} из 144 контекстов."

def main (args : List String) : IO Unit := do
  let vault : System.FilePath ← match args with
    | [] => pure ".."
    | [path] => pure path
    | _ => throw (IO.userError "Укажи один путь к хранилищу Obsidian.")
  let tableCount ← checkMarkdownTables vault
  IO.println s!"Markdown: {tableCount} таблиц пройдены проверку структуры всех строк."
  checkDictionary (← IO.FS.readFile (vault / "Лексика.md"))
  checkEmotionalSpeech (← IO.FS.readFile (vault / "Чувства и короткая речь.md"))
  checkProductiveReadings
  checkModalRoundtrips
  checkModalClocks
  let grammar ← IO.FS.readFile (vault / "Грамматика.md")
  checkDeixis grammar
  checkClearPronouns grammar
  checkQuantifiedClauses grammar
  checkQuantifiedVoice grammar
  checkRepeatedNegation grammar
  checkQuantifiedNegation grammar
  checkAffection grammar
  checkRestrictions grammar
  checkRestrictionProfiles
  checkActivityRoles (← IO.FS.readFile (vault / "Деривация.md"))
  let numbers ← IO.FS.readFile (vault / "Числа.md")
  checkNumerals numbers
  checkFrameExamples (← IO.FS.readFile (vault / "Проверка синтаксиса.md"))
  checkAttribution (← IO.FS.readFile (vault / "Вложенные предложения.md"))
  checkAttributionMarker
  let sounds ← IO.FS.readFile (vault / "Фонология.md")
  checkPronunciation sounds
  checkListeningExamples sounds
  checkDialogueListening sounds
  checkInvitationListening sounds
  checkConditionListening sounds
  checkModalTimeListening sounds
  checkGroupTimeListening sounds
  checkQuantifierListening sounds
  checkAddressSpeech (← IO.FS.readFile (vault / "Формальный анализ.md"))
  checkAffectionListening sounds
  checkWarmListening sounds
  checkLocationListening sounds
  checkDesireListening sounds
  checkWaterListening sounds
  checkComfortListening sounds
  checkEchoListening sounds
  checkSoundRatings sounds
  checkMovementProfiles
  checkClearPronounProfiles
  checkAttemptProfiles
  let voice ← IO.FS.readFile (vault / "Залоги.md")
  checkVoiceExamples voice
  checkVoiceTense voice
  checkVoiceProfiles
  let questions ← IO.FS.readFile (vault / "Вопросительные слова.md")
  checkSpatialAnswers questions
  checkSpatialReplyProfiles
  checkPolarityAnswers questions
  checkQuantifiedAgreements questions
  checkReplyCorrections questions
  checkReplyProfiles
  checkAdditionReplies questions
  checkDialogueTurns questions
  checkBinding voice
  checkAdditionReplyProfiles
  checkShortQuestions questions
  checkAddressedYesNoQuestions questions
  let transfer ← IO.FS.readFile (vault / "Обладание и передача.md")
  checkTransferAnswers transfer
  checkRecurringTransferAnswers
  checkPossessives transfer
  let adverbs ← IO.FS.readFile (vault / "Наречия.md")
  checkTemporalAdverbs adverbs
  checkBriefDuration adverbs
  checkTimeCompaction adverbs
  checkNearTimeExamples adverbs
  checkNearTimeProfiles
  checkTimedDuration adverbs
  let connectors ← IO.FS.readFile (vault / "Подчинительные союзы.md")
  checkConditionals connectors
  checkChoices connectors
  checkCoordination connectors
  checkCoordinationProfiles
  checkTimeAnswers connectors
  let modality ← IO.FS.readFile (vault / "Модальность.md")
  checkDirectives modality
  checkNestedModalSpeech
  checkAttempt modality
  checkPreference modality
  checkNamedPreferences modality
  checkContinuingPreferenceExamples modality
  checkSharedPreferenceFrames modality
  checkModalTime modality
  checkScopedModalTime modality
  checkCommonGroupTime modality
  checkLongTimeRuns modality
  checkSelectiveModalTime
  checkHomogeneousPreferenceExamples modality
  checkSinglePreferenceScopes modality
  checkTimedPreferenceOperands modality
  checkNestedPreferenceFrames modality
  checkAgreements modality
  checkConditionalReplyExamples modality
  checkConditionalReplyProfiles
  checkRepetitions numbers modality questions
  checkRepetitionProfiles
  checkRecurrence adverbs modality
  checkRecurrenceProfiles
  checkRepeatQuestions questions
  checkQuantifiedRepeatQuestions questions
  checkContinuingQuestions questions
  checkSeveralActions questions
  checkRepeatQuestionProfiles
  checkTransferRepeatProfiles
  let garden ← dialogueTurns (← IO.FS.readFile (vault / "Разговор в саду.md"))
  checkGardenDialogue garden
  let formalAnalysis ← IO.FS.readFile (vault / "Формальный анализ.md")
  let benchmark ← checkBenchmarks formalAnalysis
  checkSpokenChallenge formalAnalysis benchmark
  checkLigatures (benchmark ++ garden ++ (← dialogueTurns transfer))
  let recorded := (← recognitionRows sounds "### Разборчивость реплик").flatMap
    (fun (first, second, _) => [first, second])
  checkLuLigature (benchmark ++ garden ++ recorded.eraseDups)
  checkVeLigature
  checkSoundResemblances vault
  showLengthContrasts
  showSoundMergers
