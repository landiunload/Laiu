/- Исчерпывающий конечный перебор интегрированного разговорного фрагмента Laiu.
   В каталоге Lean после lake build --wfail
   lake env lean --run LaiyaAudit.lean
   Источник набора рядов — checks/laiya_pass12.mjs.
   Вложенные фразы проверяются только в указанном фрагменте.
-/
import Laiu
open Laiu

def clauses : List (List String) := Id.run do
  let mut result := []
  for person in ["и","а","у"] do
    for neg in [[], ["ли"]] do
      for verb in ["ки","роки","мил","рэл"] do
        for time in [["ло"], [], ["лу"]] do
          for obj in (if ["мил","рэл"].contains verb then [["ну"],["а"],["и"]] else [[]]) do
            if obj == [person] then continue
            result := (person :: (neg ++ [verb] ++ time ++ obj)) :: result
  return result

def check (seq : List (List String)) (op : String) : IO Nat := do
  let full := [op].intercalate seq
  let mut short := seq.headD []
  let mut prev := short.head?
  for part in seq.tail do
    short := short ++ [op] ++ (if prev == part.head? then part.tail else part)
    prev := part.head?
  let some parsed := FlatSpeech.parse full | throw (IO.userError s!"not parsed {full}")
  unless parsed.renderFull == full && parsed.compact? == some short &&
    FlatSpeech.parseFinished short == some parsed do
    throw (IO.userError s!"failed {full} / {short}")
  return full.length - short.length

def checkChains : IO Unit := do
  let subset := clauses.filter (fun row => row[1]? == some "ки" ||
    (row[1]? == some "ли" && row[2]? == some "роки"))
  let mut counts := 0
  let mut saved := 0
  for op in ["на","эу","эла"] do
    for a in clauses do
      for b in clauses do
        saved := saved + (← check [a,b] op)
        counts := counts + 1
    for a in subset do
      for b in subset do
        for c in subset do
          saved := saved + (← check [a,b,c] op)
          counts := counts + 1
  IO.println s!"{clauses.length}, {subset.length}, chains {counts}, saved {saved}"
  unless counts == 60696 && saved == 26352 do throw (IO.userError "counts")

open Laiu EmotionalContent

def times : List (List String) := [[], ["ло"], ["лэ"], ["лу"]]
def polarities : List (List String) := [[], ["ли"]]
def questions : List (List String) := [[], ["эм"], ["лам"], ["лим"]]

def checkScopes : IO Unit := do
  let mut total := 0
  let mut negatives := 0
  let mut saved := 0
  for verb in ["та","мит","ра","тим","ро","нэм","мэу"] do
    for outer in times do
      for inner in times do
        for neg in polarities do
          for neg2 in polarities do
            for phase in [[], ["тиа"], ["нэо"]] do
              for result in [[], ["ка"]] do
                let h := ["и"] ++ neg ++ phase ++ [verb] ++ outer ++ result ++ ["тэ"]
                let child := ["а"] ++ neg2 ++ ["рэл"] ++ inner ++ ["и"]
                for inside in questions do
                  for outside in questions do
                    let full := h ++ child ++ inside ++ ["эт"] ++ outside
                    if verb != "та" && !inside.isEmpty then
                      unless (parseUtterance full).isNone do throw (IO.userError s!"scope {full}")
                      negatives := negatives + 1
                      continue
                    let some u := parseUtterance full | throw (IO.userError s!"parse {full}")
                    let short := if outside.isEmpty then full.dropLast else full
                    unless u.render == full && u.compact? == some short &&
                        parseFinishedUtterance short == some u do
                      throw (IO.userError s!"not reversible {full}")
                    let stmt := match u with
                      | .question s _ => s
                      | .assertion s => s
                    let scopeMatches := match stmt with
                      | .content head (.simple a) | .contentQuestion head (.simple a) _ =>
                        head.time.words == outer && a.time.words == inner &&
                          head.negative == !neg.isEmpty && a.negative == !neg2.isEmpty &&
                          head.phase.words == phase && head.result == !result.isEmpty
                      | _ => false
                    unless scopeMatches do throw (IO.userError s!"scope lost {full}")
                    total := total+1
                    saved := saved + (full.length - short.length)
  IO.println s!"{total} roundtrips incl {saved} reduced, {negatives} outside fragment"
  unless total == 15360 && saved == 3840 && negatives == 27648 do throw (IO.userError "counts")

/-- Two separate grammars must agree on independent movement clauses.
    Construct the reference from actors and local clocks, not by reparsing
    the proposed abbreviation in the same grammar. -/
def checkIndependent : IO Unit := do
  let mut total := 0
  let mut shorter := 0
  let mut saved := 0
  for op in [Logic.Connector.all, .any, .one] do
    for p in Syntax.Person.all do
      for q in Syntax.Person.all do
        for t in [Syntax.Time.implicit, .past, .present, .future] do
          for u in [Syntax.Time.implicit, .past, .present, .future] do
            let a : Syntax.Phrase := ⟨p, false, .neutral, .go, t, false, none⟩
            let b : Syntax.Phrase := ⟨q, false, .neutral, .returnTo, u, false, none⟩
            let c : Coordination.Chain := ⟨a, b, []⟩
            let full := Coordination.renderFull op c
            let short := Coordination.compact op c
            let expected := Syntax.render a ++ [op.word] ++
              (if p == q then ["роки"] ++ u.words else Syntax.render b)
            let some parsed := FlatSpeech.parse full | throw (IO.userError s!"full {full}")
            unless short == expected && FlatSpeech.parse short == some parsed &&
                Coordination.parse op short == some c &&
                Compositional.readFormula op short == some (Compositional.chainFormula op c) do
              throw (IO.userError s!"independent clauses {full} / {short}")
            total := total + 1
            if short.length < full.length then shorter := shorter + 1
            saved := saved + (Coordination.syllables full - Coordination.syllables short)
  IO.println s!"independent {total}, shorter {shorter}, saved {saved} syllables"
  unless total == 8112 && shorter == 624 && saved == 720 do
    throw (IO.userError "independent counts")

def checkSharedReport : IO Unit := do
  let mut frames := []
  for a in ["и","а","у","о"] do
    for b in ["и","а","у","о"] do
      if a == b then continue
      for t in [[],["ло"],["лу"]] do
        frames := (a :: "мит" :: t ++ ["куа",b]) :: frames
  let mut total := 0
  let mut cuts := 0
  for left in frames do
    for right in frames do
      let xs := (left ++ ["тэ","о","ли","ки","лу","эт"],right ++ ["тэ","у","ру","ло","эт"])
      for bound in [true,false] do
        total := total + 1
        let ys := SharedReport.compact bound xs
        let expected := bound && left == right
        unless (ys != xs) == expected do throw (IO.userError s!"shared report {xs}")
        if expected then
          let some pair := SharedReport.read bound false xs | throw (IO.userError "missing report")
          unless SharedReport.read bound true ys == some pair && SharedReport.restore ys == xs &&
              SharedReport.cost ys < SharedReport.cost xs do throw (IO.userError "report roles")
          cuts := cuts + 1
  IO.println s!"shared reports {cuts} of {total}"
  unless total == 2592 && cuts == 36 do throw (IO.userError "shared report coverage")

def checkInsidePlace : IO Unit := do
  let mut seen : Std.HashSet String := {}
  let mut total := 0
  let mut saved := 0
  for n in Morphology.nounForms do
    for v in Morphology.verbs do
      let place := v ++ Morphology.locationSuffix
      let xs := [n.word,"ин",place]
      total := total+1
      let some g := InsidePlace.full xs | throw (IO.userError s!"bad place {xs}")
      unless g.words == xs && g.base == v && g.head == n && g.sense.isSome &&
          InsidePlace.compact false xs == xs do throw (IO.userError s!"place roles {xs}")
      for other in ["эн","куа"] do
        unless (InsidePlace.full [n.word,other,place]).isNone do throw (IO.userError "relation")
      let ys := InsidePlace.compact true xs
      if ys == xs then continue
      unless InsidePlace.read true ys == some g && ys.length == 2 &&
          Coordination.syllables ys+1 == Coordination.syllables xs &&
          ["ноив","вуив","коив"].contains place do throw (IO.userError s!"location shift {ys}")
      let key := Phonology.withoutSoundLength (String.join ys)
      if seen.contains key then throw (IO.userError s!"location collision {ys}")
      seen := seen.insert key
      saved := saved+1
  IO.println s!"inside place {saved} of {total}"
  unless total == 2112 && saved == 178 do throw (IO.userError "inside place coverage")

def checkSerialObject : IO Unit := do
  let mut total := 0
  let mut saved := 0
  let mut seen : Std.HashSet String := {}
  for p in Syntax.Person.all do
    for q in Syntax.Person.all do
      for first in [["кэ","ил"],["нум","ло","ил"],["ву","ну"],["ко","ло","там"],
          ["пи","ир"],["ли","кэ","ил"]] do
        for second in [["ки"],["роки","лу"],["нум","ил"],["кэ","ил"],["ли","пи","ну"]] do
          let xs := [p.clearWord] ++ first ++ ["на",q.clearWord] ++ second
          total := total+1
          let some pair := SerialObject.full xs | throw (IO.userError s!"bad actions {xs}")
          unless pair.render false == xs && SerialObject.compact false xs == xs do
            throw (IO.userError s!"unconfirmed subject {xs}")
          let ys := SerialObject.compact true xs
          if ys == xs then continue
          unless p == q && first.head? != some "пи" && !xs.contains "ли" &&
              ys == [p.clearWord] ++ first ++ second && SerialObject.candidates ys == [pair] &&
              SerialObject.read ys == some pair do throw (IO.userError s!"serial object {ys}")
          let key := Phonology.withoutSoundLength (String.join ys)
          if seen.contains key then throw (IO.userError s!"ambiguous actions {ys}")
          seen := seen.insert key
          saved := saved+1
  IO.println s!"serial object {saved} of {total}"
  unless total == 5070 && saved == 156 do throw (IO.userError "serial object coverage")

def checkBoundOwner : IO Unit := do
  let mut total := 0
  let mut saved := 0
  let mut seen : Std.HashSet String := {}
  for p in Syntax.Person.all do
    for q in Syntax.Person.all do
      for n in Morphology.nouns do
        for verb in [["мил"],["ли","пи","ло"]] do
          let stem := [p.clearWord] ++ verb ++ [n]
          let xs := stem ++ (OwnedAction.Referent.pronoun q).possessive
          total := total+1
          let some r := OwnedAction.parse xs | throw (IO.userError s!"bad owner {xs}")
          let ys := BoundOwner.compact BoundOwner.aligned xs
          let other := BoundOwner.compact BoundOwner.another xs
          unless r.render == xs && (if q == .woman then other == xs else other == ys) do
            throw (IO.userError s!"wrong binding {xs}")
          if ys == xs then continue
          unless p == q && ys == stem ++ ["сул"] && BoundOwner.read ys ==
              some {OwnObject.overt r with owner := .localSubject} do
            throw (IO.userError s!"lost owner {ys}")
          let key := Phonology.withoutSoundLength (String.join ys)
          if seen.contains key then throw (IO.userError s!"ambiguous possessive {ys}")
          seen := seen.insert key
          saved := saved+1
  IO.println s!"bound owners {saved} of {total}"
  unless total == 11154 && saved == 351 do throw (IO.userError "bound owner coverage")

def checkClauseLink : IO Unit := do
  let mut total := 0
  let mut causes := 0
  let mut contrasts := 0
  let mut seen : Std.HashSet String := {}
  for p in Syntax.Person.all do
    for q in Syntax.Person.all do
      for marker in ["риа","эна"] do
        for first in [["ки","лу"],["ли","пи","ло","ну"]] do
          for second in [["ли","ки"],["пи","ло","ну"],["но","лу"]] do
            let full := [p.clearWord] ++ first ++ [",",marker,q.clearWord] ++ second
            total := total+1
            let some r := ClauseLink.parse false full | throw (IO.userError s!"not parsed {full}")
            let cause := marker == "риа"
            unless r.first.subject == p && r.second.subject == q && r.first.render == first &&
                r.second.render == second && (r.link == .cause) == cause &&
                ClauseLink.compact false full == full do throw (IO.userError s!"clause roles {full}")
            let short := ClauseLink.compact true full
            if short == full then continue
            let expected := if cause then ["ран"] else ["нат",q.clearWord]
            unless (!cause || p == q) && short == [p.clearWord] ++ first ++ [","] ++ expected ++ second &&
                ClauseLink.parse true short == some r do throw (IO.userError s!"bad clause link {short}")
            let key := Phonology.withoutSoundLength (String.join short)
            if seen.contains key then throw (IO.userError s!"ambiguous clause link {short}")
            seen := seen.insert key
            if cause then causes := causes+1 else contrasts := contrasts+1
  IO.println s!"clause links {causes} causes, {contrasts} contrasts of {total}"
  unless total == 2028 && causes == 52 && contrasts == 234 do throw (IO.userError "clause link coverage")

def checkPhaseJoin : IO Unit := do
  let mut total := 0
  let mut saved := 0
  let mut seen : Std.HashSet String := {}
  let mut original : Std.HashSet String := {}
  for p in Syntax.Person.all do
    for op in ["ролу","нэо"] do
      for n in [[],["ли"]] do
        for t in [[],["ло"],["лэ"],["лу"]] do
          for q in [[],["эм"]] do
            for z in [[],["ка"]] do
              for v in [["ки"],["ру"],["пи","ну"],["но"]] do
                let full := [p.clearWord] ++ n ++ [op] ++ v.take 1 ++ t ++ z ++ v.drop 1 ++ q
                total := total + 1
                let some r := PhaseJoin.parse false full | throw (IO.userError s!"missing phase {full}")
                let a := r.action
                unless a.subject == p && a.verb.word == v.head! && a.negative == !n.isEmpty &&
                    a.time.words == t && a.phase == (if op == "нэо" then .stops else .neutral) &&
                    a.result == !z.isEmpty && a.again == (op == "ролу") && r.question == !q.isEmpty &&
                    a.arguments.flatMap Modality.Argument.words == v.drop 1 &&
                    PhaseJoin.compact false full == full do throw (IO.userError s!"bad scope {full}")
                original := original.insert (Phonology.withoutSoundLength (String.join full))
                let short := PhaseJoin.compact true full
                if short == full then continue
                unless v != ["но"] && PhaseJoin.parse true short == some r do
                  throw (IO.userError s!"phase changed {short}")
                let key := Phonology.withoutSoundLength (String.join short)
                if seen.contains key then throw (IO.userError s!"phase collision {short}")
                seen := seen.insert key
                saved := saved + 1
  IO.println s!"bound phase {saved} of {total}"
  unless seen.toList.all (fun s => !original.contains s) do throw (IO.userError "full phase collision")
  unless total == 3328 && saved == 1848 do throw (IO.userError "phase coverage")

def checkCompared : IO Unit := do
  let mut total := 0
  let mut cuts := 0
  let mut seen : Std.HashSet String := {}
  let heads := Syntax.Person.all.map (fun p => [p.clearWord]) ++ Morphology.nouns.map (["то",·])
  for head in heads do
    for p in Syntax.Person.all do
      for a in Morphology.adjectives do
        for marker in ["ув","ов","нал"] do
          let tail := [marker,a] ++ (if marker == "нал" then [] else ["эн"]) ++ [p.clearWord]
          let xs := head ++ ["ри"] ++ tail
          let some r := Compared.parse false xs | throw (IO.userError s!"missing comparison {xs}")
          let order := if marker == "ув" then Ordering.gt else if marker == "ов" then .lt else .eq
          unless r.subject.words == head && r.reference == p && r.adjective == a && r.degree == order &&
              Compared.compact false xs == xs do throw (IO.userError s!"comparison scope {xs}")
          total := total + 1
          let ys := Compared.compact true xs
          if ys == xs then continue
          unless ys == head ++ tail && Compared.parse true ys == some r do
            throw (IO.userError s!"bad comparison {ys}")
          let key := Phonology.withoutSoundLength (String.join ys)
          if seen.contains key then throw (IO.userError s!"comparison collision {ys}")
          seen := seen.insert key
          cuts := cuts + 1
  IO.println s!"closed comparisons {cuts} of {total}"
  unless cuts == 16068 && total == 21528 do throw (IO.userError "comparison coverage")

def checkReported : IO Unit := do
  let mut total := 0
  let mut shortCount := 0
  let mut heard : Std.HashSet String := {}
  for dst in Syntax.Person.all do
    if dst == .speaker then continue
    for t in [[],["ло"],["лэ"],["лу"]] do
      for u in [[],["ло"],["лэ"],["лу"]] do
        for n in [[],["ли"]] do
          for v in [["ки"],["ру"],["нум","ил"],["пи","ну"]] do
            for order in [false,true] do
              total := total + 1
              let long := ["и","мит"] ++ t ++ ["куа",dst.clearWord,"тэ",dst.clearWord] ++
                (if order then ["мо"] else []) ++ n ++ v.take 1 ++ u ++ v.drop 1 ++ ["эт"]
              let short := Reported.compact true long
              unless Reported.compact false long == long do throw (IO.userError "open report")
              let expected := Reported.parse false long
              if order && u == ["ло"] then
                unless expected.isNone && short == long do throw (IO.userError "past order")
                continue
              let some r := expected | throw (IO.userError s!"missing report {long}")
              unless r.child.negative == !n.isEmpty && r.recipient == dst && r.child.subject == dst &&
                  r.time.words == t && r.child.time.words == u && (r.force == .directive) == order do
                throw (IO.userError s!"changed scope {long}")
              unless order do
                unless short == long do throw (IO.userError s!"invented directive {long}")
                continue
              unless short != long && Reported.parse true short == some r do
                throw (IO.userError s!"lost order {long}")
              let key := Phonology.withoutSoundLength (String.join short)
              if heard.contains key then throw (IO.userError s!"ambiguous order {short}")
              heard := heard.insert key
              shortCount := shortCount + 1
  IO.println s!"reported directives {shortCount} of {total}"
  unless total == 3072 && shortCount == 1152 do throw (IO.userError "report counts")

def checkAddressee : IO Unit := do
  let mut seen : Std.HashMap String (List String) := {}
  let mut total := 0
  let mut saved := 0
  for who in Syntax.Person.all do
    for v in ["му","мит"] do
      for n in Morphology.nounForms do
        for neg in [[],["ли"]] do
          for t in [[],["лу"]] do
            for q in [false,true] do
              total := total + 1
              let base := ["и"] ++ neg ++ [v] ++ t ++ [n.word]
              let long := Addressee.finish q (base ++ ["куа",who.clearWord])
              let original := Addressee.full long
              if who != .speaker && original.isNone then
                throw (IO.userError s!"missing full recipient {long}")
              let short := Addressee.compact long
              if long == short then continue
              let some r := Addressee.read short | throw (IO.userError s!"unsupported {short}")
              unless original == some r && r.question == q && r.event.negative == !neg.isEmpty &&
                  r.event.arguments == [.object (.nominal ⟨[],n⟩) false,
                    .transfer .recipient (.person who)] &&
                  Coordination.syllables short + 2 == Coordination.syllables long do
                throw (IO.userError s!"argument change {short}")
              let k := Phonology.withoutSoundLength (String.join short)
              if let some prev := seen[k]? then throw (IO.userError s!"other reading {prev} / {long}")
              seen := seen.insert k long
              saved := saved + 1
  IO.println s!"pronoun recipient {saved} of {total}"
  unless total == 13728 && saved == 3520 do throw (IO.userError "recipient counts")

def checkContrast : IO Unit := do
  let mut seen : Std.HashMap String (List String) := {}
  let mut tried := 0
  let ctx : Contrast.Context := ⟨some 0,some 0⟩
  for x in ["и","у","о"] do
    for y in ["и","у","о"] do
      for v in ["пи","би"] do
        for noun in [["ну"],["мэли","мон"]] do
          for t in [[],["ло"],["лу"]] do
            for u in [[],["ло"],["лу"]] do
              for a in [[],["ли"]] do
                for b in [[],["ли"]] do
                  tried := tried + 1
                  let expected := [x] ++ a ++ [v] ++ t ++ noun ++ [",","эна",y] ++ b ++ [v] ++ u
                  let full := expected ++ noun
                  let short := Contrast.compact ctx full
                  if x == y || a == b then
                    unless short == full do throw (IO.userError s!"false opposition {full}")
                    continue
                  unless short == expected && (Contrast.parse ctx true short).isSome &&
                      Contrast.parse ctx true short == Contrast.parse ctx false full do
                    throw (IO.userError s!"lost contrast {full}")
                  for other in [⟨none,none⟩,⟨some 1,none⟩,⟨some 1,some 0⟩] do
                    unless Contrast.compact other full == full &&
                        (Contrast.parse other true short).isNone do
                      throw (IO.userError s!"invented target {short}")
                  let k := Phonology.withoutSoundLength (String.join short)
                  if seen.contains k then throw (IO.userError s!"ambiguous contrast {short}")
                  seen := seen.insert k full
  IO.println s!"shared perception {seen.size} of {tried}"
  unless tried == 1296 && seen.size == 432 do throw (IO.userError "contrast counts")

def checkPluralInside : IO Unit := do
  let mut seen : Std.HashMap String PluralInside.Group := {}
  let mut controls : Std.HashSet String := {}
  let mut total := 0
  let mut cut := 0
  let key := fun ws => Phonology.withoutSoundLength (String.join ws)
  for n in Morphology.nounForms do
    for place in Morphology.nounForms do
      for prep in ["ин","эн","кун","куа","си",""] do
        controls := controls.insert (key [n.word,prep,place.word])
      if n.number != .plural then continue
      total := total + 1
      let long := [n.word,"ин",place.word]
      let expected : PluralInside.Group := ⟨n.stem,place⟩
      unless PluralInside.full long == some expected && PluralInside.compact false long == long do
        throw (IO.userError s!"bad plural group {long}")
      let short := PluralInside.compact true long
      if short == long then continue
      unless PluralInside.read true short == some expected && expected.sense.isSome &&
          Coordination.syllables short + 1 == Coordination.syllables long do
        throw (IO.userError s!"lost plural head {short}")
      if let some prev := seen[key short]? then
        unless prev == expected do throw (IO.userError s!"ambiguous number {short}")
      seen := seen.insert (key short) expected
      cut := cut + 1
  for (k,_) in seen do
    if controls.contains k then throw (IO.userError s!"competing relation {k}")
  IO.println s!"plural inside {cut} of {total}"
  unless total == 2178 && cut == 690 do throw (IO.userError "plural inside counts")

def checkAfterIf : IO Unit := do
  let mut total := 0
  let mut saved := 0
  let mut seen : Std.HashMap (String × String) AfterIf.Reading := {}
  for p in ["у","о","э"] do
    for q in ["у","о","э"] do
      for kind in ["им","ним"] do
        for stance in [[], ["эли"], ["ли","эли"]] do
          for n in polarities do
            let first := [kind,p] ++ n ++ ["ки","ло",","] ++ stance ++ ["роки","лу"]
            let some condition := IfClause.parse first | throw (IO.userError s!"bad condition {first}")
            for m in polarities do
              for t in times do
                for v in ["ки","ру","роки"] do
                  let full := [q] ++ m ++ [v] ++ t
                  let some after := EmotionalContent.parse full | throw (IO.userError "bad movement")
                  let expected : AfterIf.Reading := ⟨condition,after⟩
                  let short := AfterIf.compact true first full
                  unless short == (if p == q then full.tail else full) &&
                      AfterIf.compact false first full == full do
                    throw (IO.userError s!"unexpected subject {first} / {full}")
                  for words in [full,short] do
                    let key := (Phonology.withoutSoundLength (String.join first),
                      Phonology.withoutSoundLength (String.join words))
                    unless AfterIf.parse first words == some expected &&
                        (seen[key]?.getD expected) == expected do
                      throw (IO.userError s!"scope conflict {first} / {words}")
                    seen := seen.insert key expected
                  total := total + 1
                  saved := saved + (Coordination.syllables full - Coordination.syllables short)
  IO.println s!"after conditional {total}, omitted {saved}"
  unless total == 2592 && saved == 864 do throw (IO.userError "conditional continuation counts")

def checkHighDegree : IO Unit := do
  let mut seen : Std.HashMap String (List String) := {}
  let mut others : Std.HashSet String := {}
  let mut states := 0
  let mut groups := 0
  let key := fun ws => Phonology.withoutSoundLength (String.join ws)
  let mut inputs := []
  for a in Morphology.adjectives do
    for p in Syntax.Person.all do
      inputs := [p.clearWord,"ри","ааму",a] :: inputs
      for b in [a,Morphology.superlative a] do
        for middle in [[], ["ри"], ["ри","ув"], ["ри","ов"]] do
          others := others.insert (key (p.clearWord :: middle ++ [b]))
    for n in Morphology.nounForms do
      inputs := ["ааму",a,n.word] :: inputs
      for b in [a,Morphology.superlative a] do
        for marker in [[],["ув"],["ов"]] do
          others := others.insert (key (marker ++ [b,n.word]))
  for ws in inputs do
    let some r := HighDegree.long ws | throw (IO.userError s!"bad degree {ws}")
    others := others.insert (key ws)
    unless HighDegree.compact false ws == ws do throw (IO.userError "unbounded modifier")
    let xs := HighDegree.compact true ws
    if xs == ws then continue
    unless HighDegree.short true xs == some r && r.full == ws &&
        Coordination.syllables xs + (ws.length - 2) == Coordination.syllables ws do
      throw (IO.userError s!"lost degree {ws}")
    if let some prev := seen[key xs]? then
      throw (IO.userError s!"shared degree reading {prev} and {ws}")
    seen := seen.insert (key xs) ws
    if ws.length == 4 then states := states + 1 else groups := groups + 1
  IO.println s!"high degree {states} states and {groups} groups of {inputs.length}"
  for (sound,ws) in seen.toList do
    if others.contains sound then throw (IO.userError s!"degree overlaps another form {ws}")
  unless inputs.length == 948 && states == 76 && groups == 200 do
    throw (IO.userError "high degree matrix")

def checkFinalManner : IO Unit := do
  let mut total := 0
  let mut count := 0
  let mut cuts : Std.HashMap String FinalManner.Reading := {}
  let mut originals : Std.HashSet String := {}
  for p in Syntax.Person.all do
    for v in ["ки","ру","роки"] do
      for t in times do
        let stem := [p.clearWord,v] ++ t
        for n in Morphology.nounForms do
          for prep in ["","куа","ин","эн"] do
            originals := originals.insert (Phonology.withoutSoundLength (String.join stem ++ prep ++ n.word))
        for a in Morphology.adjectives do
          let long := stem ++ [FinalManner.form a]
          let short := FinalManner.compact true long
          let some r := FinalManner.parse false long | throw (IO.userError s!"bad manner {long}")
          unless r.motion.person == p && r.base == a &&
              FinalManner.manner r == some (.mannerFromAdjective (.adjectiveRoot a)) &&
              FinalManner.compact false long == long && FinalManner.parse true short == some r do
            throw (IO.userError s!"changed manner {short}")
          total := total + 1
          originals := originals.insert (Phonology.withoutSoundLength (String.join long))
          if short != long then
            let key := Phonology.withoutSoundLength (String.join short)
            unless FinalManner.expand short == long &&
                Coordination.syllables short + 1 == Coordination.syllables long do
              throw (IO.userError s!"bad cut {short}")
            if let some prev := cuts[key]? then
              unless prev == r do throw (IO.userError s!"manner collision {repr prev} {short}")
            cuts := cuts.insert key r
            count := count + 1
  IO.println s!"final manner {count} / {total}"
  unless total == 1872 && count == 1521 && cuts.size == count &&
      cuts.toList.all (fun e => !originals.contains e.1) do
    throw (IO.userError "overlapping manners")

def checkIf : IO Unit := do
  let mut total := 0
  let mut saved := 0
  let mut readings : Std.HashMap String IfClause.Reading := {}
  for p in ["у","о"] do
    for q in ["у","о"] do
      for t in times do
        for u in times do
          for n in polarities do
            for m in polarities do
              let left := p :: (n ++ ["ки"] ++ t)
              let body := m ++ ["роки"] ++ u
              let some a := EmotionalContent.parse left | throw (IO.userError "bad antecedent")
              let some b := EmotionalContent.parse (q :: body) | throw (IO.userError "bad consequence")
              for h in [Logic.Conditional.openCondition,.counterfactual] do
                for s in [Attribution.Stance.plain,.possible,.impossible] do
                  let expected : IfClause.Reading := ⟨h,s,⟨a,b⟩⟩
                  let introWords := [h.word] ++ left ++ [","] ++ s.words
                  let full := introWords ++ [q] ++ body
                  let short := IfClause.compact true full
                  let share := p == q && (s == .plain || m.isEmpty)
                  unless IfClause.parse full == some expected && IfClause.parse short == some expected &&
                      short == (if share then introWords ++ body else full) && IfClause.compact false full == full do
                    throw (IO.userError s!"conditional mismatch {full} / {short}")
                  for words in [short,full] do
                    let key := Phonology.withoutSoundLength (String.join words)
                    if let some prev := readings[key]? then
                      unless prev == expected do throw (IO.userError s!"conditional collision {words}")
                    readings := readings.insert key expected
                  total := total + 1
                  saved := saved + (full.length - short.length)
  IO.println s!"conditional {total}, omitted {saved}"
  unless total == 1536 && saved == 512 do throw (IO.userError "conditional counts")

def checkWhen : IO Unit := do
  let mut total := 0
  let mut saved := 0
  for p in Syntax.Person.all do
    for q in Syntax.Person.all do
      for t in times do
        for u in times do
          for n in polarities do
            for m in polarities do
              let left := p.word :: (n ++ ["ки"] ++ t)
              let body := m ++ ["роки"] ++ u
              let full := ["луа"] ++ left ++ [",",q.word] ++ body
              let short := if p == q then ["луа"] ++ left ++ [","] ++ body else full
              let some a := EmotionalContent.parse left | throw (IO.userError s!"when left {full}")
              let some b := EmotionalContent.parse (q.word :: body) | throw (IO.userError s!"when right {full}")
              let expected : WhenClause.Pair := ⟨a,b⟩
              unless WhenClause.parse full == some expected && WhenClause.parse short == some expected &&
                  WhenClause.compact? expected == some short do
                throw (IO.userError s!"when mismatch {full} / {short}")
              total := total + 1
              saved := saved + (full.length - short.length)
  IO.println s!"when {total}, omitted {saved}"
  unless total == 10816 && saved == 832 do throw (IO.userError "when counts")

-- A possible hope can be true even when the action is false here.
private def hopeModel : EmotionalContent.Model Bool where
  localModel w := {
    noun := fun _ _ => False
    groupedAction := fun _ => False
    simplePredicate := fun _ _ _ => w = true
    aspect := fun _ _ p => p
    modal := fun _ _ p => p
    phase := fun _ p => p
    time := fun _ p => p
    result := id }
  reports _ _ v _ p := v = .hope ∧ p true

example : (EmotionalContent.parseFinished ["и","мэу","пи","лу","а"]).map
    EmotionalContent.Statement.render = some ["и","мэу","тэ","и","пи","лу","а","эт"] := by native_decide
example : (match EmotionalContent.parseFinished ["и","мэу","ки","лу"] with
    | some (.content h child) =>
        (EmotionalContent.Statement.content h child).meaning hopeModel false ∧
        ¬child.meaning hopeModel false
    | _ => False) := by
  exact ⟨⟨rfl, rfl⟩, Bool.false_ne_true⟩

def checkHope : IO Unit := do
  let mut total := 0
  let mut shared := 0
  for p in Syntax.Person.all do
    for q in Syntax.Person.all do
      for t in times do
        for u in times do
          for n in polarities do
            for m in polarities do
              let head := p.word :: (n ++ ["мэу"] ++ t)
              let body := m ++ ["ки"] ++ u
              let openFrame := head ++ ["тэ",q.word] ++ body
              let full := openFrame ++ ["эт"]
              let short := if p == q then head ++ body else openFrame
              let some s := EmotionalContent.parse full | throw (IO.userError s!"hope {full}")
              unless EmotionalContent.compact? s == some short &&
                  EmotionalContent.parseFinished short == some s &&
                  EmotionalContent.parseFinished openFrame == some s &&
                  EmotionalContent.parseFinishedUtterance short == some (.assertion s) do
                throw (IO.userError s!"hope mismatch {full} / {short}")
              total := total + 1
              if p == q then shared := shared + 1
  IO.println s!"hope {total}, shared {shared}"
  unless total == 10816 && shared == 832 do throw (IO.userError "hope counts")

def checkSharedObject : IO Unit := do
  let mut total := 0
  let mut shorter := 0
  let mut saved := 0
  for person in Syntax.Person.all do
    for op in ["на","эу","эла"] do
      for t in times do
        for u in times do
          for n in polarities do
            for m in polarities do
              let target := ["мэли","мон"]
              let left := n ++ ["би"] ++ t
              let right := m ++ ["бис"] ++ u
              let old := [person.word] ++ left ++ target ++ [op] ++ right ++ target
              let some chain := FlatSpeech.parse old | throw (IO.userError s!"bad object source {old}")
              let candidate := [person.word,"тэ"] ++ left ++ [op] ++ m ++ ["бис"] ++
                (if t == u then [] else u) ++ ["эт"] ++ target
              let legal := u != [] || t == []
              let got := SharedObject.shorten? chain [7,7]
              unless SharedObject.shorten? chain [7,8] == none &&
                  got == (if legal then some candidate else none) do
                throw (IO.userError s!"shared object {old}: {got}")
              total := total + 1
              if let some words := got then
                unless SharedObject.parse words == some chain do
                  throw (IO.userError s!"object recovery {words}")
                shorter := shorter + 1
                saved := saved + (Coordination.syllables old - Coordination.syllables words)
  IO.println s!"object {total}, shared {shorter}, saved {saved}"
  unless total == 2496 && shorter == 2028 && saved == 2496 do throw (IO.userError "object counts")

def checkPointedNouns : IO Unit := do
  let stems := (Morphology.nouns ++
    Morphology.verbs.flatMap (fun v => Morphology.verbNounSuffixes.map (Morphology.attach v)) ++
    Morphology.adjectives.map (Morphology.attach · Morphology.qualitySuffix)).eraseDups
  let mut total := 0
  let mut saved := 0
  for stem in stems do
    for (many, one) in [("том","то"), ("вом","во")] do
      for mods in [[], ["мэли"]] do
        let full := many :: mods ++ [stem ++ Morphology.pluralSuffix]
        let short := many :: mods ++ [stem]
        let some m := PointedNoun.interpret full | throw (IO.userError s!"missing meaning {full}")
        let some singular := PointedNoun.interpret (one :: mods ++ [stem])
          | throw (IO.userError s!"missing singular {stem}")
        unless PointedNoun.interpret short == some m && m != singular &&
            PointedNoun.parse (one :: mods ++ [stem ++ Morphology.pluralSuffix]) == none do
          throw (IO.userError s!"pointed noun {full} / {short}")
        total := total + 1
        if let some compact := PointedNoun.compact? full then
          unless compact == short do throw (IO.userError s!"unexpected form {compact}")
          saved := saved + 1
        else
          unless Coordination.syllables full == Coordination.syllables short do
            throw (IO.userError s!"lost contraction {full}")
  IO.println s!"pointed {total}, stems {stems.length}, shorter {saved}"
  unless stems.length == 234 && total == 4 * stems.length && saved == 928 do throw (IO.userError "pointed count")

def checkTailRelative : IO Unit := do
  let mut count := 0
  for head in ["ир","ирам","иру","ор","ур"] do
    for v in ["пи","би","бис","ко","мил","та"] do
      for neg in [[], ["ли"]] do
        for phase in [[], ["тиа"], ["нэо"]] do
          for time in [[], ["ло"], ["лу"]] do
            for result in [[], ["ка"]] do
              let body := neg ++ phase ++ [v] ++ time ++ result ++ ["ну"]
              let full := [head,"тэ","тэр"] ++ body ++ ["эт"]
              let short := [head,"тэр"] ++ body
              let some r := TailRelative.parse true full | throw (IO.userError s!"no reading {full}")
              unless TailRelative.parse true short == some r &&
                  TailRelative.parse false short == none &&
                  TailRelative.parse true (short ++ ["эт"]) == none &&
                  TailRelative.parse true ([head,"тэр","кити"] ++ body) == none &&
                  Coordination.syllables full == Coordination.syllables short + 2 do
                throw (IO.userError s!"bad relative {full}")
              count := count + 1
  unless count == 1080 do throw (IO.userError "relative count")
  IO.println s!"terminal relatives {count}"

def checkPlainStates : IO Unit := do
  let mut heard : Std.HashSet String := {}
  let mut fullSounds : Std.HashSet String := {}
  let mut reduced := 0
  for person in Syntax.Person.all do
    for adj in Morphology.adjectives do
      let p := person.clearWord
      let full := [p,"ри",adj]
      let short := PlainState.compact full
      let expected : PlainState.State := ⟨person,adj⟩
      fullSounds := fullSounds.insert (Phonology.withoutSoundLength (String.join full))
      unless PlainState.parse true full == some expected && PlainState.parse true short == some expected do
        throw (IO.userError s!"state {full}")
      if short != full then
        let sound := Phonology.withoutSoundLength (String.join short)
        unless short == [p,adj] && !heard.contains sound &&
            Coordination.syllables full == Coordination.syllables short + 1 do
          throw (IO.userError s!"bad state {short}")
        heard := heard.insert sound
        reduced := reduced + 1
  IO.println s!"plain states {reduced} / {fullSounds.size}"
  unless fullSounds.size == 156 && reduced == 144 && heard.toList.all (fun s => !fullSounds.contains s) do
    throw (IO.userError "overlapping states")

def checkDestinations : IO Unit := do
  let mut count := 0
  let mut shortSounds : Std.HashSet String := {}
  let mut longSounds : Std.HashSet String := {}
  for v in [Syntax.Travel.go,.move,.returnTo] do
    for phase in [Syntax.Phase.neutral,.starts,.stops] do
      for time in [Syntax.Time.implicit,.past,.present,.future] do
        for neg in [false,true] do
          for result in [false,true] do
            for place in [Syntax.Place.house,.tree,.garden] do
              for role in [Syntax.Relation.direction,.location,.source] do
                let event : Syntax.Phrase := ⟨.speaker,neg,phase,v,time,result,some (role,place)⟩
                let full := Syntax.render event
                let short := Destination.compact full
                longSounds := longSounds.insert (Phonology.withoutSoundLength (String.join full))
                unless Destination.read full == some event && Destination.read short == some event do
                  throw (IO.userError s!"bad direction {full}")
                if role != .direction then
                  unless short == full do throw (IO.userError "lost relation")
                else if short != full then
                  let sound := Phonology.withoutSoundLength (String.join short)
                  unless !shortSounds.contains sound &&
                      Coordination.syllables full == Coordination.syllables short + 2 do
                    throw (IO.userError s!"direction collision {short}")
                  shortSounds := shortSounds.insert sound
                count := count + 1
  IO.println s!"destinations {shortSounds.size} / {count}"
  unless count == 1296 && shortSounds.size == 354 &&
      shortSounds.toList.all (fun s => !longSounds.contains s) do
    throw (IO.userError "unexpected direction counts")

def checkGoalQuestions : IO Unit := do
  let mut count := 0
  let mut questions := 0
  let mut requests := 0
  let mut sounds : Std.HashSet String := {}
  let mut originals : Std.HashSet String := {}
  for v in [Syntax.Travel.go,.move,.returnTo] do
    for phase in [Syntax.Phase.neutral,.starts,.stops] do
      for time in [Syntax.Time.implicit,.past,.present,.future] do
        for neg in [false,true] do
          for result in [false,true] do
            let motion : Syntax.Phrase := ⟨.listener,neg,phase,v,time,result,none⟩
            for place in [Syntax.Place.house,.tree,.garden] do
              for role in [Syntax.Relation.direction,.location,.source] do
                let event := {motion with spatial := some (role,place)}
                for q in [Particles.Question.neutral,.biased .confirm,.biased .deny] do
                  let full := (Syntax.render event).tail ++ [q.word]
                  let short := GoalQuestions.shorten (some .one) full
                  let expected : YesNoQuestions.Utterance := ⟨.event (.movement event),q⟩
                  unless YesNoQuestions.parseAddressed (some .one) full == some expected &&
                      GoalQuestions.ask (some .one) short == some expected do
                    throw (IO.userError s!"question changed {full}")
                  originals := originals.insert (Phonology.withoutSoundLength (String.join full))
                  if short != full then
                    let sound := Phonology.withoutSoundLength (String.join short)
                    unless role == .direction && !sounds.contains sound &&
                        Coordination.syllables full == Coordination.syllables short + 2 do
                      throw (IO.userError s!"unsafe question {short}")
                    sounds := sounds.insert sound
                    questions := questions + 1
                  count := count + 1
            for place in ["там","тив","ти","сок","или"] do
              let full := Directives.renderShort motion ++ ["куа",place]
              let short := GoalQuestions.shortenRequest (some .one) full
              originals := originals.insert (Phonology.withoutSoundLength (String.join full))
              unless GoalQuestions.request (some .one) full == some (motion,place) &&
                  GoalQuestions.request (some .one) short == some (motion,place) do
                throw (IO.userError s!"directive changed {full}")
              if short != full then
                let sound := Phonology.withoutSoundLength (String.join short)
                unless !sounds.contains sound &&
                    Coordination.syllables full == Coordination.syllables short + 2 do
                  throw (IO.userError s!"unsafe directive {short}")
                sounds := sounds.insert sound
                requests := requests + 1
              count := count + 1
  IO.println s!"goal turns {questions} questions, {requests} requests / {count}"
  let mut locations := 0
  let mut subjects : Std.HashSet String := {}
  for word in Morphology.nouns ++ Syntax.Person.all.map Syntax.Person.clearWord do
    let full := ["эмбо",word,"ри"]
    let short := GoalQuestions.compactLocation true full
    if short != full then
      let sound := Phonology.withoutSoundLength (String.join short)
      let some subject := GoalQuestions.locate false full | throw (IO.userError "bad subject")
      unless GoalQuestions.locate true short == some subject &&
          Coordination.syllables full == Coordination.syllables short + 1 &&
          !subjects.contains sound && sound != "эмбори" do
        throw (IO.userError s!"location conflict {word}")
      subjects := subjects.insert sound
      locations := locations + 1
  IO.println s!"locations {locations} / {Morphology.nouns.length + Syntax.Person.all.length}"
  unless count == 4608 && questions == 1062 && requests == 630 && locations == 43 &&
      sounds.toList.all (fun s => !originals.contains s) do
    throw (IO.userError "overlapping goal turns")

def checkNarration : IO Unit := do
  let verb := fun w => ["ки","ру","роки"].contains w
  let mut count := 0
  let mut cuts := 0
  for first in Syntax.Person.all do
    let previous := NarrativeSubject.anchor verb [first.word,"ки","ло","."]
    for person in Syntax.Person.all do
      for travel in [Syntax.Travel.go,.move,.returnTo] do
        for phase in [Syntax.Phase.neutral,.starts,.stops] do
          for time in [Syntax.Time.implicit,.past,.present,.future] do
            for neg in [false,true] do
              for result in [false,true] do
                let event : Syntax.Phrase := ⟨person,neg,phase,travel,time,result,none⟩
                let full := Syntax.render event ++ ["."]
                let short := NarrativeSubject.compact verb previous full true
                let restored := NarrativeSubject.restore verb previous short
                unless NarrativeSubject.compact verb previous full false == full &&
                    restored == full && Syntax.parse restored.dropLast == some event &&
                    (full != short) == (person == first && [Syntax.Person.man,.woman,.neutral].contains person) do
                  throw (IO.userError s!"bad continuation {first.word} / {full}")
                if full != short then cuts := cuts + 1
                count := count + 1
  IO.println s!"narration {cuts} / {count}"
  unless count == 24336 && cuts == 432 do throw (IO.userError "unexpected continuation count")

def checkActionPairs : IO Unit := do
  let mut total := 0
  let mut count := 0
  let mut long : Std.HashSet String := {}
  let mut short : Std.HashSet String := {}
  for v in [Syntax.Travel.go,.move,.returnTo] do
    for w in [Syntax.Travel.go,.move,.returnTo] do
      for t in [Syntax.Time.implicit,.past,.present,.future] do
        for u in [Syntax.Time.implicit,.past,.present,.future] do
          for p in [Syntax.Phase.neutral,.starts,.stops] do
            for n in [false,true] do
              for m in [false,true] do
                for result in [false,true] do
                  let a : Syntax.Phrase := ⟨.speaker,n,.neutral,v,t,result,none⟩
                  let b : Syntax.Phrase := ⟨.speaker,m,p,w,u,false,none⟩
                  let full := Syntax.render a ++ ["на"] ++ (Syntax.render b).tail
                  let pair : Coordination.Chain := ⟨a,b,[]⟩
                  let brief := ActionPair.compact full
                  long := long.insert (Phonology.withoutSoundLength (String.join full))
                  unless Coordination.parse .all full == some pair do
                    throw (IO.userError s!"bad full pair {full}")
                  if brief != full then
                    let sound := Phonology.withoutSoundLength (String.join brief)
                    unless !n && !m && v != w && !short.contains sound &&
                        ActionPair.read brief == some pair &&
                        Coordination.syllables brief + 1 == Coordination.syllables full do
                      throw (IO.userError s!"action pair collision {brief}")
                    short := short.insert sound
                    count := count + 1
                  total := total + 1
  IO.println s!"action pairs {count} / {total}"
  unless total == 3456 && count == 372 && short.toList.all (fun s => !long.contains s) do
    throw (IO.userError "overlapping action pairs")

def checkNounLinks : IO Unit := do
  let mut total := 0
  let mut shorts : Std.HashSet String := {}
  let mut fulls : Std.HashSet String := {}
  let mut sameSound := 0
  let mut nounReadings : Std.HashMap String (List NounLink.Pair) := {}
  for x in Morphology.nounForms do
    for p in Syntax.Person.all do
      for owner in [p.word,p.clearWord] do
        fulls := fulls.insert (Phonology.withoutSoundLength (x.word ++ "си" ++ owner))
        fulls := fulls.insert (Phonology.withoutSoundLength (x.word ++ "сул" ++ owner))
    for y in Morphology.nounForms do
      let long := [x.word,"си",y.word]
      let some p := NounLink.read false long | throw (IO.userError s!"bad noun pair {long}")
      let some sense := NounLink.interpret p | throw (IO.userError s!"no meaning {long}")
      let short := NounLink.compact true long
      let complete := Phonology.withoutSoundLength (String.join long)
      nounReadings := nounReadings.insert complete (p :: nounReadings.getD complete [])
      unless NounLink.compact false long == long && NounLink.read true short == some p &&
          (NounLink.read true short).bind NounLink.interpret == some sense do
        throw (IO.userError s!"changed nominal relation {short}")
      if short != long then
        let key := Phonology.withoutSoundLength (String.join short)
        unless Coordination.syllables short + 1 == Coordination.syllables long &&
            !shorts.contains key do throw (IO.userError s!"noun collision {short}")
        shorts := shorts.insert key
      total := total + 1
  for (key,readings) in nounReadings do
    if shorts.contains key then
      let [p] := readings | throw (IO.userError s!"ambiguous possessive {key}")
      unless Phonology.withoutSoundLength (p.head.form.word ++ p.owner.form.word) == key &&
          NounLink.read true [p.head.form.word,p.owner.form.word] == some p do
        throw (IO.userError s!"possessive changed after reduction {key}")
      sameSound := sameSound + 1
  IO.println s!"nominal links {shorts.size} / {total}, same sense after reduction {sameSound}"
  unless total == 4356 && shorts.size == 3785 && sameSound == 8 &&
      shorts.toList.all (fun s => !fulls.contains s) do
    throw (IO.userError "overlapping possessives")

def main : IO Unit := do
  checkNounLinks
  checkActionPairs
  checkNarration
  checkGoalQuestions
  checkDestinations
  checkPlainStates
  checkTailRelative
  checkPointedNouns
  checkSharedObject
  checkHope
  checkWhen
  checkIf
  checkFinalManner
  checkHighDegree
  checkAfterIf
  checkSharedReport
  checkInsidePlace
  checkSerialObject
  checkBoundOwner
  checkClauseLink
  checkPhaseJoin
  checkCompared
  checkReported
  checkAddressee
  checkContrast
  checkPluralInside
  checkIndependent
  checkChains
  checkScopes
