import Lean.Data.Json
import Laiu.FlatSpeech
import Laiu.TailRelative
import Laiu.SpatialAnswers

/-! REF-01 · experimental review of **fully bracketed** utterances.
    The parser sees only words. Expected labels are read separately below. -/
namespace Laiu.ReferenceReview

abbrev Words := List String
abbrev Scope := List (References.Frame Nat)

inductive Category where
  | clause | nominal | conditional
  deriving DecidableEq, Repr

inductive Kind where
  | relative (head : Morphology.NounForm)
  | content | dependent | connector | possessors | group
  deriving DecidableEq, Repr

inductive Role where
  | subject | object | location | direction | recipient
  deriving DecidableEq, Repr

/-- Frame IDs start at zero in opening order. Depth starts at one and
    counts only the enclosing relatives, never a sibling or a report. -/
structure Link where
  role : Role
  target : Nat
  depth : Nat
  deriving DecidableEq, Repr

inductive Tree where
  | text (tokens : Words)
  | ref (link : Link) (explicitOne : Bool)
  | frame (kind : Kind) (body : Tree)
  | join (first second : Tree)
  deriving DecidableEq, Repr

def Tree.render : Tree → Words
  | .text xs => xs
  | .ref link explicitOne =>
    if explicitOne then "тэр" :: NumberWords.spell 1 else References.spell (link.depth - 1)
  | .frame _ body => "тэ" :: (body.render ++ ["эт"])
  | .join x y => x.render ++ y.render

def Tree.frames : Tree → List Kind
  | .frame k body => k :: body.frames
  | .join x y => x.frames ++ y.frames
  | _ => []

def Tree.links : Tree → List Link
  | .ref link _ => [link]
  | .frame _ body => body.links
  | .join x y => x.links ++ y.links
  | _ => []

structure Reading where
  category : Category
  tree : Tree
  deriving DecidableEq, Repr

private abbrev Chunks := List Words
abbrev Result := Except String
private abbrev Inner := Scope → Nat → Words → Result Reading

private def unsupported {α} : Result α := throw "unsupported"

private def inner : Words → Result Words
  | "тэ" :: tail => if tail.getLast? == some "эт" then .ok tail.dropLast else unsupported
  | _ => unsupported

private def numbered : Words → Bool
  | [w] => (NumberWords.parse [w]).isSome
  | _ => false

def bind (scope : Scope) (role : Role) (xs : Words) : Result Link :=
  if xs == ["тэр","нэ"] then .error "zero-relative-depth"
  else match References.parse xs, References.resolve scope xs with
    | some d, some id => .ok ⟨role,id,d+1⟩
    | some _, none => .error "unbound-relative-reference"
    | _, _ => unsupported

theorem binding_sound (scope : Scope) (role : Role) (xs : Words) (link : Link)
    (ok : bind scope role xs = .ok link) :
    link.role = role ∧ References.resolve scope xs = some link.target ∧
    References.parse xs = some (link.depth - 1) ∧ link.depth > 0 := by
  unfold bind at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  cases ok
  simp_all

private def argument (next : Inner) (scope : Scope) (index : Nat) (role : Role)
    (chunks : Chunks) : Result (Tree × Chunks) := do
  let [word] :: rest := chunks | unsupported
  if word == "тэр" then
    let digits := rest.takeWhile numbered
    let link ← bind scope role ("тэр" :: digits.flatten)
    return (.ref link (link.depth == 1 && !digits.isEmpty), rest.drop digits.length)
  if !Voice.isParticipant word then unsupported
  if let chunk :: tail := rest then
    if chunk.head? == some "тэ" then
      let some noun := Morphology.readNounForm word | unsupported
      let body ← next (.relative index :: scope) (index + 1) (← inner chunk)
      if body.category != .clause then unsupported
      if !body.tree.links.any (·.target == index) then throw "unused-relative-binder"
      return (.join (.text [noun.word]) (.frame (.relative noun) body.tree), tail)
  return (.text [word], rest)

/-- Only single-word predicate material is consumed here. Frames and
    every argument remain intact until their syntactic role is known. -/
private def predicate (chunks : Chunks) : Result (Tree × String × Chunks) := do
  let xs := (chunks.takeWhile (·.length == 1)).flatten
  let (_, tail) := Syntax.takeFlag "ли" xs
  let (_, tail) := Syntax.takePhase tail
  let first :: tail := tail | unsupported
  let (v, tail) ← if (Modality.readOperator first).isSome && !tail.isEmpty then do
      let verb :: rest := tail | unsupported
      pure (verb, rest)
    else pure (first, tail)
  if !Morphology.verbs.contains v then unsupported
  let (_, tail) := Syntax.takeTime tail
  let (_, tail) := Syntax.takeFlag "ка" tail
  let consumed := xs.length - tail.length
  return (.text (xs.take consumed), v, chunks.drop consumed)

private def finishRole (next : Inner) (scope : Scope) (index : Nat) (role : Role)
    (tail : Chunks) : Result Tree := do
  let (arg, []) ← argument next scope index role tail | unsupported
  return arg

private def dependents (next : Inner) (scope : Scope) (index : Nat)
    (v : String) (args : Chunks) : Result Tree := do
  if let [chunk] := args then
    if chunk.head? == some "тэ" then
      let k ← if (EmotionalContent.readContentVerb v).isSome then pure Kind.content
        else if (Modality.readOperator v).isSome then pure Kind.dependent else unsupported
      let body ← next (.content :: scope) (index + 1) (← inner chunk)
      if body.category != .clause then unsupported
      return .frame k body.tree
  if ["ки","ру","роки"].contains v then
    if args.isEmpty then return .text []
    let [prep] :: tail := args | unsupported
    let role ← match prep with
      | "ин" => pure Role.location
      | "куа" => pure Role.direction
      | _ => unsupported
    return .join (.text [prep]) (← finishRole next scope index role tail)
  if v == "му" then
    let (obj, rest) ← argument next scope index .object args
    if rest.isEmpty then return obj
    let ["куа"] :: tail := rest | unsupported
    let who ← finishRole next scope (index + obj.frames.length) .recipient tail
    return .join obj (.join (.text ["куа"]) who)
  if v == "но" && args.isEmpty then return .text []
  if !(Voice.readVerb v).isSome && v != "ри" && v != "сум" then unsupported
  if args.isEmpty && (Voice.readVerb v).isSome then return .text []
  let (marker, tail) := if args.head? == some ["ас"] then (["ас"], args.tail) else ([], args)
  return .join (.text marker) (← finishRole next scope index .object tail)

private def relatives : Nat → Inner
  | 0, _, _, _ => unsupported
  | fuel + 1, scope, index, xs => do
    let some segment := Frames.parse xs | unsupported
    let next := relatives fuel
    let (head, rest) ← argument next scope index .subject (Frames.chunks segment)
    if rest.isEmpty then
      if head.frames.isEmpty then unsupported
      return ⟨.nominal, head⟩
    let (pred, v, tail) ← predicate rest
    let body ← dependents next scope (index + head.frames.length) v tail
    return ⟨.clause,.join head (.join pred body)⟩

/-- Control cases have no relative pronoun. Validate the entire input
    with the relevant parser before labelling its opening markers. -/
private def controlKind (prev : String) : Kind :=
  if (EmotionalContent.readContentVerb prev).isSome then .content
  else if (Modality.readOperator prev).isSome then .dependent
  else if prev == "си" then .possessors
  else if prev == "риа" || (Logic.readConnector prev).isSome then .connector
  else .group

private def annotate (prev : String) : Frames.Segment → Tree
  | .empty => .text []
  | .word word tail =>
    let lead := if ["ло","лэ","лу","ка"].contains word.token then prev else word.token
    .join (.text [word.token]) (annotate lead tail)
  | .frame inside tail => .join (.frame (controlKind prev) (annotate "тэ" inside)) (annotate "эт" tail)

private def causal (cs : Chunks) : Bool := Id.run do
  let [main,chunk :: tail] := cs.splitOn ["риа"] | return false
  let .ok body := inner chunk | return false
  unless (EmotionalContent.parse main.flatten).isSome &&
      ((EmotionalContent.parse body).isSome || (FlatSpeech.parse body).isSome) do return false
  if tail.isEmpty then return true
  let [link] :: next := tail | return false
  return (Logic.readConnector link).isSome && (EmotionalContent.parse next.flatten).isSome

private def controls (xs : Words) (s : Frames.Segment) : Result Reading := do
  let t := annotate "" s
  if let "им" :: rest := xs then
    let some _ := Modality.parse rest | unsupported
    -- Clause.render can simplify explicit time grouping. Keep the original boundaries.
    return ⟨.conditional, t⟩
  let chunks := Frames.chunks s
  if let [[head], ["си"], body] := chunks then
    let [a,"на",b] ← inner body | unsupported
    if (Morphology.readNounForm head).isNone || (Syntax.readPerson a).isNone ||
        (Syntax.readPerson b).isNone || a == b then unsupported
    return ⟨.nominal, t⟩
  if let [[subject],["та"],body] := chunks then
    if (Syntax.readPerson subject).isSome && (SpatialAnswers.readQuestion (← inner body)).isSome then
      return ⟨.clause, t⟩
  if (EmotionalContent.parseUtterance xs).isSome || causal chunks then return ⟨.clause, t⟩
  unsupported

private def raw (xs : Words) : Result Reading := do
  if xs.length > 256 then unsupported
  let xs := Pronouns.normalize xs
  let some depth := EmotionalContent.depth 0 xs | throw "unmatched-close"
  if depth != 0 then throw "unclosed-frame"
  let some segment := Frames.parse xs | unsupported
  if xs.contains "тэр" then relatives 17 [] 0 xs else controls xs segment

/-- Independent scope invariant for the result, counting children only
    at their opening. A completed sibling is never pushed into the stack. -/
def Tree.scoped (scope : Scope) (index : Nat) : Tree → Bool
  | .text xs => !xs.any (["тэ","эт","тэр"].contains ·)
  | .ref link explicitOne =>
    let xs := (Tree.ref link explicitOne).render
    References.resolve scope xs == some link.target &&
      (References.parse xs).map Nat.succ == some link.depth
  | .frame (.relative _) body =>
    body.links.any (·.target == index) && body.scoped (.relative index :: scope) (index+1)
  | .frame _ body => body.scoped (.content :: scope) (index+1)
  | .join x y => x.scoped scope index && y.scoped scope (index + x.frames.length)

def parse (xs : Words) : Result Reading :=
  match raw xs with
  | .error reason => .error reason
  | .ok r =>
    if r.tree.render = Pronouns.normalize xs ∧ r.tree.scoped [] 0 then .ok r else unsupported

theorem restored {xs : Words} {r : Reading} (ok : parse xs = .ok r) :
    r.tree.render = Pronouns.normalize xs ∧ r.tree.scoped [] 0 := by
  unfold parse at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
    assumption
  · contradiction

/-- Two occurrences of the same head noun have independently assigned
    meanings. Coreference in the world requires additional context. -/
def Link.referent {A : Type} (l : Link) (assignment : Nat → A) := assignment l.target

theorem same_target {A : Type} (a b : Link) (same : a.target = b.target)
    (assignment : Nat → A) : a.referent assignment = b.referent assignment := by
  simp [Link.referent, same]

theorem distinguishable (a b : Link) (different : a.target ≠ b.target) :
    ∃ assignment : Nat → Bool, a.referent assignment ≠ b.referent assignment := by
  exact ⟨fun i => i == b.target, by simp [Link.referent, different]⟩

private def Category.label : Category → String
  | .clause => "clause"
  | .conditional => "conditional"
  | .nominal => "nominal"

private def Kind.label : Kind → String
  | .relative name => "relative:" ++ name.word
  | .content => "content"
  | .dependent => "dependent"
  | .connector => "connector"
  | .group => "group"
  | .possessors => "possessors"

private def Role.label : Role → String
  | .subject => "subject"
  | .object => "object"
  | .location => "location"
  | .direction => "direction"
  | .recipient => "recipient"

private def Link.label (x : Link) := s!"{x.role.label}:{x.target}:{x.depth}"

/-- Only this check can access the fixture file. In particular no labels
    from the file are used to choose a reading, role, or stack level. -/
private def corpus := include_str "../../checks/laiya_relative_fixtures.json"

private def verify : Result (Nat × Nat × Nat × Nat) := do
  let root ← Lean.Json.parse corpus
  let cases ← (← root.getObjVal? "cases").getArr?
  let invalid ← (← root.getObjVal? "invalid").getArr?
  let mut frames := 0
  let mut links := 0
  for row in cases do
    let text ← row.getObjValAs? String "text"
    let xs := text.splitOn " "
    let .ok r := parse xs | throw s!"unsupported: {text}"
    if r.category.label != (← row.getObjValAs? String "category") ||
        r.tree.render != xs ||
        r.tree.frames.map Kind.label != (← row.getObjValAs? Words "frames") ||
        r.tree.links.map Link.label != (← row.getObjValAs? Words "refs") then
      throw s!"different reading: {text}, {repr r}"
    frames := frames + r.tree.frames.length
    links := links + r.tree.links.length
  for row in invalid do
    let text ← row.getObjValAs? String "text"
    let .error reason := parse (text.splitOn " ") | throw s!"accepted {text}"
    if reason != (← row.getObjValAs? String "reason") then throw s!"{text}: {reason}"
  return (cases.size,invalid.size,frames,links)



example : verify.toOption = some (25,5,33,22) := by native_decide

/-- Independent matrix. Two equal spellings bracket a report. The inner
    object must cross exactly two relative scopes, not three openings. -/
private def crossed : Option Nat := do
  let mut count := 0
  for p in Syntax.Person.all do
    for q in Syntax.Person.all do
      for noun in ["ир","иру","тив"] do
        let stem := [p.word,"пи",noun,"тэ","тэр","та","тэ",q.word,"пи",noun,
          "тэ","тэр","мил","тэр"]
        let full := stem ++ ["кити","эт","эт","эт"]
        let .ok r := parse full | none
        guard (r.tree.links == [⟨.subject,0,1⟩,⟨.subject,2,1⟩,⟨.object,0,2⟩])
        guard ((parse (Pronouns.clarify full)).toOption == some r)
        let .error "unbound-relative-reference" := parse (stem ++ ["коти","эт","эт","эт"]) | none
        count := count + 1
  return count

example : crossed = some 507 := by native_decide

private def siblings := ["ир","тэ","тэр","пи","ну","эт","мил","ир","тэ","тэр","пи","ну","эт"]

example : ((parse siblings).toOption.map (·.tree.links)) =
    some [⟨.subject,0,1⟩,⟨.subject,1,1⟩] ∧
    (parse ["ир","тэ","тэр","пи","ну","эт","мил","ир","тэ","тэр","кити","пи","ну","эт"]).toOption = none ∧
    (parse ["и","пи","ир","тэ","а","пи","ну","эт"]).toOption = none ∧
    (parse ["и","пи","ир","тэ","пи","ну","эт"]).toOption = none ∧
    (parse ["и","пи","ир","тэ","тэр","ки","ну","эт"]).toOption = none ∧
    (parse ["и","пи","ир","тэ","тэр","пи","ну","эт","тэр"]).toOption = none := by native_decide

end Laiu.ReferenceReview
