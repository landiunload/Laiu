import Laiu.Syntax

namespace Laiu.Attribution

inductive Stance where
  | plain | possible | impossible
  deriving BEq, DecidableEq, Repr

def Stance.words : Stance → List String
  | .plain => []
  | .possible => ["эли"]
  | .impossible => ["ли", "эли"]

/-- The source supplies the claim, including any uncertainty expressed in it. -/
structure Claim where
  source : Option Syntax.Person
  stance : Stance
  content : Syntax.Phrase
  deriving DecidableEq, Repr

def sourceWords : Option Syntax.Person → List String
  | none => []
  | some person => ["мэн", person.word, ","]

def render (claim : Claim) : List String :=
  sourceWords claim.source ++ claim.stance.words ++ Syntax.render claim.content

private def readStance (words : List String) : Stance × List String :=
  let (negative, body) := Syntax.takeNegation words
  match body with
  | "эли" :: content => (if negative then .impossible else .possible, content)
  | _ => (.plain, words)

private def readContent (source : Option Syntax.Person) (words : List String) : Option Claim :=
  let (stance, content) := readStance words
  (Syntax.parse content).map (fun clause => ⟨source, stance, clause⟩)

def parse : List String → Option Claim
  | "мэн" :: person :: "," :: rest => do
    readContent (some (← Syntax.readPerson person)) rest
  | rest => readContent none rest

private def normalizeContent (words : List String) : List String :=
  let (stance, content) := readStance words
  stance.words ++ Syntax.squashNegationAfterSubject content

def normalize : List String → List String
  | "мэн" :: person :: "," :: rest => ["мэн", person, ","] ++ normalizeContent rest
  | rest => normalizeContent rest

private theorem render_cons (content : Syntax.Phrase) :
    Syntax.render content = content.person.word :: (Syntax.render content).tail := by
  cases content
  rfl

private theorem read_rendered_content (source : Option Syntax.Person) (stance : Stance)
    (content : Syntax.Phrase) :
    readContent source (stance.words ++ Syntax.render content) = some ⟨source, stance, content⟩ := by
  cases stance with
  | plain =>
    simp only [Stance.words, List.nil_append]
    have parsed := Syntax.parse_render content
    rw [render_cons content] at parsed ⊢
    cases person : content.person <;>
      simp only [person, Syntax.Person.word] at parsed ⊢ <;>
      simp [readContent, readStance, Syntax.takeNegation, Syntax.takeNegationCount, parsed]
  | possible => simp [Stance.words, readContent, readStance, Syntax.takeNegation, Syntax.takeNegationCount,
      Syntax.parse_render]
  | impossible => simp [Stance.words, readContent, readStance, Syntax.takeNegation, Syntax.takeNegationCount,
      Syntax.parse_render]

theorem parse_render (claim : Claim) : parse (render claim) = some claim := by
  rcases claim with ⟨source, stance, content⟩
  cases source with
  | none =>
    cases stance with
    | plain =>
      simp only [render, sourceWords, Stance.words, List.nil_append]
      have parsed := read_rendered_content none .plain content
      simp only [Stance.words, List.nil_append] at parsed
      rw [render_cons content] at parsed ⊢
      cases person : content.person <;>
        simp only [person, Syntax.Person.word] at parsed ⊢ <;>
        exact parsed
    | possible => simpa [render, sourceWords, Stance.words, parse] using
        read_rendered_content none .possible content
    | impossible => simpa [render, sourceWords, Stance.words, parse] using
        read_rendered_content none .impossible content
  | some person => simpa [render, sourceWords, parse, Syntax.readPerson_word, List.append_assoc] using
      read_rendered_content (some person) stance content

private theorem render_content {source : Option Syntax.Person} {words : List String} {claim : Claim}
    (accepted : readContent source words = some claim) :
    render claim = sourceWords source ++ normalizeContent words := by
  cases reading : readStance words with
  | mk stance content =>
    simp only [readContent, reading, Option.map_eq_some_iff] at accepted
    obtain ⟨clause, decoded, rfl⟩ := accepted
    simp [render, normalizeContent, reading, Syntax.render_parse decoded, List.append_assoc]

theorem render_parse {written : List String} {claim : Claim} (accepted : parse written = some claim) :
    render claim = normalize written := by
  unfold parse at accepted
  split at accepted
  next person rest =>
    obtain ⟨source, read, decoded⟩ := Option.bind_eq_some_iff.mp accepted
    have same := Syntax.readPerson_rejoin read
    simp [normalize, render_content decoded, sourceWords, same]
  next remainder other =>
    have canonical := render_content accepted
    simp only [sourceWords, List.nil_append] at canonical
    unfold normalize
    split
    · contradiction
    · exact canonical

theorem same_writing_same_claim {first second : Claim} (written : render first = render second) :
    first = second := by
  have parsed := congrArg parse written
  simpa [parse_render] using parsed

def wordCount (written : List String) : Nat := (written.filter (· != ",")).length

theorem naming_source_adds_two_words (source : Syntax.Person) (stance : Stance) (content : Syntax.Phrase) :
    wordCount (render ⟨some source, stance, content⟩) = wordCount (render ⟨none, stance, content⟩) + 2 := by
  cases source <;> simp [wordCount, render, sourceWords, Syntax.Person.word] <;> omega

example : (parse ["мэн", "о", ",", "эли", "у", "ки", "лу"]).map (·.stance) = some .possible := by decide
example : (parse ["мэн", "о", ",", "у", "ли", "ки", "лу"]).map (·.content.negative) = some true := by decide
example : (parse ["мэн", "о", ",", "у", "ки", "лу", "эн", "тив"]).map (·.content.spatial) =
    some (some (.source, .garden)) := by decide
example : parse ["мэн", "о", "у", "ки", "лу"] = none := by decide
example : parse ["эли", "мэн", "о", ",", "у", "ки", "лу"] = none := by decide
example : parse ["мэн", "о", ",", "а", "ки", "лу", "эм"] = none := by decide
example : parse ["эн", "о", ",", "у", "ки", "лу"] = none := by decide

end Laiu.Attribution
