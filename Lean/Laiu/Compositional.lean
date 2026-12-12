import Laiu.Modality
import Laiu.Coordination

namespace Laiu.Compositional

open Logic
open Syntax

private def movementVerb : Travel → Modality.KnownVerb
  | .go => ⟨"ки", by decide⟩
  | .returnTo => ⟨"роки", by decide⟩
  | .move => ⟨"ру", by decide⟩

/-- Lower one parsed movement clause to the shared formula tree.
    Spatial tokens remain opaque predicate arguments until role denotations exist. -/
def phraseFormula (phrase : Syntax.Phrase) : Modality.Formula :=
  let lexical := Modality.Formula.predicate phrase.person (movementVerb phrase.travel)
    (Syntax.spatialWords phrase.spatial)
  let phased := Modality.Formula.phase phrase.phase lexical
  let timed := Modality.Formula.time phrase.time phased
  let resulted := if phrase.result then Modality.Formula.result timed else timed
  if phrase.negative then Modality.Formula.negate resulted else resulted

theorem phraseFormula_meaning (interpretation : Modality.Interpretation)
    (phrase : Syntax.Phrase) :
    (phraseFormula phrase).meaning interpretation =
      (let lexical := interpretation.simplePredicate phrase.person (movementVerb phrase.travel)
        (Syntax.spatialWords phrase.spatial)
       let phased := interpretation.phase phrase.phase lexical
       let timed := interpretation.time phrase.time phased
       let resulted := if phrase.result then interpretation.result timed else timed
       if phrase.negative then ¬ resulted else resulted) := by
  apply propext
  cases phrase with
  | mk person negative phase travel time result spatial =>
    cases result <;> cases negative <;>
      simp [phraseFormula, movementVerb, Modality.Formula.meaning]

/-- Every parsed coordination chain has at least two operands, reflected in its formula. -/
def chainFormula (connector : Logic.Connector) (chain : Coordination.Chain) : Modality.Formula :=
  Modality.Formula.coordinate connector (phraseFormula chain.first)
    (Modality.FormulaList.ofList
      ((chain.second :: chain.rest).map phraseFormula))

theorem chainFormula_meaning (interpretation : Modality.Interpretation)
    (connector : Logic.Connector) (chain : Coordination.Chain) :
    (chainFormula connector chain).meaning interpretation =
      Modality.connectorMeaning connector (chain.phrases.map fun phrase =>
        (phraseFormula phrase).meaning interpretation) := by
  apply propext
  unfold chainFormula
  rw [Modality.Formula.coordinate_meaning_ofList]
  simp [Coordination.Chain.phrases, List.map_map, Function.comp_def]

/-- Read a coordination directly into the shared semantic representation. -/
def readFormula (connector : Logic.Connector) (words : List String) :
    Option Modality.Formula :=
  (Coordination.parse connector words).map (chainFormula connector)

theorem readFormula_renderFull (connector : Logic.Connector) (chain : Coordination.Chain) :
    readFormula connector (Coordination.renderFull connector chain) =
      some (chainFormula connector chain) := by
  simp [readFormula, Coordination.parse_renderFull]

theorem readFormula_compact (connector : Logic.Connector) (chain : Coordination.Chain) :
    readFormula connector (Coordination.compact connector chain) =
      some (chainFormula connector chain) := by
  simp [readFormula, Coordination.parse_compact]

example : readFormula .all ["а", "ки"] = none := by decide

end Laiu.Compositional
