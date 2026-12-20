import Laiu.Phonology

namespace Laiu.ShortJoin
open Phonology

/-- A new seam must not fuse into a reserved form after duration loss. -/
def occupied := Std.HashSet.ofList (Morphology.reservedForms.map withoutSoundLength)

def clearJoin (left right : String) : Bool :=
  !hasSameVowelBoundary left right && !occupied.contains (withoutSoundLength (left ++ right)) &&
    (unwantedResemblance [left,right]).isNone

end Laiu.ShortJoin
