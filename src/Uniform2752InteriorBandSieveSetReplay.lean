import Uniform2752InteriorBandSieveProfileA
import Mathlib.Tactic.Eval

namespace Uniform2752InteriorBandSieveSetsData
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveProfileA

/-- Propose the ordered queues. The interleave checks use the original slices of slOf. -/
def proposeColumns (j start count : Nat) : List (List (List Nat × Profile)) :=
  let paths := ((chunkA arcsL j).drop start).take count
  (List.range 21).map fun col =>
    (paths.filter fun p => colOfA arcsL p == col).map fun p => (p, profileA arcsL p)

end Uniform2752InteriorBandSieveSetsData
