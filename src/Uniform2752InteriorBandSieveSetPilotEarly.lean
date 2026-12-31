import Uniform2752InteriorBandSieveSetReplay
import Uniform2752InteriorBandSieveShortData

namespace Uniform2752InteriorBandSieveSetsData.PilotEarly
open Uniform2752InteriorBandSieveChains Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveProfileA
open Uniform2752InteriorBandSieveShortData Uniform2752InteriorBandSieveComplete
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def pc : List (List Nat) := ((slOf 5).drop 0).take 500
noncomputable def L : List (List (List Nat × Profile)) := eval% (proposeColumns 5 0 500)
end Uniform2752InteriorBandSieveSetsData.PilotEarly
