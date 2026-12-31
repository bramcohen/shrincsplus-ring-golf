import Uniform2752InteriorBandSieveSetPilotEarly

namespace Uniform2752InteriorBandSieveSetsData.PilotEarly
open Uniform2752InteriorBandSieveChains Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveProfileA
open Uniform2752InteriorBandSieveShortData Uniform2752InteriorBandSieveComplete
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem il : interleave (colOfA arcsL) (profileA arcsL) pc L = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

#print axioms il
end Uniform2752InteriorBandSieveSetsData.PilotEarly
