import Uniform2752InteriorBandSieveSetReplay
import Uniform2752InteriorBandSieveShortData
import Uniform2752InteriorBandSieveProfileA

/-! Short sets with their profiles, per column, for some slices of `slOf`; each slice is checked to be
the interleaving of its column lists (`interleave`, profiles by `imagesFast`). Generated. -/


namespace Uniform2752InteriorBandSieveSetsData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveShortData Uniform2752InteriorBandSieveProfileA Uniform2752InteriorBandSieveComplete
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

noncomputable def pc0 : List (List Nat) := ((slOf 0).drop 0).take 1500

noncomputable def L0 : List (List (List Nat × Profile)) := eval% (proposeColumns 0 0 1500)

theorem il0 : interleave (colOfA arcsL) (profileA arcsL) pc0 L0 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc9 : List (List Nat) := ((slOf 3).drop 3000).take 1500

noncomputable def L9 : List (List (List Nat × Profile)) := eval% (proposeColumns 3 3000 1500)

theorem il9 : interleave (colOfA arcsL) (profileA arcsL) pc9 L9 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc17 : List (List Nat) := ((slOf 5).drop 4500).take 1500

noncomputable def L17 : List (List (List Nat × Profile)) := eval% (proposeColumns 5 4500 1500)

theorem il17 : interleave (colOfA arcsL) (profileA arcsL) pc17 L17 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc24 : List (List Nat) := ((slOf 7).drop 0).take 1500

noncomputable def L24 : List (List (List Nat × Profile)) := eval% (proposeColumns 7 0 1500)

theorem il24 : interleave (colOfA arcsL) (profileA arcsL) pc24 L24 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc32 : List (List Nat) := ((slOf 12).drop 0).take 796

noncomputable def L32 : List (List (List Nat × Profile)) := eval% (proposeColumns 12 0 796)

theorem il32 : interleave (colOfA arcsL) (profileA arcsL) pc32 L32 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc37 : List (List Nat) := ((slOf 17).drop 0).take 407

noncomputable def L37 : List (List (List Nat × Profile)) := eval% (proposeColumns 17 0 407)

theorem il37 : interleave (colOfA arcsL) (profileA arcsL) pc37 L37 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

#print axioms il0
#print axioms il9
#print axioms il17
#print axioms il24
#print axioms il32
#print axioms il37

end Uniform2752InteriorBandSieveSetsData
