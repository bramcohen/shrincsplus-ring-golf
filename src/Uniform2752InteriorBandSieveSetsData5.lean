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

noncomputable def pc5 : List (List Nat) := ((slOf 2).drop 1500).take 1500

noncomputable def L5 : List (List (List Nat × Profile)) := eval% (proposeColumns 2 1500 1500)

theorem il5 : interleave (colOfA arcsL) (profileA arcsL) pc5 L5 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc12 : List (List Nat) := ((slOf 4).drop 1500).take 1500

noncomputable def L12 : List (List (List Nat × Profile)) := eval% (proposeColumns 4 1500 1500)

theorem il12 : interleave (colOfA arcsL) (profileA arcsL) pc12 L12 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc19 : List (List Nat) := ((slOf 5).drop 7500).take 1500

noncomputable def L19 : List (List (List Nat × Profile)) := eval% (proposeColumns 5 7500 1500)

theorem il19 : interleave (colOfA arcsL) (profileA arcsL) pc19 L19 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc26 : List (List Nat) := ((slOf 8).drop 0).take 1500

noncomputable def L26 : List (List (List Nat × Profile)) := eval% (proposeColumns 8 0 1500)

theorem il26 : interleave (colOfA arcsL) (profileA arcsL) pc26 L26 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc33 : List (List Nat) := ((slOf 13).drop 0).take 1104

noncomputable def L33 : List (List (List Nat × Profile)) := eval% (proposeColumns 13 0 1104)

theorem il33 : interleave (colOfA arcsL) (profileA arcsL) pc33 L33 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

#print axioms il5
#print axioms il12
#print axioms il19
#print axioms il26
#print axioms il33

end Uniform2752InteriorBandSieveSetsData
