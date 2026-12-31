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

noncomputable def pc3 : List (List Nat) := ((slOf 1).drop 1500).take 866

noncomputable def L3 : List (List (List Nat × Profile)) := eval% (proposeColumns 1 1500 866)

theorem il3 : interleave (colOfA arcsL) (profileA arcsL) pc3 L3 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc8 : List (List Nat) := ((slOf 3).drop 1500).take 1500

noncomputable def L8 : List (List (List Nat × Profile)) := eval% (proposeColumns 3 1500 1500)

theorem il8 : interleave (colOfA arcsL) (profileA arcsL) pc8 L8 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc16 : List (List Nat) := ((slOf 5).drop 3000).take 1500

noncomputable def L16 : List (List (List Nat × Profile)) := eval% (proposeColumns 5 3000 1500)

theorem il16 : interleave (colOfA arcsL) (profileA arcsL) pc16 L16 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc22 : List (List Nat) := ((slOf 6).drop 0).take 1500

noncomputable def L22 : List (List (List Nat × Profile)) := eval% (proposeColumns 6 0 1500)

theorem il22 : interleave (colOfA arcsL) (profileA arcsL) pc22 L22 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc30 : List (List Nat) := ((slOf 10).drop 0).take 1131

noncomputable def L30 : List (List (List Nat × Profile)) := eval% (proposeColumns 10 0 1131)

theorem il30 : interleave (colOfA arcsL) (profileA arcsL) pc30 L30 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc34 : List (List Nat) := ((slOf 14).drop 0).take 506

noncomputable def L34 : List (List (List Nat × Profile)) := eval% (proposeColumns 14 0 506)

theorem il34 : interleave (colOfA arcsL) (profileA arcsL) pc34 L34 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc40 : List (List Nat) := ((slOf 20).drop 0).take 79

noncomputable def L40 : List (List (List Nat × Profile)) := eval% (proposeColumns 20 0 79)

theorem il40 : interleave (colOfA arcsL) (profileA arcsL) pc40 L40 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc42 : List (List Nat) := ((slOf 22).drop 0).take 14

noncomputable def L42 : List (List (List Nat × Profile)) := eval% (proposeColumns 22 0 14)

theorem il42 : interleave (colOfA arcsL) (profileA arcsL) pc42 L42 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc43 : List (List Nat) := ((slOf 23).drop 0).take 11

noncomputable def L43 : List (List (List Nat × Profile)) := eval% (proposeColumns 23 0 11)

theorem il43 : interleave (colOfA arcsL) (profileA arcsL) pc43 L43 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

#print axioms il3
#print axioms il8
#print axioms il16
#print axioms il22
#print axioms il30
#print axioms il34
#print axioms il40
#print axioms il42
#print axioms il43

end Uniform2752InteriorBandSieveSetsData
