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

noncomputable def pc1 : List (List Nat) := ((slOf 0).drop 1500).take 41

noncomputable def L1 : List (List (List Nat × Profile)) := eval% (proposeColumns 0 1500 41)

theorem il1 : interleave (colOfA arcsL) (profileA arcsL) pc1 L1 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc6 : List (List Nat) := ((slOf 2).drop 3000).take 231

noncomputable def L6 : List (List (List Nat × Profile)) := eval% (proposeColumns 2 3000 231)

theorem il6 : interleave (colOfA arcsL) (profileA arcsL) pc6 L6 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc7 : List (List Nat) := ((slOf 3).drop 0).take 1500

noncomputable def L7 : List (List (List Nat × Profile)) := eval% (proposeColumns 3 0 1500)

theorem il7 : interleave (colOfA arcsL) (profileA arcsL) pc7 L7 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc13 : List (List Nat) := ((slOf 4).drop 3000).take 463

noncomputable def L13 : List (List (List Nat × Profile)) := eval% (proposeColumns 4 3000 463)

theorem il13 : interleave (colOfA arcsL) (profileA arcsL) pc13 L13 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc15 : List (List Nat) := ((slOf 5).drop 1500).take 1500

noncomputable def L15 : List (List (List Nat × Profile)) := eval% (proposeColumns 5 1500 1500)

theorem il15 : interleave (colOfA arcsL) (profileA arcsL) pc15 L15 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc21 : List (List Nat) := ((slOf 5).drop 10500).take 487

noncomputable def L21 : List (List (List Nat × Profile)) := eval% (proposeColumns 5 10500 487)

theorem il21 : interleave (colOfA arcsL) (profileA arcsL) pc21 L21 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc23 : List (List Nat) := ((slOf 6).drop 1500).take 673

noncomputable def L23 : List (List (List Nat × Profile)) := eval% (proposeColumns 6 1500 673)

theorem il23 : interleave (colOfA arcsL) (profileA arcsL) pc23 L23 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc27 : List (List Nat) := ((slOf 8).drop 1500).take 145

noncomputable def L27 : List (List (List Nat × Profile)) := eval% (proposeColumns 8 1500 145)

theorem il27 : interleave (colOfA arcsL) (profileA arcsL) pc27 L27 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc28 : List (List Nat) := ((slOf 9).drop 0).take 1500

noncomputable def L28 : List (List (List Nat × Profile)) := eval% (proposeColumns 9 0 1500)

theorem il28 : interleave (colOfA arcsL) (profileA arcsL) pc28 L28 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc36 : List (List Nat) := ((slOf 16).drop 0).take 316

noncomputable def L36 : List (List (List Nat × Profile)) := eval% (proposeColumns 16 0 316)

theorem il36 : interleave (colOfA arcsL) (profileA arcsL) pc36 L36 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc38 : List (List Nat) := ((slOf 18).drop 0).take 168

noncomputable def L38 : List (List (List Nat × Profile)) := eval% (proposeColumns 18 0 168)

theorem il38 : interleave (colOfA arcsL) (profileA arcsL) pc38 L38 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

noncomputable def pc41 : List (List Nat) := ((slOf 21).drop 0).take 120

noncomputable def L41 : List (List (List Nat × Profile)) := eval% (proposeColumns 21 0 120)

theorem il41 : interleave (colOfA arcsL) (profileA arcsL) pc41 L41 = true := by
  rw [← quickProfile_eq arcsL]
  decide +kernel

#print axioms il1
#print axioms il6
#print axioms il7
#print axioms il13
#print axioms il15
#print axioms il21
#print axioms il23
#print axioms il27
#print axioms il28
#print axioms il36
#print axioms il38
#print axioms il41

end Uniform2752InteriorBandSieveSetsData
