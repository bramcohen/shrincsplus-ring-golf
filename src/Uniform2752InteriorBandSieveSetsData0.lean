import Mathlib.Tactic.Eval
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

private def buildSets (ps : List (List Nat)) : List (List (List Nat × Profile)) :=
  let cf := colOfA arcsL
  let pf := profileA arcsL
  (List.range 21).map fun c =>
    ps.filterMap fun p => if cf p == c then some (p, pf p) else none

noncomputable def pc0 : List (List Nat) := ((slOf 0).drop 0).take 1500

noncomputable def L0 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 0).drop 0).take 1500)

theorem il0 : interleave (colOfA arcsL) (profileA arcsL) pc0 L0 = true := by decide +kernel

noncomputable def pc9 : List (List Nat) := ((slOf 3).drop 3000).take 1500

noncomputable def L9 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 3).drop 3000).take 1500)

theorem il9 : interleave (colOfA arcsL) (profileA arcsL) pc9 L9 = true := by decide +kernel

noncomputable def pc17 : List (List Nat) := ((slOf 5).drop 4500).take 1500

noncomputable def L17 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 5).drop 4500).take 1500)

theorem il17 : interleave (colOfA arcsL) (profileA arcsL) pc17 L17 = true := by decide +kernel

noncomputable def pc24 : List (List Nat) := ((slOf 7).drop 0).take 1500

noncomputable def L24 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 7).drop 0).take 1500)

theorem il24 : interleave (colOfA arcsL) (profileA arcsL) pc24 L24 = true := by decide +kernel

noncomputable def pc32 : List (List Nat) := ((slOf 12).drop 0).take 796

noncomputable def L32 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 12).drop 0).take 796)

theorem il32 : interleave (colOfA arcsL) (profileA arcsL) pc32 L32 = true := by decide +kernel

noncomputable def pc37 : List (List Nat) := ((slOf 17).drop 0).take 407

noncomputable def L37 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 17).drop 0).take 407)

theorem il37 : interleave (colOfA arcsL) (profileA arcsL) pc37 L37 = true := by decide +kernel

end Uniform2752InteriorBandSieveSetsData
