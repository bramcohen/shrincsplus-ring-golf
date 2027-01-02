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

noncomputable def pc4 : List (List Nat) := ((slOf 2).drop 0).take 1500

noncomputable def L4 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 2).drop 0).take 1500)

theorem il4 : interleave (colOfA arcsL) (profileA arcsL) pc4 L4 = true := by decide +kernel

noncomputable def pc11 : List (List Nat) := ((slOf 4).drop 0).take 1500

noncomputable def L11 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 4).drop 0).take 1500)

theorem il11 : interleave (colOfA arcsL) (profileA arcsL) pc11 L11 = true := by decide +kernel

noncomputable def pc18 : List (List Nat) := ((slOf 5).drop 6000).take 1500

noncomputable def L18 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 5).drop 6000).take 1500)

theorem il18 : interleave (colOfA arcsL) (profileA arcsL) pc18 L18 = true := by decide +kernel

noncomputable def pc25 : List (List Nat) := ((slOf 7).drop 1500).take 1122

noncomputable def L25 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 7).drop 1500).take 1122)

theorem il25 : interleave (colOfA arcsL) (profileA arcsL) pc25 L25 = true := by decide +kernel

noncomputable def pc31 : List (List Nat) := ((slOf 11).drop 0).take 1344

noncomputable def L31 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 11).drop 0).take 1344)

theorem il31 : interleave (colOfA arcsL) (profileA arcsL) pc31 L31 = true := by decide +kernel

noncomputable def pc39 : List (List Nat) := ((slOf 19).drop 0).take 163

noncomputable def L39 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 19).drop 0).take 163)

theorem il39 : interleave (colOfA arcsL) (profileA arcsL) pc39 L39 = true := by decide +kernel

end Uniform2752InteriorBandSieveSetsData
