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

noncomputable def pc2 : List (List Nat) := ((slOf 1).drop 0).take 1500

noncomputable def L2 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 1).drop 0).take 1500)

theorem il2 : interleave (colOfA arcsL) (profileA arcsL) pc2 L2 = true := by decide +kernel

noncomputable def pc10 : List (List Nat) := ((slOf 3).drop 4500).take 729

noncomputable def L10 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 3).drop 4500).take 729)

theorem il10 : interleave (colOfA arcsL) (profileA arcsL) pc10 L10 = true := by decide +kernel

noncomputable def pc14 : List (List Nat) := ((slOf 5).drop 0).take 1500

noncomputable def L14 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 5).drop 0).take 1500)

theorem il14 : interleave (colOfA arcsL) (profileA arcsL) pc14 L14 = true := by decide +kernel

noncomputable def pc20 : List (List Nat) := ((slOf 5).drop 9000).take 1500

noncomputable def L20 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 5).drop 9000).take 1500)

theorem il20 : interleave (colOfA arcsL) (profileA arcsL) pc20 L20 = true := by decide +kernel

noncomputable def pc29 : List (List Nat) := ((slOf 9).drop 1500).take 1295

noncomputable def L29 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 9).drop 1500).take 1295)

theorem il29 : interleave (colOfA arcsL) (profileA arcsL) pc29 L29 = true := by decide +kernel

noncomputable def pc35 : List (List Nat) := ((slOf 15).drop 0).take 595

noncomputable def L35 : List (List (List Nat × Profile)) := eval% buildSets (((chunkA arcsL 15).drop 0).take 595)

theorem il35 : interleave (colOfA arcsL) (profileA arcsL) pc35 L35 = true := by decide +kernel

end Uniform2752InteriorBandSieveSetsData
