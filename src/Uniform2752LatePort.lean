import Uniform2752LateDirectLow345
import Uniform2752LateDirectLow6
import LateDirectChecked
import Uniform2754ChainLateProofDpWeightedCloseCore
import Uniform2752LateProductFastDP
import Uniform2752LocalFourHM1Caps

/-!
# Standalone zero-private-table `Low.late` (`lateSum2752 : lateSum ≤ 1144`)

Discharges `Physical.lateSum ≤ 1144` with `0` private table modules:
* `q = 3..5` direct bounds from `Uniform2752LateDirectLow345.low_345` (zero-table `LateDirect` DP),
* `q = 6` direct bounds from `Uniform2752LateDirectLow6.low_6` (zero-table `LateDirect` DP),
* `q = 7..28` direct bounds from `LateDirectChecked.verified`,
* `incomplete` bounds from `Uniform2752LateProductFastDP.weightedIncompleteFastDP`,
* `End` bounds from `FastEndDP2752`, `Sides` from `Uniform2752SidesFastDP{,1,2}`,
  `OpenWeighted` from `Uniform2752OpenWeightedFastDP`, `LateExact` + rank tables from
  `Uniform2752LateExactPrefixAll` + `Uniform2752LateWeightedRankTables`,
  `Chart41` + `Profiles` from `Uniform2752NativeChart41Fast` + `Uniform2752LateProfilesFastDP`.

The top-level theorem `lateSum2752 : lateSum ≤ 1144` is signature-identical.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset

theorem lateDirect2752 : Late.Rows.pooled Late.direct ≤ 723609753 := by
  refine (Late.Rows.pooled_le Late.direct Late.Rows.Six.ticks ?_).trans ?_
  · intro k i h
    by_cases h5 : i.val + 1 ≤ 5
    · exact Late.Rows.Low.low_345 k i h h5
    · by_cases h6 : i.val + 1 = 6
      · have hi : i = 5 := Fin.ext (by omega)
        subst hi
        exact Late.Rows.Low.low_6 k
      · exact (Late.Rows.Six.verified k i (by omega)).trans
          (Late.Rows.Six.amounts k i (by omega))
  · rw [Late.Rows.Six.totals]
    norm_num

theorem lateTicks2752 : Edge.late * 10 ^ 6 ≤ (1199570944 : ℚ) / 2 ^ 20 :=
  Late.Rows.weightedLateTicks lateDirect2752 Late.Rows.weightedIncompleteFastDP

theorem lateSum2752 : lateSum ≤ 1144 :=
  lateTicks2752.trans batched_late_le_cap

#print axioms lateDirect2752
#print axioms lateTicks2752
#print axioms lateSum2752
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
