import Uniform2754LightLiveEnds
import Uniform2754LightEndLanes

/-! UNTESTED. Bridge from the lane tiles of `LightEndLanes` to the Init-only numeric band checks of
`LightLiveEnds`. `capFailure_live` identifies the failure bit of one window with `liveCheck`,
`checkSlice_live` the slice check with `liveSlice`, `bandTile_live` the band tile with `liveBand`, and
`laneTailTile_live` and `laneRootTile_live` the tail and root tiles with `liveTailBand` and `liveRootBand`
(count view `countView T k x`, lane view `K h k`). No `sorry`. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightPriceDigits
  (liveCheck liveSlice liveBand liveTailBand liveRootBand liveScale livePass_eq tagFloor liveSlice_iff)

theorem tagMin_eq_floor : tagMin = tagFloor := rfl

theorem capFailure_live (u b q : ℕ) (prev base : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (D cap : ℕ) (h : Bool) (t k x y z : ℕ) :
    capFailure q D base (laneBill u b q prev T K) cap h (tagged t k x y z) ≤ 0 ↔
      liveCheck (den u b) (16*radix b) q D k x y z (t/16) (t/4%4) (t%4) base prev
        (countView T k x) (fun h => K h k) cap h = true := by
  have hv : factor q D base h (tagged t k x y z) = liveScale q D k x y z base h := by
    simp only [factor, liveScale, tagged, groupOf, S, Nat.shiftLeft_eq, Nat.pow_mul]
  simp only [capFailure, hv]
  simp only [liveCheck, laneBill, livePass_eq, tagged]
  first
    | (split_ifs with hP <;> simp [hP])
    | (split <;> simp_all)
    | simp_all
    | (simp only [decide_eq_true_eq]; omega)

theorem checkSlice_live (u b q : ℕ) (prev base : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (D t cap k x : ℕ) (h : Bool) :
    checkSlice q D base (laneBill u b q prev T K) (groupOf h k) t cap k x =
      liveSlice (den u b) (16*radix b) q D k x base prev (countView T k x) (fun h => K h k)
        h t cap := by
  have hh : decide (3 ≤ groupOf h k) = h := by
    cases h <;> simp [groupOf, Bool.toNat] <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [liveSlice_iff]
  have z0 (n : ℕ) : n = 0 ↔ n ≤ 0 := by omega
  simp only [checkSlice, sliceField, beq_iff_eq, z0, peakRange_le, hh]
  constructor
  · intro all y hy1 hy2 z hz1 hz2
    exact (capFailure_live u b q prev base T K D cap h t k x y z).mp (all y hy1 hy2 z hz1 hz2)
  · intro all y hy1 hy2 z hz1 hz2
    exact (capFailure_live u b q prev base T K D cap h t k x y z).mpr (all y hy1 hy2 z hz1 hz2)

theorem bandTile_live (u b q : ℕ) (prev base : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (D k x width : ℕ) (key row : ℕ → ℕ) :
    bandTile q D base (laneBill u b q prev T K) width key row k x =
      liveBand (den u b) (16*radix b) q D k x base prev (countView T k x) (fun h => K h k)
        width key row := by
  have groupEq (h : Bool) : groupOf h k = 3*h.toNat + min k 2 := rfl
  simp only [bandTile, liveBand, tagMin_eq_floor, ← groupEq, checkSlice_live]

theorem laneTailTile_live (u q : ℕ) (base prev : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (slots extra : ℕ → ℕ) (k x : ℕ) :
    laneTailTile u q base prev T K slots extra k x =
      liveTailBand (den u 2) (16*radix 2) q (1000 * advanceUnit u 2 q 1) k x base prev
        (countView T k x) (fun h => K h k) slots extra := by
  simp only [laneTailTile, liveTailBand, bandTile_live]

theorem laneRootTile_live (u q : ℕ) (base prev : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (hits : ℕ → ℕ) (k x : ℕ) :
    laneRootTile u q base prev T K hits k x =
      liveRootBand (den u 1) (16*radix 1) q (1000 * advanceUnit u 1 q 1) k x base prev
        (countView T k x) (fun h => K h k) hits := by
  simp only [laneRootTile, liveRootBand, bandTile_live]

#print axioms capFailure_live
#print axioms checkSlice_live
#print axioms bandTile_live
#print axioms laneTailTile_live
#print axioms laneRootTile_live
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
