import Uniform2754LightMarkedWeights

/-! UNTESTED. `markedWeightTile` split by the surviving second count `y`: a tile holds when each `y` block
holds, and `MarkedWeights` follows from the `y` blocks. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def markedWeightYTile (u b q : ℕ) (p : Menu) (W : WeightTable) (k x n y : ℕ) :=
  (List.range (min 2 (tagRangeSize x))).all fun a =>
  (List.range (min 2 (tagRangeSize y))).all fun c =>
  (List.range (n+1)).all fun e =>
    let w : Window := ⟨k,x,y,0,a,c,0⟩
    W w n e == laneWeight u b q p false false w n e

theorem markedWeightTile_of_y (u b q : ℕ) (p : Menu) (W : WeightTable) (k x n : ℕ)
    (h : ∀ y, y < q-k-x-n+1 → markedWeightYTile u b q p W k x n y = true) :
    markedWeightTile u b q p W k x n = true := by
  unfold markedWeightTile
  rw [List.all_eq_true]
  intro y hy
  exact h y (List.mem_range.mp hy)

theorem MarkedWeights.of_y {u b q : ℕ} {p : Menu} {W : WeightTable}
    (h : ∀ k ≤ q, ∀ x ≤ q-k, ∀ n ≤ q-k-x, ∀ y, y < q-k-x-n+1 →
      markedWeightYTile u b q p W k x n y = true) :
    MarkedWeights u b q p W :=
  fun k hk x hx n hn => markedWeightTile_of_y u b q p W k x n (h k hk x hx n hn)

#print axioms markedWeightTile_of_y
#print axioms MarkedWeights.of_y
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
