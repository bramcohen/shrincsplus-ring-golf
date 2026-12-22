import Uniform2754LightWeightTile

/-! UNTESTED. `weightTile` split by the surviving second count `y`: a `weightTile` holds when each of its `y`
blocks holds, and `WeightValid` follows from the `y` blocks. Each block can then be certified on its own.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def weightYTile (u b q : ℕ) (p : Menu) (i j : Bool) (W : WeightTable) (k x n y : ℕ) :=
  (List.range (tagRangeSize x)).all fun a =>
  (List.range (tagRangeSize y)).all fun c =>
  (List.range (n+1)).all fun e =>
    let w : Window := ⟨k,x,y,0,a,c,0⟩
    W w n e == laneWeight u b q p i j w n e

theorem weightTile_of_y (u b q : ℕ) (p : Menu) (i j : Bool) (W : WeightTable) (k x n : ℕ)
    (h : ∀ y, y < q-k-x-n+1 → weightYTile u b q p i j W k x n y = true) :
    weightTile u b q p i j W k x n = true := by
  unfold weightTile
  rw [List.all_eq_true]
  intro y hy
  exact h y (List.mem_range.mp hy)

theorem WeightValid.of_y {u b q : ℕ} {p : Menu} {i j : Bool} {W : WeightTable}
    (h : ∀ k ≤ q, ∀ x ≤ q-k, ∀ n ≤ q-k-x, ∀ y, y < q-k-x-n+1 →
      weightYTile u b q p i j W k x n y = true) :
    WeightValid u b q p i j W :=
  fun k hk x hx n hn => weightTile_of_y u b q p i j W k x n (h k hk x hx n hn)

#print axioms weightTile_of_y
#print axioms WeightValid.of_y
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
