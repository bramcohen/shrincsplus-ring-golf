import Uniform2754LightWeightTile

/-! UNTESTED. The final transition prices only windows with `ty = tz = 0`, so its weight check needs only the
surviving keys with `ty = 0`. `weightRootTile` checks those, and `WeightRoot.read` returns the lane weight
at the key of any window with `ty = 0`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def weightRootTile (u b q : ℕ) (p : Menu) (i j : Bool) (W : WeightTable) (k x n : ℕ) :=
  (List.range (q-k-x-n+1)).all fun y =>
  (List.range (tagRangeSize x)).all fun a =>
  (List.range (n+1)).all fun e =>
    let w : Window := ⟨k,x,y,0,a,0,0⟩
    W w n e == laneWeight u b q p i j w n e

def WeightRoot (u b q : ℕ) (p : Menu) (i j : Bool) (W : WeightTable) : Prop :=
  ∀ k ≤ q, ∀ x ≤ q-k, ∀ n ≤ q-k-x, weightRootTile u b q p i j W k x n = true

theorem WeightRoot.read {u b q : ℕ} {p : Menu} {i j : Bool} {W : WeightTable}
    (ok : WeightRoot u b q p i j W) (w : Window) (hw : domain q w) (hty : w.ty = 0)
    (n e : ℕ) (hn : n ≤ q-w.k-w.x) (he : e ≤ n) :
    W (weightKey q n w) n e = laneWeight u b q p i j w n e := by
  have sz : w.k+w.x+w.y+w.z ≤ q := hw.1
  have tile := ok w.k (by omega) w.x (by omega) n hn
  simp only [weightRootTile, List.all_eq_true, List.mem_range, beq_iff_eq] at tile
  have tagBound (x t : ℕ) (ht : t < 4) (hz : x = 0 → t = 0) : t < tagRangeSize x := by
    unfold tagRangeSize
    by_cases h : x = 0
    · rw [if_pos h, hz h]; decide
    · rw [if_neg h]; exact ht
  have key : weightKey q n w = ⟨w.k, w.x, min w.y (q-w.x-(w.k+n)), 0, w.tx, 0, 0⟩ := by
    unfold weightKey
    simp only [hty, ite_self]
  obtain ⟨_, tx, _, _, x, _, _⟩ := weightKey_domain hw n
  have bound : min w.y (q-w.x-(w.k+n)) < q-w.k-w.x-n+1 := by omega
  rw [← laneWeight_key u b q p i j w n e, key]
  exact tile _ bound w.tx (tagBound w.x w.tx tx x) e (by omega)

#print axioms WeightRoot.read
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
