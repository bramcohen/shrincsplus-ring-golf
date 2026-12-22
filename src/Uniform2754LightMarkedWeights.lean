import Uniform2754LightWeightTile

/-! UNTESTED. Only binary inherited tags occur in a prefix ticket. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def markedWeightTile (u b q : ℕ) (p : Menu) (W : WeightTable) (k x n : ℕ) :=
  (List.range (q-k-x-n+1)).all fun y =>
  (List.range (min 2 (tagRangeSize x))).all fun a =>
  (List.range (min 2 (tagRangeSize y))).all fun c =>
  (List.range (n+1)).all fun e =>
    let w : Window := ⟨k,x,y,0,a,c,0⟩
    W w n e == laneWeight u b q p false false w n e

def MarkedWeights (u b q : ℕ) (p : Menu) (W : WeightTable) : Prop :=
  ∀ k ≤ q, ∀ x ≤ q-k, ∀ n ≤ q-k-x, markedWeightTile u b q p W k x n = true

theorem MarkedWeights.read {u b q : ℕ} {p : Menu} {W : WeightTable}
    (ok : MarkedWeights u b q p W) (w : Window) (hw : domain q w)
    (hx : w.tx < 2) (hy : w.ty < 2) (n e : ℕ) (hn : n ≤ q-w.k-w.x) (he : e ≤ n) :
    W (weightKey q n w) n e = laneWeight u b q p false false w n e := by
  have sz : w.k+w.x+w.y+w.z ≤ q := hw.1
  have tile := ok w.k (by omega) w.x (by omega) n hn
  simp only [markedWeightTile, List.all_eq_true, List.mem_range, beq_iff_eq] at tile
  have tagBound (x t : ℕ) (ht : t < 4) (hz : x = 0 → t = 0) : t < tagRangeSize x := by
    unfold tagRangeSize
    by_cases h : x = 0
    · rw [if_pos h, hz h]; decide
    · rw [if_neg h]; exact ht
  let v := weightKey q n w
  obtain ⟨_, tx, ty, _, x, y, _⟩ := weightKey_domain hw n
  have bound : v.y < q-w.k-w.x-n+1 := by simp only [v, weightKey]; omega
  have small : v.ty < 2 := by simp only [v, weightKey]; split <;> omega
  exact (tile v.y bound v.tx (lt_min (show v.tx < 2 from hx) (tagBound v.x v.tx tx x))
    v.ty (lt_min small (tagBound v.y v.ty ty y)) e (by omega)).trans (laneWeight_key u b q p false false w n e)

#print axioms MarkedWeights.read
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
