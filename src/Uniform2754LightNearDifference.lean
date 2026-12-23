import Uniform2754LightLaneSupport

/-! UNTESTED. For a fixed flag assignment the two near lanes differ
only in the enter weight of their last group. Subtract before taking maxima. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Polynomial
open PhysicalSum.ChainRim.Duty PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Uniform2754.Small.Packed
noncomputable section
set_option maxHeartbeats 2400000

def nearBase (g : Code → ℕ) : List PhysicalSum.ChainRim.Duty.LatePair.Joint.Group :=
  [⟨g (2,1,2,1),2,2,1,1⟩, ⟨g (4,1,4,1),4,4,1,1⟩]

private theorem nearCoeff (cs : List PhysicalSum.ChainRim.Duty.LatePair.Joint.Group)
    (sz : span cs ≤ 28) (ok : ∀ c ∈ cs, c.enter+c.unit ≤ 16) (x y : ℕ) :
    laneWord cs 1 x y = (jointSeries 28 (cs.map (setLane 1))).coeff (29*y+x) := by
  have fit : (jointSeries 28 (cs.map (setLane 1))).eval 1 < 2^128 := by
    rw [jointEval]
    exact safeLane _ _ sz ok
  unfold laneWord
  rw [← jointEval, polynomial_limb _ _ fit]

private theorem nearSplit (g : Code → ℕ) (h : g (8,0,8,1) ≤ 1) :
    jointSeries 28 ((hotGroups g).map (setLane 1)) =
      jointSeries 28 ((quietGroups g).map (setLane 1)) +
        Polynomial.C (8 * g (8,0,8,1)) *
          (jointSeries 28 ((nearBase g).map (setLane 1)) * Polynomial.X^1) := by
  have cases8 : g (8,0,8,1) = 0 ∨ g (8,0,8,1) = 1 := by omega
  rcases cases8 with h0 | h1
  · simp [hotGroups, hotCodes, quietGroups, groupOf, setLane, jointSeries, h0]
  · simp only [hotGroups, hotCodes, quietGroups, nearBase, groupOf, setLane, List.map_cons,
      List.map_nil, jointSeries, h1, pow_one, mul_one, map_zero, zero_mul, zero_add]
    ring

theorem nearDifference (g : Code → ℕ) (sz : span (hotGroups g) ≤ 28)
    (h : g (8,0,8,1) ≤ 1) (x y : ℕ) :
    laneWord (hotGroups g) 1 x y - laneWord (quietGroups g) 1 x y =
      8 * g (8,0,8,1) * (if 1 ≤ 29*y+x then
        (jointSeries 28 ((nearBase g).map (setLane 1))).coeff (29*y+x-1) else 0) := by
  have hot : ∀ c ∈ hotGroups g, c.enter+c.unit ≤ 16 := by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ z ∈ hotCodes, z.1+z.2.2.1 ≤ 16 by decide) z hz
  have quiet : ∀ c ∈ quietGroups g, c.enter+c.unit ≤ 16 := by
    intro c hc
    simp only [quietGroups, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num
  have sq : span (quietGroups g) ≤ 28 := by
    simpa only [span, hotGroups, hotCodes, groupOf, quietGroups, List.map_cons, List.map_nil]
      using sz
  rw [nearCoeff _ sz hot, nearCoeff _ sq quiet, nearSplit g h, coeff_add, Nat.add_sub_cancel_left,
    coeff_C_mul, coeff_mul_X_pow']

#print axioms nearDifference

/-- Read the smaller two-group word directly. At column zero the shifted
index would wrap into column 28, outside the remaining span. -/
theorem nearDifference_word (g : Code → ℕ) (sz : span (hotGroups g) ≤ 28)
    (h : g (8,0,8,1) ≤ 1) (x y : ℕ) :
    laneWord (hotGroups g) 1 x y - laneWord (quietGroups g) 1 x y =
      if x = 0 then 0 else 8 * g (8,0,8,1) * laneWord (nearBase g) 1 (x-1) y := by
  have cap : span (nearBase g) + g (8,0,8,1) ≤ 28 := by
    simp only [span, hotGroups, hotCodes, groupOf, nearBase, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at sz ⊢
    omega
  have ok : ∀ c ∈ nearBase g, c.enter+c.unit ≤ 16 := by
    intro c hc
    simp only [nearBase, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num
  have small : span (nearBase g) ≤ 28 := by omega
  rw [nearDifference g sz h]
  by_cases hx : x = 0
  · subst x
    rw [if_pos rfl]
    by_cases hg : g (8,0,8,1) = 0
    · rw [hg, mul_zero, zero_mul]
    cases y with
    | zero => simp
    | succ y =>
      have empty := laneWord_zero (nearBase g) 1 28 y small (by decide) ok
        (by simp [nearBase]) (by omega)
      rw [nearCoeff _ small ok] at empty
      rw [if_pos (by omega : 1 ≤ 29*(y+1)+0),
        show 29*(y+1)+0-1 = 29*y+28 by omega, empty, mul_zero]
  · rw [if_neg hx, if_pos (show 1 ≤ 29*y+x by omega),
      nearCoeff _ small ok, show 29*y+x-1 = 29*y+(x-1) by omega]

#print axioms nearDifference_word
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
