import Uniform2754LatePrefixPlans

/-! Bound the ordered pair sum in integer point units before scaling. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ} (r : Row) (t : ℕ) (s : State) (m mode : ℕ)
variable (d : Fin n → ℕ) (F : Move → ℚ)

theorem pair_pool (P : Bool → Finset (Fin n)) (a c : Bool) (nn : ∀ v, 0 ≤ F v)
    (inner outer : ℕ) (lo : ∑ i ∈ P a, lanePoint r d (t+1) 1024 i ≤ inner)
    (hi : ∀ i ∈ P a, ∑ j ∈ (P c).erase i, lanePoint r d (t+1) 1023 j ≤ outer) :
    ((pairs P a c).map (Plan.cost r t s m mode d F)).sum ≤
      pairSum s (m+(mode == 2).toNat) inner outer a c F := by
  let val := F (pairMove s (m+(mode == 2).toNat) a c)
  let f := lanePoint r d (t+1) 1024
  let g := lanePoint r d (t+1) 1023
  have eq (i j : Fin n) :
      Plan.cost r t s m mode d F (.pair a c i j) = ↑(f i*g j) * ((1:ℚ)/2^96 * val) := by
    change unitRate (f i) * unitRate (g j) * val = _
    rw [Nat.cast_mul,unitRate,unitRate]
    ring
  rw [pairs,sum_bind,sum_plan]
  simp only [List.map_map,Function.comp_def,sum_plan,eq,←sum_mul,←Nat.cast_sum]
  have le := ordered_pairs (P a) (P c) f g lo hi
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
    (mul_nonneg (by positivity) (nn _))) ?_
  change ↑(inner*outer) * ((1:ℚ)/2^96 * val) ≤ unitRate inner * unitRate outer * val
  rw [Nat.cast_mul,unitRate,unitRate]
  exact le_of_eq (by ring)

#print axioms pair_pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
