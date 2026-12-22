import Uniform2754LightSparseTransition
import Uniform2754LightMask

/-! UNTESTED. Nothing outside the n+1 arrival lanes can affect this
row. Inactive rows require no lane comparison at all. -/
namespace Uniform2754.LightCost
open Finset

theorem sparseCost_lanes (D R q k x n : ℕ) (M N : ℕ → ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ)
    (same : k+x+n ≤ q → ∀ e ≤ n, M (e+(q+1)*(n-e)) = N (e+(q+1)*(n-e))) :
    sparseCost D R q k x n M W F = sparseCost D R q k x n N W F := by
  rw [sparseCost_eq, sparseCost_eq]
  unfold costN
  split
  · rename_i active
    have bills : billN q n M W = billN q n N W := by
      funext s hb t
      rw [billN, billN, sumTo_eq_range, sumTo_eq_range]
      refine sum_congr rfl fun e he => ?_
      rw [same active e (Nat.le_of_lt_succ (mem_range.mp he))]
    rw [bills]
  · rfl

#print axioms sparseCost_lanes
end Uniform2754.LightCost
