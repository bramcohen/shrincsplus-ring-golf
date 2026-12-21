import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
UNTESTED (not built by the author).

Grouping a finite sum by a bounded key, the first step of the rowwise bound of the b7 source: the sum over selected
masks `m` of `F m (key m)` (with `key m = (due inc d m).card`) equals the sum over `r < N` of the sums over the masks with
`key m = r`.  Generic in the index type.  No `sorry`.
-/
open Finset
namespace LightFiberSum

theorem sum_by_key {M : Type*} {R : Type*} [AddCommMonoid R]
    (S : Finset M) (key : M → ℕ) (N : ℕ) (hb : ∀ m ∈ S, key m < N) (F : M → ℕ → R) :
    ∑ m ∈ S, F m (key m) = ∑ r ∈ range N, ∑ m ∈ S with key m = r, F m r := by
  refine (Finset.sum_fiberwise_of_maps_to (s := S) (t := range N) (g := key)
    (fun m hm => mem_range.mpr (hb m hm)) (fun m => F m (key m))).symm.trans ?_
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun m hm => ?_
  rw [(mem_filter.mp hm).2]

theorem sum_by_key_le {M : Type*} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R]
    (S : Finset M) (key : M → ℕ) (N : ℕ) (hb : ∀ m ∈ S, key m < N) (F : M → ℕ → R) (G : ℕ → R)
    (h : ∀ r ∈ range N, ∑ m ∈ S with key m = r, F m r ≤ G r) :
    ∑ m ∈ S, F m (key m) ≤ ∑ r ∈ range N, G r := by
  rw [sum_by_key S key N hb F]
  exact sum_le_sum h

#print axioms sum_by_key
#print axioms sum_by_key_le
end LightFiberSum
