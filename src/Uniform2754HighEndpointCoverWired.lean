/-
The marked-role bound, discharged.

`Uniform2754HighEndpointCovers.lean` reduced the projected branch's link to the
marker table to one named hypothesis, `MarkedRoleBound N`, over an abstract
count `N`.  `Uniform2754HighEndpointCoverDP.lean` defined the count,
`coverCount`, as the `r = 0` slice of `pack_complete.cpp`'s dynamic program.
greimela-73's CH26 (`Uniform2754WorkerCoverPackAll.lean`, ccae9d98, rechecked
and accepted by primary) proves the two agree on the whole table,
`Pack.dpAgrees_table c k (hc : c ≤ 2) (hk : k < 78)`, all 234 entries.

This file draws the consequence for the object the generator actually computes.
`pack_complete.cpp` keeps arrays indexed by alias count `c ≤ 2` and fresh
degree `k ≤ 77`, and only takes an alias step while `c < 2` and a fresh step
while `k < 77`, so chains that would leave that range are dropped.  `genCount`
is `coverCount` truncated to the same range.  Inside the range nothing is lost
by truncating, because `c` and `k` only increase along a chain; outside it the
generator reports nothing.  `coverCount` itself is *not* bounded by the table
outside the range -- `coverCount 0 1025 ≥ 1` while `coeff 0 1025 = 0`, see
`CoverDP.lean` -- which is why the statement is about `genCount`.

So `MarkedRoleBound genCount` holds with no hypothesis at all, with equality,
and the review's per-size cost of the generator's count equals the table's.

No `sorry`.
-/
import Uniform2754WorkerCoverPackAll

namespace Uniform2754
namespace EndCoverWired

open Uniform2754.EndCovers Uniform2754.EndCoverDP Uniform2754.EndMarker

/-- The count `pack_complete.cpp` computes: `coverCount` restricted to its
array bounds, alias count `c ≤ 2` and fresh degree `k ≤ 77`. -/
def genCount (c k : ℕ) : ℕ := if c ≤ 2 ∧ k < 78 then coverCount c k else 0

theorem genCount_eq_coverCount {c k : ℕ} (hc : c ≤ 2) (hk : k < 78) :
    genCount c k = coverCount c k := by
  simp [genCount, hc, hk]

/-- Above `c = 2` the table is zero: every `markCoeff c` with `c ≥ 3` is the
default row, the same as `markCoeff 3`. -/
theorem markCoeff_of_gt_two {c : ℕ} (h : 2 < c) (k : Fin 78) : markCoeff c k = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 3 := ⟨c - 3, by omega⟩
  exact markCoeff_of_three k

theorem coeff_of_gt_two {c k : ℕ} (h : 2 < c) : coeff c k = 0 := by
  unfold coeff
  split
  · exact markCoeff_of_gt_two h _
  · rfl

/-- **The table is the generator's count**, everywhere, unconditionally. -/
theorem genCount_eq_coeff (c k : ℕ) : genCount c k = coeff c k := by
  unfold genCount
  split
  · next h => exact Pack.dpAgrees_table c k h.1 h.2
  · next h =>
    rcases not_and_or.mp h with hc | hk
    · exact (coeff_of_gt_two (by omega)).symm
    · exact (coeff_of_ge (by omega)).symm

/-- **`MarkedRoleBound`, discharged** for the generator's count, with no
hypothesis. -/
theorem markedRoleBound_genCount : MarkedRoleBound genCount :=
  fun c k => (genCount_eq_coeff c k).le

/-- The review's per-size cost of the generator's count is exactly the
table's. -/
theorem sizeCost_genCount_eq (sz : ℕ) : sizeCost genCount sz = tableSizeCost sz := by
  apply Finset.sum_congr rfl
  intro p _
  unfold roleCost tableCost
  rw [genCount_eq_coeff]

theorem sizeCost_genCount_sum_eq (S : Finset ℕ) :
    ∑ sz ∈ S, sizeCost genCount sz = ∑ sz ∈ S, tableSizeCost sz :=
  Finset.sum_congr rfl fun sz _ => sizeCost_genCount_eq sz

#print axioms genCount_eq_coeff
#print axioms markedRoleBound_genCount
#print axioms sizeCost_genCount_eq
#print axioms sizeCost_genCount_sum_eq

end EndCoverWired
end Uniform2754
