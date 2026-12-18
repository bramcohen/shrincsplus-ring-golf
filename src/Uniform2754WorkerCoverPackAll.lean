import Uniform2754WorkerCoverPackFresh
import Uniform2754WorkerCoverPackAlias1
import Uniform2754WorkerCoverPackAlias2

namespace Uniform2754.EndCoverDP.Pack
open EndCovers

/-- All 234 entries of the endpoint table, including the zero prefixes. -/
theorem dpAgrees_table (c k : ℕ) (hc : c ≤ 2) (hk : k < 78) :
    coverCount c k = coeff c k := by
  interval_cases c
  · exact agree_zero k hk
  · exact agree_one k hk
  · exact agree_two k hk

/-- The unbounded MarkedRoleBound follows for counts supported on the table
    when they are dominated by the cover recurrence there. -/
theorem markedRoleBound_of_support {N : ArcCount}
    (hs : ∀ c k, 2 < c ∨ 78 ≤ k → N c k = 0)
    (h : ∀ c k, c ≤ 2 → k < 78 → N c k ≤ coverCount c k) :
    MarkedRoleBound N := by
  intro c k
  by_cases ho : 2 < c ∨ 78 ≤ k
  · rw [hs c k ho]
    exact Nat.zero_le _
  exact (h c k (by omega) (by omega)).trans_eq (dpAgrees_table c k (by omega) (by omega))

/-- The size ledger already restricts its indices to the checked rectangle. -/
theorem sizeCost_eq (sz : ℕ) : sizeCost coverCount sz = tableSizeCost sz := by
  apply Finset.sum_congr rfl
  intro p _
  unfold roleCost tableCost
  rw [dpAgrees_table _ _ (by have := p.1.isLt; omega) p.2.isLt]

theorem sizeCost_sum_eq (S : Finset ℕ) :
    ∑ sz ∈ S, sizeCost coverCount sz = ∑ sz ∈ S, tableSizeCost sz :=
  Finset.sum_congr rfl fun sz _ => sizeCost_eq sz

#print axioms dpAgrees_table
#print axioms markedRoleBound_of_support
#print axioms sizeCost_eq
#print axioms sizeCost_sum_eq
end Uniform2754.EndCoverDP.Pack
