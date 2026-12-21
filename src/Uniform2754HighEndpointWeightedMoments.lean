import Uniform2754LateWeightedLinkHigh

/-! Use the actual census as the moment row, including at zero-weight
endpoints where division by the target would lose information. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open Finset OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace Billing

theorem cellWeight_nn (k : Fin 3) (e j : ℕ) : 0 ≤ Link.cellWeight k e j := by
  unfold Link.cellWeight
  split <;> exact weightBy_nonneg _ _ _

theorem cellWeight_target (k : Fin 3) (e j : ℕ) :
    Link.cellWeight k e j ≤ target k (e+1) j := le_rfl

theorem moment_eq (k : Fin 3) (e j : ℕ) (hj : j < 44) (d : ℕ) :
    moments k (e+1) j d =
      total (grid (e+1)) (census k (Nat.succ_pos e) hj) k (e+1) j d / 2 := by
  by_cases hz : Link.cellWeight k e j = 0
  · rw [moments,dif_pos ⟨Nat.succ_pos e,hj⟩]
  · exact mul_left_cancel₀ hz (exact_moment k e j hj d).symm

theorem moment_nn (k : Fin 3) (e j : ℕ) (hj : j < 44) (d : ℕ) :
    0 ≤ moments k (e+1) j d := by
  rw [moment_eq k e j hj d]
  unfold total
  exact div_nonneg (sum_nonneg fun p _ => mul_nonneg (censusNN k _ _ p)
    (mul_nonneg (by norm_num) (p.quoteNN ..))) (by norm_num)

#print axioms moment_eq
#print axioms moment_nn
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
