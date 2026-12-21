import Uniform2754ChainLateProofDpPaymentProduct
import Uniform2754ChainLateProofDpRestart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {z : Trace n j}

theorem close_nn (A : ℕ → Finset (Fin n)) (j t : ℕ) : 0 ≤ closeCost j A t := by
  unfold closeCost
  split
  · split
    · rw [blockCost,Alive.RankMask.price_eq]
      unfold avg
      exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)
    · exact zero_le_one
  · exact zero_le_one

theorem weight_daily (t : ℕ) (S : Finset (Fin n)) :
    dayWeight k x y z t * (∏ i ∈ S, debitAt k x y z t i) ≤ daily k x y z t := by
  have one (T : Finset (Fin n)) : 1 ≤ ∏ i ∈ T, debitAt k x y z t i :=
    one_le_prod (fun i _ => debit_one k x y z t i)
  have le : (∏ i ∈ S, debitAt k x y z t i) ≤ ∏ i, debitAt k x y z t i := by
    rw [←prod_sdiff (subset_univ S)]
    exact le_mul_of_one_le_left (zero_le_one.trans (one S)) (one _)
  rw [dayWeight,div_mul_eq_mul_div]
  exact (div_le_iff₀ (zero_lt_one.trans_le (one univ))).mpr
    (mul_le_mul_of_nonneg_left le (daily_nonneg _ _ _ _ _))

theorem weight_empty (d : Fin (j+1)) (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    (empty : (z d).2 = ∅) (S : Finset (Fin n)) :
    dayWeight k x y z d.val * (∏ i ∈ S, debitAt k x y z d.val i) ≤ 1 := by
  refine (weight_daily d.val S).trans ?_
  simpa only [empty,prod_empty] using restart_full d center

#print axioms weight_empty
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
