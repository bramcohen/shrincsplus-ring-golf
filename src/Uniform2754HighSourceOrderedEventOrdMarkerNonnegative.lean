import Uniform2754HighSourceOrderedEventOrdMarkerPolynomial
import Uniform2754HighSourceOrderedEventOrdMarkerMiss

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (S : Res)

theorem scalar_nn (R : Schedule) (f : ℕ → ℚ) (h : ∀ n, 0 ≤ f n)
    (ds : List (Fin 4)) (s : State) (n : ℕ) : 0 ≤ count S R f ds s n := by
  induction ds generalizing s with
  | nil => cases s <;> exact h _
  | cons d ds ih =>
    have hd : 0 ≤ allowBit S d true := by unfold allowBit; split <;> norm_num
    cases s
    · exact (R d).active_nn (ih .active) (mul_nonneg hd (ih .active)) (ih .companion)
    · exact mul_nonneg (R d).scale_nn (div_nonneg
        (mul_nonneg hd (add_nonneg (ih .companion) (ih .spent))) (by norm_num))
    exact mul_nonneg (R d).scale_nn (ih .spent)

theorem column_nn (R : Schedule) (i : ℕ) : 0 ≤ column S R i :=
  scalar_nn S R _ (fun n => by unfold single; split <;> norm_num) _ _ _

theorem polynomial_nn (rs : List Schedule) (i : ℕ) : 0 ≤ polynomial S rs i := by
  induction rs generalizing i with
  | nil => rw [polynomial,single]; split <;> norm_num
  | cons R rs ih =>
    rw [polynomial]
    apply add_nonneg (mul_nonneg (column_nn S R _) (ih i))
    split
    · exact le_rfl
    exact mul_nonneg (column_nn S R _) (ih _)

theorem fee_nn (a : Fees) (ds : List (Fin 4)) : 0 ≤ feeProduct S a ds := by
  induction ds with
  | nil => simp [feeProduct]
  | cons d ds ih =>
    rw [feeProduct,List.map_cons,List.prod_cons]
    apply mul_nonneg _ ih
    split
    · exact a.nn d
    exact zero_le_one

#print axioms polynomial_nn
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
