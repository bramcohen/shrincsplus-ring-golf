import Uniform2754SmallDueClock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}
namespace Early
theorem highest (h : Paired.History2754Arrival.domain b g) (j : H) (i u : ℕ) :
    (g j).rate u b i ≤ (g j).rate u b (high b (g j)) := by
  have valid := h j
  cases e : g j with
  | centered | pending => exact le_rfl
  | released a t r m =>
    rw [e] at valid
    have rad : 0 < r := by rcases valid.2.2.1 with p|p|p <;> omega
    have hi : 1 ≤ premium r m := by unfold premium;split <;> omega
    simp only [Status.rate,high]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Nat.cast_le.mpr
    unfold enter
    split_ifs <;> omega

theorem upper (h : Paired.History2754Arrival.domain 8 g) (m : Mask) (u : ℕ) (r : H → Run) :
    finalMass g u 8 m r ≤ charge g u 8 (entered g r) *
      (if allowed (shape g) 8 r then tariff g r 1 * History2754.coeff 8 (Choice.plain ∘ r) m else 0) := by
  split
  · have eq : (∏ j,Wide.fee u 8 (g j) (r j)) = paidSend g u 8 r 1 := by simp [paidSend]
    have top : ticket u 8 g r ≤ charge g u 8 (entered g r) :=
      prod_le_prod (fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..))
        (fun j _ => mul_le_mul_of_nonneg_left (highest h j _ _) (by norm_num))
    unfold finalMass
    change (∏ j,Wide.fee u 8 (g j) (r j)) * _ ≤ _
    rw [eq,splitPayment,mul_assoc]
    refine mul_le_mul_of_nonneg_right top (mul_nonneg ?_ (coeffNN ..))
    simp only [tariff,ite_self,mul_one]
    exact prod_nonneg fun _ _ => by unfold unitFee;split_ifs <;> positivity
  rename_i no
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun z => no (permits z))
#print axioms upper
end Early
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
