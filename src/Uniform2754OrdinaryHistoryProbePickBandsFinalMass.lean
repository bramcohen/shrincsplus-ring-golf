import Uniform2754OrdinaryHistoryProbePickBandsTagged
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


def finalMass (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :=
  (∏ j,Wide.fee u b.val (g j) (r j)) * History2754.coeff b (Choice.plain ∘ r) m

theorem coeffNN (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ History2754.coeff b (Choice.plain ∘ r) m := by
  rw [← rankOnce]
  exact div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity)

theorem massNN (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ finalMass g u b m r :=
  mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) (coeffNN ..)

theorem feeLe (g : Status) (u b : ℕ) (r : Run) (v : Bool) :
    Wide.fee u b g r ≤ Paired.cost g u b v (.plain r) := by
  unfold Wide.fee Paired.cost
  split
  · exact le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (Status.ratePos ..)
    (Nat.cast_nonneg _)) (by norm_num))
  apply Nat.cast_le.mpr
  simp only [prepaid,if_true,Choice.radius]
  split_ifs <;> decide

theorem massLe (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    finalMass g u b m r ≤ transition g u b m r := by
  rw [finalMass,transition,←sends]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => Paired.costPos ..) (fun _ _ => feeLe ..)) (coeffNN ..)

theorem onRow (b : Fin 11) (h : Well b.val g) (m : Mask)
    (ok : finalMass g u b m r ≠ 0) : transition g u b m r ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (massNN ..) (Ne.symm ok)) (massLe ..))

theorem finalUpper (b : Fin 11) (h : Well b.val g) (m : Mask) (u : ℕ) (r : H → Run) :
    finalMass g u b m r ≤ charge g u b.val (entered g r) *
      (if allowed g b.val r then tariff g r 1 * History2754.coeff b (Choice.plain ∘ r) m else 0) := by
  split
  · have eq : (∏ j,Wide.fee u b.val (g j) (r j)) = paidSend g u b.val r 1 := by
      simp [paidSend]
    rw [finalMass,eq,splitPayment,mul_assoc]
    refine mul_le_mul_of_nonneg_right (topTicket h u r) (mul_nonneg ?_ (coeffNN ..))
    simp only [tariff,ite_self,mul_one]
    exact prod_nonneg fun _ _ => by unfold unitFee;split_ifs <;> positivity
  rename_i no
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun z => no (validRow b h m (onRow b h m z)))

#print axioms finalUpper
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
