import Uniform2754OrdinaryHistoryProbePickBandsCohorts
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


def unitFee (v : Status) (r : Run) : ℚ :=
  if r=.dark then 1 else
  (if v.live then 1 else (1:ℚ)/4096) * (r.atom 1).copies / 16

def inflation (u b : ℕ) (v : Status) (r : Run) : ℚ :=
  if v.live=false ∧ r≠.dark then 4096 * v.rate u b r.first else 1

theorem feeSplit (u b : ℕ) (v : Status) (r : Run) :
    Wide.fee u b v r = inflation u b v r * unitFee v r := by
  simp only [Wide.fee,Paired.cost,Choice.shape,prepaid,if_true,Nat.cast_one,mul_one,
    inflation,unitFee]
  by_cases off : r=.dark
  · simp [off]
  cases v <;> simp only [Status.live,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,ne_eq,off,
    not_false_eq_true,and_true,Status.rate] <;> ring

def ticket (u b : ℕ) (g : H → Status) (r : H → Run) :=
  ∏ j ∈ entered g r,4096 * (g j).rate u b (r j).first

def tariff (g : H → Status) (r : H → Run) (n : ℚ) :=
  ∏ j,unitFee (g j) (r j) * (if (r j).wide then n else 1)

theorem splitPayment (u b : ℕ) (g : H → Status) (r : H → Run) (n : ℚ) :
    paidSend g u b r n = ticket u b g r * tariff g r n := by
  unfold paidSend ticket entered tariff
  rw [prod_filter,←prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [feeSplit,mul_assoc];rfl

def unitTransition (g : H → Status) (b : Fin 11) (m : Mask) (r : H → Run) :=
  ((tariff g r 0 + tariff g r 2)/2) * History2754.coeff b (Choice.plain ∘ r) m

theorem splitTransition (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    transition g u b m r = ticket u b.val g r * unitTransition g b m r := by
  rw [transition,unitTransition,splitPayment,splitPayment]
  ring

#print axioms splitTransition
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def high (b : ℕ) : Status → ℕ
  | .released w _ _ _ => if b-w=2 then 2 else 0
  | _ => 0

theorem top (h : Well b g) (j : H) (i u : ℕ) :
    (g j).rate u b i ≤ (g j).rate u b (high b (g j)) := by
  have valid := h.ready j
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

def charge (g : H → Status) (u b : ℕ) (S : Finset H) :=
  ∏ j ∈ S,4096 * (g j).rate u b (high b (g j))

theorem topTicket (h : Well b g) (u : ℕ) (r : H → Run) :
    ticket u b g r ≤ charge g u b (entered g r) := by
  exact prod_le_prod (fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..))
    (fun j _ => mul_le_mul_of_nonneg_left (top h j _ _) (by norm_num))

theorem unitNonneg (g : H → Status) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ unitTransition g b m r := by
  have pos (n : ℚ) (hn : 0 ≤ n) : 0 ≤ tariff g r n := by
    refine prod_nonneg fun i _ => mul_nonneg ?_ ?_
    · unfold unitFee
      split_ifs <;> positivity
    split <;> first | exact hn | norm_num
  rw [unitTransition,←rankOnce]
  exact mul_nonneg (div_nonneg (add_nonneg (pos 0 le_rfl) (pos 2 (by norm_num))) (by norm_num))
    (div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity))

#print axioms topTicket
#print axioms unitNonneg
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
