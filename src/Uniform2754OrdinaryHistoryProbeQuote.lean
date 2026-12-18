import Uniform2754OrdinaryHistoryProbeBellman
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

structure MomentRule (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) where
  U : Finset Probe
  W : Probe → ℚ
  F : Factors
  legal : ∀ q ∈ U,selected j b q
  unit : ∀ q ∈ U,1 ≤ W q
  localPay : ∀ a,rewarded k j r b W U a ≤ F.amount k a

variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : MomentRule k j r b)

def MomentRule.price (n : ℕ) :=
  (avg (fun x => R.F.tableStep 11 (startVertex k x)))^n / ∏ q ∈ R.U,R.W q

theorem MomentRule.pay (n : ℕ) :
    probeSweep k j r b n R.U ≤ R.price n := by
  have lower : 1 ≤ ∏ q ∈ R.U,R.W q := one_le_prod R.unit
  have pos : 0 < ∏ q ∈ R.U,R.W q := lt_of_lt_of_le zero_lt_one lower
  rw [MomentRule.price,le_div_iff₀ pos,mul_comm,←Factors.dpPrice,←Factors.factorMean]
  have h := compareMoment k j r b R.W R.U R.unit n ∅ R.U (Subset.refl _)
  rw [empty_union,weightedEmpty] at h
  apply h.trans
  refine pow_le_pow_left₀ ?_ (avgMono R.localPay) n
  unfold avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro a _
  unfold rewarded
  split
  · exact le_rfl
  apply prod_nonneg
  intro q hq
  split
  · exact zero_le_one.trans (R.unit q hq)
  exact zero_le_one

theorem momentUpper (S : ∀ b,MomentRule k j r b) (hj : j<44) (n : ℕ) :
    probeOrdinary k j r n ≤ ∑ b,(S b).price n := by
  let s : Screen j := ⟨fun b => (S b).U,fun b => (S b).legal⟩
  have h := Ledger.sound k j r (screened k j r s) n
  rw [screenStart k j r s n hj] at h
  exact h.trans (sum_le_sum (fun b _ => (S b).pay n))

#print axioms momentUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
