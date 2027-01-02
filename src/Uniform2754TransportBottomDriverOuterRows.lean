import Uniform2754TransportBottomDriverOuterTrialMean
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

section
variable {f : Failures} (h : usable f) (t : Carry)
def failAt (r : Salt) (g : Salt → Answer) : ℚ :=
  1 - trial h t (fun i => g (r+i)) (2^26) (f.top,∅) 26
theorem inject (r : Salt) : ∀ i < 2^26, ∀ j < 2^26, r + (i : ℕ) = r + (j : ℕ) → i = j := by
  intro i hi j hj e
  have z := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : i < 2^92),
    Nat.mod_eq_of_lt (by omega : j < 2^92)] at z
  exact z
theorem one_mean (r : Salt) :
    umean (Salt → Answer) (failAt h t r) = 1 - Wide.Scan2754.tries h t := by
  have e := trial_mean h t (fun i => r+i) (2^26) (f.top,∅) 26 (inject r)
  unfold failAt Wide.Scan2754.tries
  rw [← e]
  have sm (A : Type) [Fintype A] [Nonempty A] (p : A → ℚ) :
      (umean A fun a => 1 - p a) = 1 - umean A p := by
    have k := umean_add (fun a => 1 - p a) p
    simp only [sub_add_cancel,umean_const] at k
    exact eq_sub_of_add_eq k.symm
  exact sm _ _
theorem one_bound (r : Salt) :
    umean (Salt → Answer) (failAt h t r) ≤ 1/2^272 := by
  rw [one_mean]
  exact Wide.Scan2754.once _ _
end

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
    (seen : (I → A) → Finset I) (price : I → A → ℚ)
theorem by_row (fixed : ∀ g i a, i ∈ seen (Function.update g i a) ↔ i ∈ seen g) (i : I) :
    (umean (I → A) fun g => if i ∈ seen g then price i (g i) else 0) =
    umean (I → A) fun g => if i ∈ seen g then umean A (price i) else 0 := by
  rw [refresh i]
  apply umean_congr
  intro g
  by_cases ok : i ∈ seen g
  · simp only [fixed,if_pos ok,Function.update_self]
  · simp only [fixed,if_neg ok,umean_const]
theorem row_price (fixed : ∀ g i a, i ∈ seen (Function.update g i a) ↔ i ∈ seen g)
    (q : ℕ) (size : ∀ g, (seen g).card ≤ q) (cap : ℚ) (nn : 0 ≤ cap)
    (per : ∀ i, umean A (price i) ≤ cap) :
    (umean (I → A) fun g => ∑ i ∈ seen g, price i (g i)) ≤ q * cap := by
  have collapse (S : Finset I) (p : I → ℚ) :
      (∑ i, if i ∈ S then p i else 0) = ∑ i ∈ S, p i := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  conv_lhs => arg 2; ext g; rw [←collapse]
  rw [umean_sum _ (fun i g => if i ∈ seen g then price i (g i) else 0)]
  simp_rw [by_row seen price fixed]
  rw [←umean_sum _ (fun i g => if i ∈ seen g then umean A (price i) else 0)]
  refine le_trans ?_ (umean_const (I → A) ((q:ℚ)*cap)).le
  apply umean_mono
  intro g
  rw [collapse]
  refine (sum_le_sum (fun i _ => per i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size g)) nn
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
