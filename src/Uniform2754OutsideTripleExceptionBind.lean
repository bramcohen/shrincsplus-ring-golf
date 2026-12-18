import Uniform2754OutsideTripleExceptionOmit
import Uniform2754OutsideTripleExceptionTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

private theorem cert (m b p : ℕ) (hm : m < 4) (hb : b < 40) (hp : p ≤ b)
    (progress : omitFee (m+1) b p ≠ scale) :
    omitFee m (b+4) p ≤ omitFee (m+1) b p ∧
    30 * ((relevant b).map (omitDue (m+1) b p)).sum ≤ 2048 * omitFee (m+1) b p :=
  ((omitTable ⟨m,hm⟩ ⟨b,hb⟩ ⟨p,by omega⟩).resolve_left
    (Nat.not_lt.mpr hp)).resolve_left progress

private theorem bill (m b p : ℕ) (hm : m ≤ 4) (hb : b < 40) (hp : p ≤ b)
    (progress : omitFee m b p ≠ scale) :
    (∑ e ∈ denseCandidates b p,(omitFee m (denseJump e) (b+1):ℚ)) * (30/2048) ≤
      omitFee m b p := by
  have z : 30 * ((relevant b).map (omitDue m b p)).sum ≤ 2048 * omitFee m b p := by
    cases m with
    | zero =>
      exact ((omitBase ⟨b,hb⟩ ⟨p,by omega⟩).resolve_left (Nat.not_lt.mpr hp)).resolve_left progress
    | succ m => exact (cert m b p (by omega) hb hp progress).2
  have h := (Nat.mul_le_mul_left 30 (sumList (relevant b) (omitDue m b p))).trans z
  unfold omitDue eligible at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2048),mul_comm _ 30,mul_comm _ 2048]
  unfold denseCandidates
  unfold relevant at h
  exact_mod_cast h


def certified : SkipBudget where
  fee := omitFee
  pay := bill
  skip m b p hm hb hp step := (cert m b p hm hb hp step).1
  stop m b p hb := if_neg (by omega)
  initial m lo hi := omitInitial ⟨m,by omega⟩ lo

#print axioms certified
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
