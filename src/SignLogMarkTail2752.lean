import SignLogKeyTail2752
import HonestSignCutoff

/-! Sum over the oracle-dependent mark, preserving the eligibility weight.
See SignLogMarkTail2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest
open Alias29.U2752.Top (root scanFull)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.GiveUp.Marks (joint_le_tsum tsum_good_le_one)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

def ActualCover (sk : SecretKey) (m : Message) : Prop :=
  ∀ h p, evalWithAnswerFn h (root scanFull sk) = some p →
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
    RetryPrefix.gaveUp (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m (tailEntry sk m)
      (2^25) 26 h = true

theorem conditioned {sk : SecretKey} {m : Message} (work : ActualCover sk m) (μ : Digest.Mark) :
    CoversFailure sk m μ := by
  intro h ok miss
  obtain ⟨p,hp,e⟩ := marked_pair sk μ h ok
  rw [← e]
  exact work h p hp miss

theorem tail_fixed (sk : SecretKey) (m : Message)
    (rows : ∀ μ, HasRows sk m μ) (work : ActualCover sk m) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent (KeygenTie.plan.lost sk) (sub.run .sign (sk,m)))] ≤
      (1 : ENNReal) / 2^395 := by
  let c := ENNReal.ofReal (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ)
  have hc : c ≤ (1 : ENNReal) / 2^395 := by
    have h : (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]
  calc _ ≤ ∑' μ : Digest.Mark, Pr[fun z => z.1 = false ∧ z.2.output = none |
          withRandomOracle (withKeyEvent (markedLost sk μ) (sub.run .sign (sk,m)))] :=
        joint_le_tsum (KeygenTie.plan.lost sk) (root scanFull sk) markOf
          (sub.run .sign (sk,m)) (fun r => r.output = none)
    _ ≤ ∑' μ : Digest.Mark, Pr[fun b => b = false | withRandomOracle (markedLost sk μ)] * c :=
        ENNReal.tsum_le_tsum fun μ => key_weighted sk m μ (rows μ) (conditioned work μ)
    _ = (∑' μ : Digest.Mark, Pr[fun b => b = false | withRandomOracle (markedLost sk μ)]) * c :=
        ENNReal.tsum_mul_right
    _ ≤ c := mul_le_of_le_one_left' (tsum_good_le_one (KeygenTie.plan.lost sk) (root scanFull sk) markOf)
    _ ≤ _ := hc

/-- The tail argument of SignerLog.Completeness.sub_complete. -/
theorem tail (rows : ∀ sk m μ, HasRows sk m μ) (work : ∀ sk m, ActualCover sk m) :
    ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (KeygenTie.plan.lost sk) (sub.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395 :=
  fun sk m => tail_fixed sk m (rows sk m) (work sk m)

#print axioms conditioned
#print axioms tail_fixed
#print axioms tail
end
end Alias29.U2752.SignerLog.Scan.TargetStages
