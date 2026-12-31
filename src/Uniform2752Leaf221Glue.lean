import ShrincsGolf.Statements
import Admission2752
import VerificationFixedHash
import SignLoopTermination
import Keygen2752
import HonestCostTransfer
import SignAverageMoment
import IssuedSignatures
namespace Uniform2752.Leaf221Glue
open ShrincsGolf OracleComp OracleComp.EvalDist
set_option autoImplicit false
theorem ofReal_quot (Q : Nat) :
  ENNReal.ofReal ((Q : ℝ) * (1 / 2 ^ 127)) = (Q : ENNReal) / 2 ^ SECURITY_BITS := by
 have h : (0 : ℝ) < 2 ^ 127 := by positivity
 rw [ENNReal.ofReal_mul (Nat.cast_nonneg Q), ENNReal.ofReal_natCast, one_div,
  ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
  div_eq_mul_inv]
 rfl
theorem security_of_leaf (submission : Submission)
  (winProb : Adversary submission.sizes → Nat → ENNReal)
  (link : ∀ (adversary : Adversary submission.sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | submission.securityExperiment adversary]
      ≤ winProb adversary Q)
  (leaf : ∀ (adversary : Adversary submission.sizes) (Q : Nat), 3 ≤ Q → Q - 2 ≤ 2 ^ 127 →
    winProb adversary Q ≤ ENNReal.ofReal ((Q : ℝ) * (1 / 2 ^ 127)))
  (floor : ∀ (adversary : Adversary submission.sizes) (Q : Nat), 1 ≤ Q → Q < 3 →
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | submission.securityExperiment adversary]
      ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
  submission.Security := by
 intro adversary Q hQ
 by_cases small : Q < 3
 · exact floor adversary Q hQ small
 · by_cases big : Q - 2 ≤ 2 ^ 127
   · exact (link adversary Q hQ).trans
      ((leaf adversary Q (not_lt.mp small) big).trans (ofReal_quot Q).le)
   · refine probEvent_le_one.trans ?_
     have hb : 2 ^ SECURITY_BITS ≤ Q := by
      have : 2 ^ 127 < Q - 2 := not_le.mp big
      simp only [SECURITY_BITS]
      omega
     rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
     exact_mod_cast hb
#print axioms security_of_leaf
end Uniform2752.Leaf221Glue
