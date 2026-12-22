import Uniform2754IncompleteD1UpperMoment
import Uniform2754IncompleteSideDigits

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

def auditDegrees (w q p s r t a b x : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => auditDegrees w q p s r t a b x d &&
    decide (d.factorial * digit w d p * r^d * a ≤ digit 352 (q-d) x * s * t^d * b)

theorem auditAt {w q p s r t a b x n : ℕ}
    (ok : auditDegrees w q p s r t a b x n = true) (d : ℕ) (hd : d < n) :
    d.factorial * digit w d p * r^d * a ≤ digit 352 (q-d) x * s * t^d * b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [auditDegrees,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | h
    · exact ok.2
    exact ih ok.1 h

theorem auditSound {w q p s r t a b x : ℕ} {R A : ℚ}
    (ht : 0 < t) (hb : 0 < b) (hr : R = (r : ℚ)/t) (ha : A = (a : ℚ)/b)
    (ok : auditDegrees w q p s r t a b x (q+1) = true) (d : ℕ) (hd : d ≤ q) :
    (d.factorial : ℚ) * digit w d p * R^d * A ≤ (digit 352 (q-d) x : ℚ) * s := by
  have h := auditAt ok d (Nat.lt_succ_of_le hd)
  rw [hr,ha,div_pow,←mul_div_assoc,←mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_right_comm _ (b : ℚ)]
  exact_mod_cast h

#print axioms auditAt
#print axioms auditSound
end Uniform2754.D1.Fresh
