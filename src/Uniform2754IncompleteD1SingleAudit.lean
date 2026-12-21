import Uniform2754IncompleteD1SingleProfile

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

theorem singleSound {u q data w r t a b x : ℕ} (hq : q ≤ 28)
    {R A : ℚ} (ht : 0 < t) (hb : 0 < b) (hr : R = (r : ℚ)/t) (ha : A = (a : ℚ)/b)
    (profile : ℕ × ℕ → ℕ) (hp : ∀ c, profile (c,1) = singleProfile q w c)
    (ok : singleAudit u q data w r t a b x = true) :
    (1 + ∑ z ∈ classPairs q, upperTable u q (singleCap data) z) * 9^q < 2^w ∧
    ∀ d ≤ q, (d.factorial : ℚ) * digit w d
      (∑ z ∈ classPairs q, upperTable u q (singleCap data) z * profile z) * R^d * A ≤
        (digit 352 (q-d) x : ℚ) * upperScale u q := by
  rw [singleAudit,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [singleRoomEq u q data hq,singleSumEq u q data hq profile,funext hp]
  exact ⟨ok.1,auditSound ht hb hr ha ok.2⟩

#print axioms singleSound
end Uniform2754.D1.Fresh
