import Uniform2754IncompleteD1MomentAudit

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

def fullProfile (q w : ℕ) (z : ℕ × ℕ) :=
  (1+8*2^w)^z.2 * (1+2*2^w)^(z.1-z.2) * (1+2^w)^(q-z.1)

def fullAudit (q w s r t a b x : ℕ) (cost : ℕ × ℕ → ℕ) :=
  decide ((1 + classFold q cost) * 9^q < 2^w) &&
  auditDegrees w q (classFold q (fun z => cost z * fullProfile q w z)) s r t a b x (q+1)

theorem fullSound {q w s r t a b x : ℕ} {cost : ℕ × ℕ → ℕ}
    {R A : ℚ} (ht : 0 < t) (hb : 0 < b) (hr : R = (r : ℚ)/t) (ha : A = (a : ℚ)/b)
    (profile : ℕ × ℕ → ℕ) (hp : ∀ z, profile z = fullProfile q w z)
    (ok : fullAudit q w s r t a b x cost = true) :
    (1 + ∑ z ∈ classPairs q, cost z) * 9^q < 2^w ∧
    ∀ d ≤ q, (d.factorial : ℚ) * digit w d
      (∑ z ∈ classPairs q, cost z * profile z) * R^d * A ≤
        (digit 352 (q-d) x : ℚ) * s := by
  rw [fullAudit,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [funext hp,classFoldEq,classFoldEq]
  exact ⟨ok.1,auditSound ht hb hr ha ok.2⟩

#print axioms fullSound
end Uniform2754.D1.Fresh
