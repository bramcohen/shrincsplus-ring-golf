import Uniform2754IncompleteD1ScaledMass
import Uniform2754IncompleteD1TaylorRows
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def scaledRows (w q n : ℕ) (x : ℕ → ℕ → ℕ) :=
  vec ((2*q+1)*w) n (fun i => vec w (q+1) (x i))

def scaledRoom (w q : ℕ) (x : ℕ → ℕ) :=
  (∑ k ∈ range (q+1), x k) * ((q+1)*q.factorial) < 2^w

theorem scaledSize {w q : ℕ} {x : ℕ → ℕ} (h : scaledRoom w q x) :
    vec w (q+1) x * strictKernel w q < 2^((2*q+1)*w) := by
  have b : strictKernel w q ≤ ((q+1)*q.factorial) * (2^w)^q := by
    refine le_trans (show strictKernel w q ≤ kernel w q by
      rw [kernelSplit]; exact Nat.le_add_right _ _) ?_
    refine (vecCeiling w q _).trans (Nat.mul_le_mul_right _ ?_)
    refine (sum_le_sum (fun k _ => Nat.div_le_self q.factorial (q-k).factorial)).trans ?_
    simp
  refine lt_of_le_of_lt (Nat.mul_le_mul (vecCeiling w q _) b) ?_
  rw [mul_mul_mul_comm,←pow_add,show q+q = 2*q by omega,
    Nat.mul_comm (2*q+1) w,pow_mul (2:ℕ) w (2*q+1),pow_succ' (2^w : ℕ) (2*q)]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < ((2:ℕ)^w)^(2*q))

theorem scaledDigit {w q n i : ℕ} (x : ℕ → ℕ → ℕ) (hi : i < n)
    (h : ∀ i < n, scaledRoom w q (x i)) (cap : q.factorial < 2^w) (j : ℕ) :
    digit w (q+j) (digit ((2*q+1)*w) i (scaledRows w q n x * strictKernel w q)) =
      j.factorial * strictThin q (mass q (x i)) j := by
  have small (k : ℕ) (hk : k < n) :
      strictKernel w q * vec w (q+1) (x k) < 2^((2*q+1)*w) := by
    rw [mul_comm]
    exact scaledSize (h k hk)
  rw [scaledRows,mul_comm _ (strictKernel w q),times,digitVec small hi,mul_comm]
  apply strictMassDigit _ cap
  rw [←sum_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))) (h i hi)

#print axioms scaledDigit
end Uniform2754.SideEval.Wide.Thinning
