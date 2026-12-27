import Uniform2752WalkGuardCube16B1
import Uniform2752WalkGuardFit
import Uniform2752WalkGuardSums

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.3 of the note Uniform2754WorkerThreeWalkGuard: a single term of inequality (2).
`CubeAt A k` bounds the sum `cubeSum A k = ∑_n C(28-k,n) 4^n B(k,n)` by `P = 2^500`; each of its
summands is therefore at most `P`. `cube_term` gives, for `t ≤ n ≤ 25`,
`C(28-k,n) 4^n * Packet.bound (A (k+n) n t) (k+n) ≤ 2^500` (the summand for `n`, with the one
packet bound at `t` replacing the sum over `t`), and `cube_term_one` drops the multiplier when
`n ≤ 28-k`. -/
namespace WarmCore.Intake.Light
open Token

theorem cube_term (A : WarmCore.Cube) (k n t : Nat) (hn : n ≤ 25) (ht : t ≤ n)
    (h : CubeAt A k) :
    comb (28-k) n * 4^n * Packet.bound (A (k+n) n t) (k+n) ≤ 2^500 := by
  by_cases hk : n ≤ 28-k
  · unfold CubeAt cubeSum at h
    have h1 := le_accumulate (fun n' => comb (28-k) n' * 4^n' * packetSum A k n')
      (min 25 (28-k) + 1) n (by omega)
    have h2 : Packet.bound (A (k+n) n t) (k+n) ≤ packetSum A k n :=
      le_accumulate (fun t' => Packet.bound (A (k+n) n t') (k+n)) (n+1) t (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.le_trans h1 h)
  · have hz : comb (28-k) n = 0 := by
      rw [comb_eq]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]
    simp

theorem cube_term_one (A : WarmCore.Cube) (k n t : Nat) (hn : n ≤ 25) (ht : t ≤ n)
    (hk : n ≤ 28-k) (h : CubeAt A k) :
    Packet.bound (A (k+n) n t) (k+n) ≤ 2^500 := by
  have h1 := cube_term A k n t hn ht h
  have hc : 1 ≤ comb (28-k) n := by
    rw [comb_eq]
    exact Nat.choose_pos hk
  have h4 : 1 ≤ 4^n := Nat.one_le_pow _ _ (by omega)
  have h5 : 1 ≤ comb (28-k) n * 4^n := Nat.le_trans (by omega) (Nat.mul_le_mul hc h4)
  calc Packet.bound (A (k+n) n t) (k+n)
      = 1 * Packet.bound (A (k+n) n t) (k+n) := (Nat.one_mul _).symm
    _ ≤ comb (28-k) n * 4^n * Packet.bound (A (k+n) n t) (k+n) :=
        Nat.mul_le_mul_right _ h5
    _ ≤ 2^500 := h1

#print axioms cube_term
#print axioms cube_term_one
end WarmCore.Intake.Light
