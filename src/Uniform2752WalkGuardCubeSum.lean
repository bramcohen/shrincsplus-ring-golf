import Uniform2752WalkGuardCubeTerm

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: the sum over the entrant count `n` in
(4). Since `C(q-k-i, n) ≤ C(28-k, n)` for `q ≤ 28`, inequality (2)
bounds `∑_{n<N} C(q-k-i,n) 4^n B(k,n)` by `P = 2^500` for every `N ≤ min 25 (28-k) + 1`
(`cube_input`). -/
namespace WarmCore.Intake.Light
open Token

theorem cube_input (A : WarmCore.Cube) (q k i N : Nat) (hq : q ≤ 28) (hk : k + i ≤ q)
    (hN : N ≤ min 25 (28 - k) + 1) (h : CubeAt A k) :
    ∑ n ∈ Finset.range N, (q - (k + i)).choose n * 4 ^ n * packetSum A k n ≤ 2 ^ 500 := by
  unfold CubeAt cubeSum at h
  rw [acc_eq] at h
  simp only [comb_eq] at h
  refine Nat.le_trans ?_ h
  refine Nat.le_trans (Finset.sum_le_sum (g := fun n => (28 - k).choose n * 4 ^ n * packetSum A k n)
    ?_) ?_
  · intro n _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose n (by omega)))
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono hN)

#print axioms cube_input
end WarmCore.Intake.Light
