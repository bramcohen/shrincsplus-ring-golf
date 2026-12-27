import Uniform2752WalkGuardOutLow

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: inequality (2) at the input count `k`
splits into the live part `lowSum` (`k + n ≤ 9`, charged to fees) and the spill part `highSum`
(`k + n > 9`, charged to the old entries), and the two parts together stay below `2^500`
(`low_add_high`). -/
namespace WarmCore.Intake.Light
open Finset Token

/-- The part of inequality (2) with `k + n > 9`. -/
def highSum (A : WarmCore.Cube) (q k : Nat) : Nat :=
  ∑ n ∈ Ico (min (9 - k) (q - k) + 1) (min 25 (28 - k) + 1),
    (28 - k).choose n * 4 ^ n * packetSum A k n

theorem low_add_high (A : WarmCore.Cube) (q k : Nat) (hq : q ≤ 28) (hk : k ≤ 28)
    (hcube : CubeAt A k) : lowSum A q k + highSum A q k ≤ 2 ^ 500 := by
  have h := hcube
  simp only [CubeAt, cubeSum, acc_eq, comb_eq] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  unfold lowSum highSum
  exact Finset.sum_range_add_sum_Ico _ (by omega)

#print axioms low_add_high
end WarmCore.Intake.Light
