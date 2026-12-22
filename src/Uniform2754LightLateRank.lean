import Uniform2754ChainWarmProofTraceLight

/-! UNTESTED. The ranks of the late stages are one computation. For `4 <= n` the age pair is `(1, 1)` (`age_late`) and the
stage cube is the shared middle one (`stage_late`), so `rank_late` writes `s.rank n W` as `rows s.q 1 1 W (pairs s.middle)`,
independent of `n`; `rank_four_five` is the instance for stages four and five. No `sorry`. -/
namespace WarmCore.Intake.Light

theorem age_late (u n : Nat) (h : 4 ≤ n) : Setup.age u n = (1,1) := by
  unfold Setup.age
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_late (s : Setup) (n : Nat) (h : 1 ≤ n) : s.stage n = s.middle := by
  unfold Setup.stage
  rw [if_neg (by omega)]

theorem rank_late (s : Setup) (n : Nat) (h : 4 ≤ n) (W : Occupancy) :
    s.rank n W = rows s.q 1 1 W (pairs s.middle) := by
  unfold Setup.rank
  rw [age_late s.u n h, stage_late s n (by omega)]

theorem rank_four_five (s : Setup) (W : Occupancy) : s.rank 4 W = s.rank 5 W := by
  rw [rank_late s 4 (by omega) W, rank_late s 5 (by omega) W]

#print axioms rank_late
#print axioms rank_four_five
end WarmCore.Intake.Light
