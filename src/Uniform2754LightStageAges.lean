import Uniform2754LightLateState

/-! UNTESTED. The ranks of stages one to three with their explicit age pairs, completing `LateRank`: `rank_one`, `rank_two` and
`rank_three` write `s.rank n W` as `rows` with the ages `(u-1,u)`, `(2u-2,2u-1)` and `(32u-32,32u-31)` over the shared middle
cube, and `state_three`, `state_four` are the matching clipped states. No `sorry`. -/
namespace WarmCore.Intake.Light

theorem rank_one (s : Setup) (W : Occupancy) :
    s.rank 1 W = rows s.q (s.u-1) s.u W (pairs s.middle) := by
  unfold Setup.rank
  rw [stage_late s 1 (by omega)]
  have : Setup.age s.u 1 = (s.u-1, s.u) := by
    unfold Setup.age
    rw [if_pos (by omega)]
  rw [this]

theorem rank_two (s : Setup) (W : Occupancy) :
    s.rank 2 W = rows s.q (2*s.u-2) (2*s.u-1) W (pairs s.middle) := by
  unfold Setup.rank
  rw [stage_late s 2 (by omega)]
  have : Setup.age s.u 2 = (2*s.u-2, 2*s.u-1) := by
    unfold Setup.age
    rw [if_neg (by omega), if_pos (by omega)]
  rw [this]

theorem rank_three (s : Setup) (W : Occupancy) :
    s.rank 3 W = rows s.q (32*s.u-32) (32*s.u-31) W (pairs s.middle) := by
  unfold Setup.rank
  rw [stage_late s 3 (by omega)]
  have : Setup.age s.u 3 = (32*s.u-32, 32*s.u-31) := by
    unfold Setup.age
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [this]

theorem state_three (s : Setup) :
    s.state 3 = clip s.late (rows s.q (2*s.u-2) (2*s.u-1) (s.state 2) (pairs s.middle)) := by
  show clip s.late (s.rank 2 (s.state 2)) = _
  rw [rank_two]

theorem state_four (s : Setup) :
    s.state 4 = clip s.late (rows s.q (32*s.u-32) (32*s.u-31) (s.state 3) (pairs s.middle)) := by
  show clip s.late (s.rank 3 (s.state 3)) = _
  rw [rank_three]

#print axioms rank_three
#print axioms state_four
end WarmCore.Intake.Light
