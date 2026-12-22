import Uniform2754LightRootRank

/-! UNTESTED. Stage one is supported on `c = C = 0`. `s.state 1` is `clip` of the rank of the root, `clip` reads the rank at
row `k+i <= 9` with the position `g'` equal to `g` and the occupancy age slots `c` and `C` in the third and fifth places, and
`rank_root_off` makes that rank zero when `c != 0` or `C != 0` (then the packed digit and the cut both give `0`). So
`state_one_off` removes the inner age fold over `c, C` for stage one. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

theorem state_one_off (s : Setup) (k i g c F G C : Nat) (h : c ≠ 0 ∨ C ≠ 0) :
    s.state 1 k i g c F G C = 0 := by
  show clip s.late (s.rank 0 (s.state 0)) k i g c F G C = 0
  unfold clip
  by_cases hk : k + i > 9
  · rw [if_pos hk]
  · rw [if_neg hk]
    unfold Flow.trim WarmCore.Intake.read
    rw [rank_root_off s (k+i) g c G C (by omega) h]
    simp [Bits.part]

#print axioms state_one_off
end WarmCore.Intake.Light
