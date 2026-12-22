import Uniform2754LightSampleFlag

/-! UNTESTED. The stage one entries vanish where the `G` slot is one. A term of `entries` reads the sample at slot `G + hh`
unless `1 < G + hh`; for `G = 1` the first case is the sample at slot one, zero by `fastSample_flag_one`, and the second is
cut by the guard. This is the flag analogue of `entries_skip`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem entries_flag_one (s : Setup) (a b l i g F n t : Nat) :
    entries (fastSample s a b) l i g F 1 n t = 0 := by
  unfold entries
  apply Flow.accumulate_eq_zero_of
  intro hh
  unfold feed
  by_cases hc : 1 < 1 + hh
  · rw [if_pos hc]
  · rw [if_neg hc]
    have e : 1 + hh = 1 := by omega
    rw [e, fastSample_flag_one s a b (l-n) i (g+t) F (n-t), Nat.mul_zero]

#print axioms entries_flag_one
end WarmCore.Intake.Light.Stream
