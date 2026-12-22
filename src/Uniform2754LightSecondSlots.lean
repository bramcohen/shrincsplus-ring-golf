import Uniform2754LightSlotReads
import Uniform2754LightStageTwoFast

namespace WarmCore.Intake.Light.Stream
open Token

def secondSlots (s : Setup) : Occupancy :=
  let ab := Setup.age s.u 1
  clip s.late (Flow.memo fun l i g F G =>
    Packet.fee l (skipDot (bankSample s (rootSlots s) ab.1 ab.2) l i g F G
      (pairs (s.stage 1) l)))

theorem secondSlots_eq (s : Setup) : secondSlots s = s.state 2 := by
  simp only [secondSlots, Flow.memo_eq, rootSlots_eq, state_two_fast]
  rfl

theorem secondSlots_test (s : Setup)
    (h : squareSkipN s 2 (secondSlots s) = true) : s.test 2 = true :=
  squareSkipN_test s 1 (by rw [secondSlots_eq] at h; exact h)

#print axioms secondSlots_test
end WarmCore.Intake.Light.Stream
