import Uniform2754LightFourthSlots

namespace WarmCore.Intake.Light.Stream
open Token

/-- UNTESTED. The fifth stage occupancy: the clipped ranked price of the fourth stage `fourthSlots`. -/
def fifthSlots (s : Setup) :=
  clip s.late (tenRank s 4 (fourthSlots s))

/-- UNTESTED. `fifthSlots` is the state of stage five, from `fourthSlots_eq`, `tenRank_eq` and `clip_tailPrice`. -/
theorem fifthSlots_eq (s : Setup) : fifthSlots s = s.state 5 := by
  unfold fifthSlots
  rw [fourthSlots_eq]
  exact (congrArg (clip s.late) (tenRank_eq s 3 (by decide))).trans (clip_tailPrice s 4)

#print axioms fifthSlots_eq
end WarmCore.Intake.Light.Stream
