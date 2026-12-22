import Uniform2754LightThirdZero
import Uniform2754LightAgeRank

namespace WarmCore.Intake.Light.Stream
open Token

/-- UNTESTED. The fourth stage occupancy: the clipped ranked price of the third stage `thirdZero`. -/
def fourthSlots (s : Setup) :=
  clip s.late (tenRank s 3 (thirdZero s))

/-- UNTESTED. `fourthSlots` is the state of stage four, from `thirdZero_eq`, `thirdSlots_eq`, `tenRank_eq` and `clip_tailPrice`. -/
theorem fourthSlots_eq (s : Setup) : fourthSlots s = s.state 4 := by
  unfold fourthSlots
  rw [thirdZero_eq, thirdSlots_eq]
  exact (congrArg (clip s.late) (tenRank_eq s 2 (by decide))).trans (clip_tailPrice s 3)

#print axioms fourthSlots_eq
end WarmCore.Intake.Light.Stream
