import Uniform2754TransportBottomSelectors
import Uniform2754TransportEnvironment
import Uniform2754CallsUpper
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 550
abbrev Upper := Wire.Place → Wire.Channel → Wire.Label → Wire.Label → Answer
def upperCell (p : Wire.Place) (ch : Wire.Channel) (x y : Wire.Label) : Cell :=
 ⟨Wire.upper p ch x y,Wire.upper_bound p ch x y⟩
theorem upper_outside (p ch x y) : ¬LocalKey (upperCell p ch x y) := by
 rintro (⟨s,e⟩|⟨s,e⟩)
 · exact Wire.upper_ring p ch x y s e.symm
 · exact Wire.upper_root p ch x y s e.symm
def upperAnswers (T : Table) : Upper := fun p ch x y => T (upperCell p ch x y)
theorem known_upper : Known upperAnswers := by
 intro T U h
 funext p ch x y
 exact h _ (upper_outside p ch x y)
abbrev EnvironmentData := Preparation × Upper × (Keys separateClass → Answer)
def preassigned (T : Table) : EnvironmentData := (prepared T,upperAnswers T,env separateClass T)
theorem known_data : Known preassigned :=
 fun T U h => Prod.ext (outside_prepared T U h) (Prod.ext (known_upper T U h) (broad_env T U h))
theorem known_use {B : Type} (f : EnvironmentData → B) : Known (f ∘ preassigned) :=
 fun T U h => congrArg f (known_data T U h)
#print axioms known_data
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
