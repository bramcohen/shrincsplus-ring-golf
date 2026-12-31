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
def upperAnswers (T : Table) : Upper := fun p ch x y => T (upperCell p ch x y)
abbrev EnvironmentData := Preparation × Upper × (Keys separateClass → Answer)
def preassigned (T : Table) : EnvironmentData := (prepared T,upperAnswers T,env separateClass T)
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
