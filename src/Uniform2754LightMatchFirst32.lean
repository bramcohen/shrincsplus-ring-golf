import Uniform2754LightFirstLayers32
import Uniform2754ChainWarmProofTraceCube32B1

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. The ten layers of `first32` are the layers of the cube `WarmCore.Cube32B1.data`, by cases and definitional reduction of `put`. -/
theorem matchFirst32 (l : Nat) (hl : l < 10) : first32 l = WarmCore.Cube32B1.data l := by
  match l, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | _+10, h => omega

#print axioms matchFirst32
end WarmCore.Intake.Light.Stream
