import Uniform2754LightFirstLayers16
import Uniform2754ChainWarmProofTraceCube16B1

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. The ten layers of `first16` are the layers of the cube `WarmCore.Cube16B1.data`, by cases and definitional reduction of `put`. -/
theorem matchFirst16 (l : Nat) (hl : l < 10) : first16 l = WarmCore.Cube16B1.data l := by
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

#print axioms matchFirst16
end WarmCore.Intake.Light.Stream
