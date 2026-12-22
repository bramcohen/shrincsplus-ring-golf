import Uniform2754LightFirstLayers16
import Uniform2754ChainWarmProofTraceCube16B7

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. The ten layers of `middle16` are the layers of the cube `WarmCore.Cube16B7.data`, by cases and definitional reduction of `put`. -/
theorem matchMiddle16 (l : Nat) (hl : l < 10) : middle16 l = WarmCore.Cube16B7.data l := by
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

#print axioms matchMiddle16
end WarmCore.Intake.Light.Stream
