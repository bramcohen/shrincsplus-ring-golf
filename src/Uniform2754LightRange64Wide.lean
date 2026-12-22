import Uniform2754LightRange32Wide
import Uniform2754LightRootSmall2264
import Uniform2754LightRootSmall2364
import Uniform2754LightRootSmall2464
import Uniform2754LightRootSmall2564
import Uniform2754LightRootSmall2664
import Uniform2754LightRootSmall2764
import Uniform2754LightRootSmall2864
import Uniform2754LightZeroRun2264
import Uniform2754LightDotRun2364
import Uniform2754LightDotRun2464
import Uniform2754LightDotRun2564
import Uniform2754LightDotRun2664
import Uniform2754LightDotRun2764
import Uniform2754LightDotRun2864

/-! UNTESTED. The width 64 first two tests for every load `20 <= t <= 28` as one range theorem, extending `range64` (loads
twenty and twenty-one): `pair64w t` is the public cut pair table, and any setup with these cuts whose cubes agree with
`first64` and `middle16` below layer ten passes test zero (the root check) and test one (the first successor). Load twenty-two
uses the age-evaluating successor check, loads twenty-three to twenty-eight the dot-cell checks. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def pair64w : Nat → Nat × Nat
  | 20 => pair64 20
  | 21 => pair64 21
  | 22 => firstPair22W64
  | 23 => firstPair23W64
  | 24 => firstPair24W64
  | 25 => firstPair25W64
  | 26 => firstPair26W64
  | 27 => firstPair27W64
  | 28 => firstPair28W64
  | _ => (0, 0)

theorem range64w (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨64,t,(pair64w t).1,(pair64w t).2,A,B⟩ : Setup).test 0 = true ∧
      (⟨64,t,(pair64w t).1,(pair64w t).2,A,B⟩ : Setup).test 1 = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact range64 20 (by omega) (by omega) a b
  · exact range64 21 (by omega) (by omega) a b
  · exact layers_pair_wide a b rootClosed_smallSetup22W64 smallSetup22W64_one
  · exact layers_pair_wide a b rootClosed_smallSetup23W64 smallSetup23W64_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup24W64 smallSetup24W64_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup25W64 smallSetup25W64_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup26W64 smallSetup26W64_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup27W64 smallSetup27W64_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup28W64 smallSetup28W64_one_dot

#print axioms range64w
end WarmCore.Intake.Light.Stream
