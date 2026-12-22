import Uniform2754LightRange3264
import Uniform2754LightRootSmall2232
import Uniform2754LightRootSmall2332
import Uniform2754LightRootSmall2432
import Uniform2754LightRootSmall2532
import Uniform2754LightRootSmall2632
import Uniform2754LightRootSmall2732
import Uniform2754LightRootSmall2832
import Uniform2754LightZeroRun2232
import Uniform2754LightDotRun2332
import Uniform2754LightDotRun2432
import Uniform2754LightDotRun2532
import Uniform2754LightDotRun2632
import Uniform2754LightDotRun2732
import Uniform2754LightDotRun2832

/-! UNTESTED. The width 32 first two tests for every load `20 <= t <= 28` as one range theorem, extending `range32` (loads
twenty and twenty-one): `pair32w t` is the public cut pair table, and any setup with these cuts whose cubes agree with
`first32` and `middle16` below layer ten passes test zero (the root check) and test one (the first successor). Load twenty-two
uses the age-evaluating successor check, loads twenty-three to twenty-eight the dot-cell checks. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem layers_pair_wide {u q e t : Nat} {A B X Y : Cube} (a : ∀ l, l < 10 → X l = A l) (b : ∀ l, l < 10 → Y l = B l)
    (hr : rootClosed ⟨u,q,e,t,X,Y⟩ = true) (h1 : (⟨u,q,e,t,X,Y⟩ : Setup).test 1 = true) :
    (⟨u,q,e,t,A,B⟩ : Setup).test 0 = true ∧ (⟨u,q,e,t,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ hr), (test_layers a b 1).symm.trans h1⟩

def pair32w : Nat → Nat × Nat
  | 20 => pair32 20
  | 21 => pair32 21
  | 22 => firstPair22W32
  | 23 => firstPair23W32
  | 24 => firstPair24W32
  | 25 => firstPair25W32
  | 26 => firstPair26W32
  | 27 => firstPair27W32
  | 28 => firstPair28W32
  | _ => (0, 0)

theorem range32w (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨32,t,(pair32w t).1,(pair32w t).2,A,B⟩ : Setup).test 0 = true ∧
      (⟨32,t,(pair32w t).1,(pair32w t).2,A,B⟩ : Setup).test 1 = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact range32 20 (by omega) (by omega) a b
  · exact range32 21 (by omega) (by omega) a b
  · exact layers_pair_wide a b rootClosed_smallSetup22W32 smallSetup22W32_one
  · exact layers_pair_wide a b rootClosed_smallSetup23W32 smallSetup23W32_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup24W32 smallSetup24W32_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup25W32 smallSetup25W32_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup26W32 smallSetup26W32_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup27W32 smallSetup27W32_one_dot
  · exact layers_pair_wide a b rootClosed_smallSetup28W32 smallSetup28W32_one_dot

#print axioms range32w
end WarmCore.Intake.Light.Stream
