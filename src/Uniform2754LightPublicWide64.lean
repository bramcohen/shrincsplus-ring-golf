import Uniform2754LightPublicLayers3264
import Uniform2754LightRange64Wide

/-! UNTESTED. The public width 64 first two tests for every load `20 <= t <= 28`: `range64w` with the public cubes
`Cube64B1.data` and `Cube16B7.data` through `public64_first` and `public16_middle_ten`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem public64_wide (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) :
    (⟨64,t,(pair64w t).1,(pair64w t).2,WarmCore.Cube64B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 0 = true ∧
      (⟨64,t,(pair64w t).1,(pair64w t).2,WarmCore.Cube64B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 1 = true :=
  range64w t h20 h28 (fun l h => (public64_first l h).symm) (fun l h => (public16_middle_ten l h).symm)

#print axioms public64_wide
end WarmCore.Intake.Light.Stream
