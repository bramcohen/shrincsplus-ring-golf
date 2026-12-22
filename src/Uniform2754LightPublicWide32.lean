import Uniform2754LightPublicLayers3264
import Uniform2754LightRange32Wide

/-! UNTESTED. The public width 32 first two tests for every load `20 <= t <= 28`: `range32w` with the public cubes
`Cube32B1.data` and `Cube16B7.data` through `public32_first` and `public16_middle_ten`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem public32_wide (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) :
    (⟨32,t,(pair32w t).1,(pair32w t).2,WarmCore.Cube32B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 0 = true ∧
      (⟨32,t,(pair32w t).1,(pair32w t).2,WarmCore.Cube32B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 1 = true :=
  range32w t h20 h28 (fun l h => (public32_first l h).symm) (fun l h => (public16_middle_ten l h).symm)

#print axioms public32_wide
end WarmCore.Intake.Light.Stream
