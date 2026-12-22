import Uniform2754LightFourthEdge20
import Uniform2754LightFifthEdge20
import Uniform2754LightTail45Reduce

/-! UNTESTED. The proved boundary column `l = 9`, `i = 9`, `g < 3` excluded from the stage four and five positive layer premises at load 20: with
`l + i + g <= 20` the only cells of that column are exactly `g < 3`, so the rest of the layers one through nine keeps the bound `l + i + g <= 20`
and omits that column. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. The premise of the layers one through nine with the boundary column `l = 9`, `i = 9` excluded. -/
def LayerPremise (j : Nat) (W : Occupancy) : Prop :=
  ∀ l, 1 ≤ l → l < 10 → ∀ i g, i < 10 → g < 10 → l + i + g ≤ smallSetup20.q → ¬ (l = 9 ∧ i = 9) →
    ageDot smallSetup20 j W l i g = true

/-- UNTESTED. A layer premise with the boundary column excluded gives the clipped layers, given the boundary column cells `g < 3`. -/
theorem rest_of_layerPremise (j : Nat) (W : Occupancy) (hq : smallSetup20.q = 20)
    (hp : LayerPremise j W) (edge : ∀ g, g < 3 → ageDot smallSetup20 j W 9 9 g = true) :
    ∀ l, 1 ≤ l → l < 10 → ClippedRow smallSetup20 j W l := by
  intro l hl1 hl10 i g hi hg hb
  by_cases hex : l = 9 ∧ i = 9
  · obtain ⟨h9, h9'⟩ := hex
    subst h9; subst h9'
    exact edge g (by omega)
  · exact hp l hl1 hl10 i g hi hg hb hex

/-- UNTESTED. `squareTail20_of_rest` from the two boundary-excluded layer premises. -/
theorem squareTail20_of_layers (hq : smallSetup20.q = 20)
    (p4 : LayerPremise 4 (fourthSlots smallSetup20)) (p5 : LayerPremise 5 (fifthSlots smallSetup20)) :
    squareTail smallSetup20 5 0 (smallSetup20.state 1) = true :=
  squareTail20_of_rest (rest_of_layerPremise 4 _ hq p4 fourthEdge20) (rest_of_layerPremise 5 _ hq p5 fifthEdge20)

#print axioms rest_of_layerPremise
#print axioms squareTail20_of_layers
end Uniform2754.LightNumericBill
