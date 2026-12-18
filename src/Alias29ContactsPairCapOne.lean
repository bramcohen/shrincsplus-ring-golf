import Alias29ContactsPairCapQuote
import Alias29ContactsPairOne
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10800

namespace Capped
theorem singleChecked (k : Fin 3) : Checked k 1 false := by
  have t := exactProof (H:=Fin 1) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,?_⟩
  simp only [normalized,numerator,exactFee,singleExpected _ _ (by decide : 11-0≤11) false false _ (Or.inr rfl),
    mul_zero,sum_const_zero,zero_div]
  positivity
#print axioms singleChecked
end Capped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
