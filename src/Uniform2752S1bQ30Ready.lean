import Uniform2752S1bK0Q30Tables
import Uniform2752S1bK1Q30Tables
import Uniform2752S1bK2Q30Tables

/-! Load-group `q = 30` end-to-end probe for `HeavyInputs.firstRetained` and
`HeavyInputs.middleRetained` across all three widths `k : Fin 3`, at their exact
`FinalAssembly2752.lean:39,43` types. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q30
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem first_retained (k : Fin 3) :
    W k 30 * ((∑ j ∈ range 26, prob 30 (fun a r =>
      deepAt j k 30 a r ∧ MiddleBand.allowed (MiddleBand.physical k 30) a r)) +
        spillS (Event.width k) 30) ≤ firstPrice k 30 := by
  fin_cases k
  · exact K0Q30.first_retained
  · exact K1Q30.first_retained
  · exact K2Q30.first_retained

theorem middle_retained (k : Fin 3) :
    W k 30 * (∑ j ∈ Ico 26 36, prob 30 (fun a r =>
      deepAt j k 30 a r ∧ MiddleBand.allowed (MiddleBand.physical k 30) a r)) ≤
      midPrice k 30 := by
  fin_cases k
  · exact K0Q30.middle_retained
  · exact K1Q30.middle_retained
  · exact K2Q30.middle_retained

#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q30
