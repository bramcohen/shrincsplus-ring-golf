import Uniform2752S1bLoad30

/-! Load-group `q = 30` end-to-end probe (C5+.2 layout) for `HeavyInputs.firstRetained` and
`HeavyInputs.middleRetained` across all three widths `k : Fin 3`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q30
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem first_retained (k : Fin 3) :
    W k 30 * ((∑ j ∈ range 26, prob 30 (fun a r =>
      deepAt j k 30 a r ∧ MiddleBand.allowed (MiddleBand.physical k 30) a r)) +
        spillS (Event.width k) 30) ≤ firstPrice k 30 :=
  Load30.first_retained k

theorem middle_retained (k : Fin 3) :
    W k 30 * (∑ j ∈ Ico 26 36, prob 30 (fun a r =>
      deepAt j k 30 a r ∧ MiddleBand.allowed (MiddleBand.physical k 30) a r)) ≤
      midPrice k 30 :=
  Load30.middle_retained k

#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q30
