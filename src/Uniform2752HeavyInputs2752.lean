import Uniform2752FinalAssembly2752
import Uniform2752S1bAll
import HeavyFinalDate2752
import Uniform2752SweepRetained
import Uniform2752SweepDonor

/-!
# HeavyInputs Assembly (`3.1`–`3.4`, unconditionally closed)

Wires all four `LargePort.HeavyInputs` fields at their exact
`Uniform2752FinalAssembly2752.lean:36-47` types:
- `3.1 sweepRetained`: `Uniform2752SweepRetained.sweepRetained_of_caps Uniform2752SweepDonor.sweepCapAll_closed` (78 rows, closed)
- `3.2 firstRetained`: `Uniform2752S1bAll.firstRetained_closed` (51 cells, closed)
- `3.3 middleRetained`: `Uniform2752S1bAll.middleRetained_closed` (51 cells, closed)
- `3.4 finalDate`: `HeavyFinalDate2752.finalDate_closed` (408 cells, closed)
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem heavyInputs_of_sweepCap (hcap : SweepCapAll) : HeavyInputs where
  sweepRetained := sweepRetained_of_caps hcap
  firstRetained := firstRetained_closed
  middleRetained := middleRetained_closed
  finalDate := finalDate_closed

theorem hH1_of_sweepCap (hcap : SweepCapAll) : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  (heavyInputs_of_sweepCap hcap).hH1

theorem heavyInputs_closed : HeavyInputs :=
  heavyInputs_of_sweepCap SweepDonor.sweepCapAll_closed

theorem hH1_closed : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  heavyInputs_closed.hH1

#print axioms heavyInputs_of_sweepCap
#print axioms hH1_of_sweepCap
#print axioms heavyInputs_closed
#print axioms hH1_closed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
