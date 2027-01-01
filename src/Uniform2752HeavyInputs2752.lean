import Uniform2752FinalAssembly2752
import Uniform2752S1bAll
import HeavyFinalDate2752
import Uniform2752SweepRetained

/-!
# HeavyInputs Assembly (`3.1`–`3.4`)

Wires all four `LargePort.HeavyInputs` fields at their exact
`Uniform2752FinalAssembly2752.lean:36-47` types:
- `3.2 firstRetained`: `Uniform2752S1bAll.firstRetained_closed` (51 cells, closed)
- `3.3 middleRetained`: `Uniform2752S1bAll.middleRetained_closed` (51 cells, closed)
- `3.4 finalDate`: `HeavyFinalDate2752.finalDate_closed` (408 cells, closed)
- `3.1 sweepRetained`: `Uniform2752SweepRetained.sweepRetained_of_caps` (78 rows;
  directed 8-bracket arithmetic + 624 donor certs closed, physical cap `SweepCapAll`
  supplied by `Uniform2752SweepDonor`).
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

#print axioms heavyInputs_of_sweepCap
#print axioms hH1_of_sweepCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
