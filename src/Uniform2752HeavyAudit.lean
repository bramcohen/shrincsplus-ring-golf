import Uniform2752FinalAssembly2752
import Uniform2752S1bAll
import HeavyFinalDate2752

/-! Audit check: the three closed heavy theorems fill the exact
`HeavyInputs` fields of the final assembly. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
set_option autoImplicit false

theorem auditHeavyFields (g : HeavyInputs) : HeavyInputs :=
  { g with
    firstRetained := firstRetained_closed
    middleRetained := middleRetained_closed
    finalDate := finalDate_closed }

#print axioms auditHeavyFields
#print axioms firstRetained_closed
#print axioms middleRetained_closed
#print axioms finalDate_closed
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
