import Top2752ScanLoopW

namespace Alias29.U2752.Top.Mem
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

/-- The completion allowance with child capacities `L` and `R`. -/
def completeSteps (P : Nat) : Nat :=
  let X := capacity (2 * P) + capacity (2 * P + 1)
  (2 * (capAt P + X) + 3) * (100 + 8 * X + 7 * capAt P)

end Alias29.U2752.Top.Mem
