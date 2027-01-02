import Uniform2752FinalPProductFullLowFast

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false

/-- Collapsed `(ok, IntTree)` pair for `Dense.S4.data` at shape `4`. -/
def col4 : Bool × IntTree :=
  collapsePlane 12 kt4 (planeSide 4) Uniform2754.Small.Packed.Dense.S4.data

theorem wf4_ok : KeyTree.wf 12 kt4 = true := by decide +kernel

private theorem range4_0 : checkRowsRangeFast 12 kt4 col4 fullLow 4 0 7 = true := by
  decide +kernel

theorem col4_ok : col4.1 = true := (checkRowsRangeFast_sound range4_0).1

theorem valid4_0_7 : RowsValid 12 kt4 col4.2 fullLow 4 0 7 :=
  (checkRowsRangeFast_sound range4_0).2

end Uniform2754.ChainDetailed.Product
