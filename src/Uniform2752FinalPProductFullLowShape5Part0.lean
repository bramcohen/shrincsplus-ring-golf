import Uniform2752FinalPProductFullLowFast

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false

/-- Collapsed `(ok, IntTree)` pair for `Dense.S5.data` at shape `5`. -/
def col5 : Bool × IntTree :=
  collapsePlane 11 kt5 (planeSide 5) Uniform2754.Small.Packed.Dense.S5.data

theorem wf5_ok : KeyTree.wf 11 kt5 = true := by decide +kernel

private theorem range5_0 : checkRowsRangeFast 11 kt5 col5 fullLow 5 0 7 = true := by
  decide +kernel

theorem col5_ok : col5.1 = true := (checkRowsRangeFast_sound range5_0).1

theorem valid5_0_7 : RowsValid 11 kt5 col5.2 fullLow 5 0 7 :=
  (checkRowsRangeFast_sound range5_0).2

end Uniform2754.ChainDetailed.Product
