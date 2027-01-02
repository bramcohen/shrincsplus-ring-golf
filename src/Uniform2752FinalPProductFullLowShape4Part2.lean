import Uniform2752FinalPProductFullLowFast
import Uniform2752FinalPProductFullLowShape4Part0

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false

private theorem range4_16 : checkRowsRangeFast 12 kt4 col4 fullLow 4 16 13 = true := by
  decide +kernel

theorem valid4_16_29 : RowsValid 12 kt4 col4.2 fullLow 4 16 29 :=
  (checkRowsRangeFast_sound range4_16).2

end Uniform2754.ChainDetailed.Product
