import Uniform2752FinalPProductFullLowFast
import Uniform2752FinalPProductFullLowShape5Part0

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false

private theorem range5_16 : checkRowsRangeFast 11 kt5 col5 fullLow 5 16 13 = true := by
  decide +kernel

theorem valid5_16_29 : RowsValid 11 kt5 col5.2 fullLow 5 16 29 :=
  (checkRowsRangeFast_sound range5_16).2

end Uniform2754.ChainDetailed.Product
