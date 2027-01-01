import Uniform2752LateProductFastDPCore

/-! Single-declaration backward-DP certificate across all 132 `(n, u, c)` triples
(`buildRates04` bound once in `checkAllTriples132`, `0 B` `Uniform2754LateProductCosts`). -/
namespace Uniform2754.LateProduct.FastDP

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem fastDP_132_ok : checkAllTriples132 = true := by
  decide +kernel

#print axioms fastDP_132_ok

end Uniform2754.LateProduct.FastDP
