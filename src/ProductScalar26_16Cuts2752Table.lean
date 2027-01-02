import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell26_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `26_16`. -/
abbrev valT_26_16 : ℕ → ℕ → ℕ := Cell26_16.valT_26_16

theorem seed_ok_26_16 :
    ((List.range (26 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (26 - k')) (valT_26_16 11 k')) = true := by
  decide +kernel

#print axioms seed_ok_26_16
end Uniform2754.ChainDetailed.Product
