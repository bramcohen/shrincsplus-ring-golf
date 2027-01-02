import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell25_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `25_32`. -/
abbrev valT_25_32 : ℕ → ℕ → ℕ := Cell25_32.valT_25_32

theorem seed_ok_25_32 :
    ((List.range (25 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (25 - k')) (valT_25_32 11 k')) = true := by
  decide +kernel

#print axioms seed_ok_25_32
end Uniform2754.ChainDetailed.Product
