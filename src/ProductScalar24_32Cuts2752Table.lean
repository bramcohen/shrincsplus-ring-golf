import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell24_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `24_32`. -/
abbrev valT_24_32 : ℕ → ℕ → ℕ := Cell24_32.valT_24_32

theorem seed_ok_24_32 :
    ((List.range (24 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (24 - k')) (valT_24_32 11 k')) = true := by
  decide +kernel

#print axioms seed_ok_24_32
end Uniform2754.ChainDetailed.Product
