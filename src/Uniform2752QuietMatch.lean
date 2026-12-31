import Uniform2752QuietTwoBand
import Uniform2752QuietLoopList
namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem two_pow_le_iff (t : ℕ) : 2 ^ t ≤ 1024 ↔ t ≤ 10 := by
 have h : (1024 : ℕ) = 2 ^ 10 := by norm_num
 rw [h]
 exact Nat.pow_le_pow_iff_right (by decide)
end Uniform2754.ChainDetailed.Product.DarkSurvival44
