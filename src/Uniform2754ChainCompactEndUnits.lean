import Uniform2754ChainCompactEndGrid
import Uniform2754ChainCompactEndState
import Uniform2754ChainCompactMixRoute
import Uniform2754ChainCompactMixQuote
import Uniform2754SmallPotential
namespace Uniform2754.ChainCompact.End
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 100000
theorem blend_div (m w : ℕ) (a b c : ℚ) :
  blend m w a b / c = blend m w (a/c) (b/c) := by
 unfold blend
 split
 · rfl
 · ring
end Uniform2754.ChainCompact.End
