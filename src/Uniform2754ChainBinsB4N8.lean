import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N8X0
import Uniform2754ChainBinsB4N8X1
import Uniform2754ChainBinsB4N8X2
import Uniform2754ChainBinsB4N8X3
import Uniform2754ChainBinsB4N8X4
import Uniform2754ChainBinsB4N8X5
import Uniform2754ChainBinsB4N8X6
import Uniform2754ChainBinsB4N8X7
import Uniform2754ChainBinsB4N8X8
import Uniform2754ChainBinsB4N8X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n8Pass : passes 4 8 := by
  change accept 4 8 (whole 16 2 8) = true
  rw [stackWhole]
  change accept 4 8 (stack 8 [band 16 2 8 0, band 16 2 8 1, band 16 2 8 2, band 16 2 8 3, band 16 2 8 4, band 16 2 8 5, band 16 2 8 6, band 16 2 8 7, band 16 2 8 8, band 16 2 8 9]) = true
  rw [b4n8x0Eq, b4n8x1Eq, b4n8x2Eq, b4n8x3Eq, b4n8x4Eq, b4n8x5Eq, b4n8x6Eq, b4n8x7Eq, b4n8x8Eq, b4n8x9Eq]
  decide +kernel
#print axioms b4n8Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
