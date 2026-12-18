import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N8X0
import Uniform2754ChainBinsB5N8X1
import Uniform2754ChainBinsB5N8X2
import Uniform2754ChainBinsB5N8X3
import Uniform2754ChainBinsB5N8X4
import Uniform2754ChainBinsB5N8X5
import Uniform2754ChainBinsB5N8X6
import Uniform2754ChainBinsB5N8X7
import Uniform2754ChainBinsB5N8X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n8Pass : passes 5 8 := by
  change accept 5 8 (whole 16 8 8) = true
  rw [stackWhole]
  change accept 5 8 (stack 8 [band 16 8 8 0, band 16 8 8 1, band 16 8 8 2, band 16 8 8 3, band 16 8 8 4, band 16 8 8 5, band 16 8 8 6, band 16 8 8 7, band 16 8 8 8]) = true
  rw [b5n8x0Eq, b5n8x1Eq, b5n8x2Eq, b5n8x3Eq, b5n8x4Eq, b5n8x5Eq, b5n8x6Eq, b5n8x7Eq, b5n8x8Eq]
  decide +kernel
#print axioms b5n8Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
