import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N5X0
import Uniform2754ChainBinsB4N5X1
import Uniform2754ChainBinsB4N5X2
import Uniform2754ChainBinsB4N5X3
import Uniform2754ChainBinsB4N5X4
import Uniform2754ChainBinsB4N5X5
import Uniform2754ChainBinsB4N5X6
import Uniform2754ChainBinsB4N5X7
import Uniform2754ChainBinsB4N5X8
import Uniform2754ChainBinsB4N5X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n5Pass : passes 4 5 := by
  change accept 4 5 (whole 16 2 5) = true
  rw [stackWhole]
  change accept 4 5 (stack 5 [band 16 2 5 0, band 16 2 5 1, band 16 2 5 2, band 16 2 5 3, band 16 2 5 4, band 16 2 5 5, band 16 2 5 6, band 16 2 5 7, band 16 2 5 8, band 16 2 5 9]) = true
  rw [b4n5x0Eq, b4n5x1Eq, b4n5x2Eq, b4n5x3Eq, b4n5x4Eq, b4n5x5Eq, b4n5x6Eq, b4n5x7Eq, b4n5x8Eq, b4n5x9Eq]
  decide +kernel
#print axioms b4n5Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
