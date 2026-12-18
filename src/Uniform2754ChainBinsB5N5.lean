import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N5X0
import Uniform2754ChainBinsB5N5X1
import Uniform2754ChainBinsB5N5X2
import Uniform2754ChainBinsB5N5X3
import Uniform2754ChainBinsB5N5X4
import Uniform2754ChainBinsB5N5X5
import Uniform2754ChainBinsB5N5X6
import Uniform2754ChainBinsB5N5X7
import Uniform2754ChainBinsB5N5X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n5Pass : passes 5 5 := by
  change accept 5 5 (whole 16 8 5) = true
  rw [stackWhole]
  change accept 5 5 (stack 5 [band 16 8 5 0, band 16 8 5 1, band 16 8 5 2, band 16 8 5 3, band 16 8 5 4, band 16 8 5 5, band 16 8 5 6, band 16 8 5 7, band 16 8 5 8]) = true
  rw [b5n5x0Eq, b5n5x1Eq, b5n5x2Eq, b5n5x3Eq, b5n5x4Eq, b5n5x5Eq, b5n5x6Eq, b5n5x7Eq, b5n5x8Eq]
  decide +kernel
#print axioms b5n5Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
