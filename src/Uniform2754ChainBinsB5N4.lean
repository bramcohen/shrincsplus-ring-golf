import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N4X0
import Uniform2754ChainBinsB5N4X1
import Uniform2754ChainBinsB5N4X2
import Uniform2754ChainBinsB5N4X3
import Uniform2754ChainBinsB5N4X4
import Uniform2754ChainBinsB5N4X5
import Uniform2754ChainBinsB5N4X6
import Uniform2754ChainBinsB5N4X7
import Uniform2754ChainBinsB5N4X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n4Pass : passes 5 4 := by
  change accept 5 4 (whole 16 8 4) = true
  rw [stackWhole]
  change accept 5 4 (stack 4 [band 16 8 4 0, band 16 8 4 1, band 16 8 4 2, band 16 8 4 3, band 16 8 4 4, band 16 8 4 5, band 16 8 4 6, band 16 8 4 7, band 16 8 4 8]) = true
  rw [b5n4x0Eq, b5n4x1Eq, b5n4x2Eq, b5n4x3Eq, b5n4x4Eq, b5n4x5Eq, b5n4x6Eq, b5n4x7Eq, b5n4x8Eq]
  decide +kernel
#print axioms b5n4Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
