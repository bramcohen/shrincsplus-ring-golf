import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N4X0
import Uniform2754ChainBinsB4N4X1
import Uniform2754ChainBinsB4N4X2
import Uniform2754ChainBinsB4N4X3
import Uniform2754ChainBinsB4N4X4
import Uniform2754ChainBinsB4N4X5
import Uniform2754ChainBinsB4N4X6
import Uniform2754ChainBinsB4N4X7
import Uniform2754ChainBinsB4N4X8
import Uniform2754ChainBinsB4N4X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n4Pass : passes 4 4 := by
  change accept 4 4 (whole 16 2 4) = true
  rw [stackWhole]
  change accept 4 4 (stack 4 [band 16 2 4 0, band 16 2 4 1, band 16 2 4 2, band 16 2 4 3, band 16 2 4 4, band 16 2 4 5, band 16 2 4 6, band 16 2 4 7, band 16 2 4 8, band 16 2 4 9]) = true
  rw [b4n4x0Eq, b4n4x1Eq, b4n4x2Eq, b4n4x3Eq, b4n4x4Eq, b4n4x5Eq, b4n4x6Eq, b4n4x7Eq, b4n4x8Eq, b4n4x9Eq]
  decide +kernel
#print axioms b4n4Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
