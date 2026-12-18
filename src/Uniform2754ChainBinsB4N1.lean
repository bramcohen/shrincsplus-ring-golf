import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N1X0
import Uniform2754ChainBinsB4N1X1
import Uniform2754ChainBinsB4N1X2
import Uniform2754ChainBinsB4N1X3
import Uniform2754ChainBinsB4N1X4
import Uniform2754ChainBinsB4N1X5
import Uniform2754ChainBinsB4N1X6
import Uniform2754ChainBinsB4N1X7
import Uniform2754ChainBinsB4N1X8
import Uniform2754ChainBinsB4N1X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n1Pass : passes 4 1 := by
  change accept 4 1 (whole 16 2 1) = true
  rw [stackWhole]
  change accept 4 1 (stack 1 [band 16 2 1 0, band 16 2 1 1, band 16 2 1 2, band 16 2 1 3, band 16 2 1 4, band 16 2 1 5, band 16 2 1 6, band 16 2 1 7, band 16 2 1 8, band 16 2 1 9]) = true
  rw [b4n1x0Eq, b4n1x1Eq, b4n1x2Eq, b4n1x3Eq, b4n1x4Eq, b4n1x5Eq, b4n1x6Eq, b4n1x7Eq, b4n1x8Eq, b4n1x9Eq]
  decide +kernel
#print axioms b4n1Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
