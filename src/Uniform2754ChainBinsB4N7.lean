import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N7X0
import Uniform2754ChainBinsB4N7X1
import Uniform2754ChainBinsB4N7X2
import Uniform2754ChainBinsB4N7X3
import Uniform2754ChainBinsB4N7X4
import Uniform2754ChainBinsB4N7X5
import Uniform2754ChainBinsB4N7X6
import Uniform2754ChainBinsB4N7X7
import Uniform2754ChainBinsB4N7X8
import Uniform2754ChainBinsB4N7X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n7Pass : passes 4 7 := by
  change accept 4 7 (whole 16 2 7) = true
  rw [stackWhole]
  change accept 4 7 (stack 7 [band 16 2 7 0, band 16 2 7 1, band 16 2 7 2, band 16 2 7 3, band 16 2 7 4, band 16 2 7 5, band 16 2 7 6, band 16 2 7 7, band 16 2 7 8, band 16 2 7 9]) = true
  rw [b4n7x0Eq, b4n7x1Eq, b4n7x2Eq, b4n7x3Eq, b4n7x4Eq, b4n7x5Eq, b4n7x6Eq, b4n7x7Eq, b4n7x8Eq, b4n7x9Eq]
  decide +kernel
#print axioms b4n7Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
