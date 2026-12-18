import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N6X0
import Uniform2754ChainBinsB4N6X1
import Uniform2754ChainBinsB4N6X2
import Uniform2754ChainBinsB4N6X3
import Uniform2754ChainBinsB4N6X4
import Uniform2754ChainBinsB4N6X5
import Uniform2754ChainBinsB4N6X6
import Uniform2754ChainBinsB4N6X7
import Uniform2754ChainBinsB4N6X8
import Uniform2754ChainBinsB4N6X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n6Pass : passes 4 6 := by
  change accept 4 6 (whole 16 2 6) = true
  rw [stackWhole]
  change accept 4 6 (stack 6 [band 16 2 6 0, band 16 2 6 1, band 16 2 6 2, band 16 2 6 3, band 16 2 6 4, band 16 2 6 5, band 16 2 6 6, band 16 2 6 7, band 16 2 6 8, band 16 2 6 9]) = true
  rw [b4n6x0Eq, b4n6x1Eq, b4n6x2Eq, b4n6x3Eq, b4n6x4Eq, b4n6x5Eq, b4n6x6Eq, b4n6x7Eq, b4n6x8Eq, b4n6x9Eq]
  decide +kernel
#print axioms b4n6Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
