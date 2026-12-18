import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N2X0
import Uniform2754ChainBinsB4N2X1
import Uniform2754ChainBinsB4N2X2
import Uniform2754ChainBinsB4N2X3
import Uniform2754ChainBinsB4N2X4
import Uniform2754ChainBinsB4N2X5
import Uniform2754ChainBinsB4N2X6
import Uniform2754ChainBinsB4N2X7
import Uniform2754ChainBinsB4N2X8
import Uniform2754ChainBinsB4N2X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n2Pass : passes 4 2 := by
  change accept 4 2 (whole 16 2 2) = true
  rw [stackWhole]
  change accept 4 2 (stack 2 [band 16 2 2 0, band 16 2 2 1, band 16 2 2 2, band 16 2 2 3, band 16 2 2 4, band 16 2 2 5, band 16 2 2 6, band 16 2 2 7, band 16 2 2 8, band 16 2 2 9]) = true
  rw [b4n2x0Eq, b4n2x1Eq, b4n2x2Eq, b4n2x3Eq, b4n2x4Eq, b4n2x5Eq, b4n2x6Eq, b4n2x7Eq, b4n2x8Eq, b4n2x9Eq]
  decide +kernel
#print axioms b4n2Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
