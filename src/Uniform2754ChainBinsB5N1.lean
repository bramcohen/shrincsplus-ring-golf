import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N1X0
import Uniform2754ChainBinsB5N1X1
import Uniform2754ChainBinsB5N1X2
import Uniform2754ChainBinsB5N1X3
import Uniform2754ChainBinsB5N1X4
import Uniform2754ChainBinsB5N1X5
import Uniform2754ChainBinsB5N1X6
import Uniform2754ChainBinsB5N1X7
import Uniform2754ChainBinsB5N1X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n1Pass : passes 5 1 := by
  change accept 5 1 (whole 16 8 1) = true
  rw [stackWhole]
  change accept 5 1 (stack 1 [band 16 8 1 0, band 16 8 1 1, band 16 8 1 2, band 16 8 1 3, band 16 8 1 4, band 16 8 1 5, band 16 8 1 6, band 16 8 1 7, band 16 8 1 8]) = true
  rw [b5n1x0Eq, b5n1x1Eq, b5n1x2Eq, b5n1x3Eq, b5n1x4Eq, b5n1x5Eq, b5n1x6Eq, b5n1x7Eq, b5n1x8Eq]
  decide +kernel
#print axioms b5n1Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
