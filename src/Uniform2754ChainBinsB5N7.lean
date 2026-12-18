import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N7X0
import Uniform2754ChainBinsB5N7X1
import Uniform2754ChainBinsB5N7X2
import Uniform2754ChainBinsB5N7X3
import Uniform2754ChainBinsB5N7X4
import Uniform2754ChainBinsB5N7X5
import Uniform2754ChainBinsB5N7X6
import Uniform2754ChainBinsB5N7X7
import Uniform2754ChainBinsB5N7X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n7Pass : passes 5 7 := by
  change accept 5 7 (whole 16 8 7) = true
  rw [stackWhole]
  change accept 5 7 (stack 7 [band 16 8 7 0, band 16 8 7 1, band 16 8 7 2, band 16 8 7 3, band 16 8 7 4, band 16 8 7 5, band 16 8 7 6, band 16 8 7 7, band 16 8 7 8]) = true
  rw [b5n7x0Eq, b5n7x1Eq, b5n7x2Eq, b5n7x3Eq, b5n7x4Eq, b5n7x5Eq, b5n7x6Eq, b5n7x7Eq, b5n7x8Eq]
  decide +kernel
#print axioms b5n7Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
