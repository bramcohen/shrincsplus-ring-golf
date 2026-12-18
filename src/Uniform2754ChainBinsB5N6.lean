import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N6X0
import Uniform2754ChainBinsB5N6X1
import Uniform2754ChainBinsB5N6X2
import Uniform2754ChainBinsB5N6X3
import Uniform2754ChainBinsB5N6X4
import Uniform2754ChainBinsB5N6X5
import Uniform2754ChainBinsB5N6X6
import Uniform2754ChainBinsB5N6X7
import Uniform2754ChainBinsB5N6X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n6Pass : passes 5 6 := by
  change accept 5 6 (whole 16 8 6) = true
  rw [stackWhole]
  change accept 5 6 (stack 6 [band 16 8 6 0, band 16 8 6 1, band 16 8 6 2, band 16 8 6 3, band 16 8 6 4, band 16 8 6 5, band 16 8 6 6, band 16 8 6 7, band 16 8 6 8]) = true
  rw [b5n6x0Eq, b5n6x1Eq, b5n6x2Eq, b5n6x3Eq, b5n6x4Eq, b5n6x5Eq, b5n6x6Eq, b5n6x7Eq, b5n6x8Eq]
  decide +kernel
#print axioms b5n6Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
