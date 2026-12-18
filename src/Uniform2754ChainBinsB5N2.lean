import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N2X0
import Uniform2754ChainBinsB5N2X1
import Uniform2754ChainBinsB5N2X2
import Uniform2754ChainBinsB5N2X3
import Uniform2754ChainBinsB5N2X4
import Uniform2754ChainBinsB5N2X5
import Uniform2754ChainBinsB5N2X6
import Uniform2754ChainBinsB5N2X7
import Uniform2754ChainBinsB5N2X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n2Pass : passes 5 2 := by
  change accept 5 2 (whole 16 8 2) = true
  rw [stackWhole]
  change accept 5 2 (stack 2 [band 16 8 2 0, band 16 8 2 1, band 16 8 2 2, band 16 8 2 3, band 16 8 2 4, band 16 8 2 5, band 16 8 2 6, band 16 8 2 7, band 16 8 2 8]) = true
  rw [b5n2x0Eq, b5n2x1Eq, b5n2x2Eq, b5n2x3Eq, b5n2x4Eq, b5n2x5Eq, b5n2x6Eq, b5n2x7Eq, b5n2x8Eq]
  decide +kernel
#print axioms b5n2Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
