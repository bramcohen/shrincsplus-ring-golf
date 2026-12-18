import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N3X0
import Uniform2754ChainBinsB5N3X1
import Uniform2754ChainBinsB5N3X2
import Uniform2754ChainBinsB5N3X3
import Uniform2754ChainBinsB5N3X4
import Uniform2754ChainBinsB5N3X5
import Uniform2754ChainBinsB5N3X6
import Uniform2754ChainBinsB5N3X7
import Uniform2754ChainBinsB5N3X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n3Pass : passes 5 3 := by
  change accept 5 3 (whole 16 8 3) = true
  rw [stackWhole]
  change accept 5 3 (stack 3 [band 16 8 3 0, band 16 8 3 1, band 16 8 3 2, band 16 8 3 3, band 16 8 3 4, band 16 8 3 5, band 16 8 3 6, band 16 8 3 7, band 16 8 3 8]) = true
  rw [b5n3x0Eq, b5n3x1Eq, b5n3x2Eq, b5n3x3Eq, b5n3x4Eq, b5n3x5Eq, b5n3x6Eq, b5n3x7Eq, b5n3x8Eq]
  decide +kernel
#print axioms b5n3Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
