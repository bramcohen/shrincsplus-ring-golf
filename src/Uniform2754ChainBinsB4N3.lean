import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N3X0
import Uniform2754ChainBinsB4N3X1
import Uniform2754ChainBinsB4N3X2
import Uniform2754ChainBinsB4N3X3
import Uniform2754ChainBinsB4N3X4
import Uniform2754ChainBinsB4N3X5
import Uniform2754ChainBinsB4N3X6
import Uniform2754ChainBinsB4N3X7
import Uniform2754ChainBinsB4N3X8
import Uniform2754ChainBinsB4N3X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n3Pass : passes 4 3 := by
  change accept 4 3 (whole 16 2 3) = true
  rw [stackWhole]
  change accept 4 3 (stack 3 [band 16 2 3 0, band 16 2 3 1, band 16 2 3 2, band 16 2 3 3, band 16 2 3 4, band 16 2 3 5, band 16 2 3 6, band 16 2 3 7, band 16 2 3 8, band 16 2 3 9]) = true
  rw [b4n3x0Eq, b4n3x1Eq, b4n3x2Eq, b4n3x3Eq, b4n3x4Eq, b4n3x5Eq, b4n3x6Eq, b4n3x7Eq, b4n3x8Eq, b4n3x9Eq]
  decide +kernel
#print axioms b4n3Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
