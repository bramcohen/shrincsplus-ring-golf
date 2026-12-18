import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB4N0X0
import Uniform2754ChainBinsB4N0X1
import Uniform2754ChainBinsB4N0X2
import Uniform2754ChainBinsB4N0X3
import Uniform2754ChainBinsB4N0X4
import Uniform2754ChainBinsB4N0X5
import Uniform2754ChainBinsB4N0X6
import Uniform2754ChainBinsB4N0X7
import Uniform2754ChainBinsB4N0X8
import Uniform2754ChainBinsB4N0X9
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b4n0Pass : passes 4 0 := by
  change accept 4 0 (whole 16 2 0) = true
  rw [stackWhole]
  change accept 4 0 (stack 0 [band 16 2 0 0, band 16 2 0 1, band 16 2 0 2, band 16 2 0 3, band 16 2 0 4, band 16 2 0 5, band 16 2 0 6, band 16 2 0 7, band 16 2 0 8, band 16 2 0 9]) = true
  rw [b4n0x0Eq, b4n0x1Eq, b4n0x2Eq, b4n0x3Eq, b4n0x4Eq, b4n0x5Eq, b4n0x6Eq, b4n0x7Eq, b4n0x8Eq, b4n0x9Eq]
  decide +kernel
#print axioms b4n0Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
