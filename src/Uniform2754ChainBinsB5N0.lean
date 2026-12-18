import Uniform2754ChainBinsAccept
import Uniform2754ChainBinsB5N0X0
import Uniform2754ChainBinsB5N0X1
import Uniform2754ChainBinsB5N0X2
import Uniform2754ChainBinsB5N0X3
import Uniform2754ChainBinsB5N0X4
import Uniform2754ChainBinsB5N0X5
import Uniform2754ChainBinsB5N0X6
import Uniform2754ChainBinsB5N0X7
import Uniform2754ChainBinsB5N0X8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem b5n0Pass : passes 5 0 := by
  change accept 5 0 (whole 16 8 0) = true
  rw [stackWhole]
  change accept 5 0 (stack 0 [band 16 8 0 0, band 16 8 0 1, band 16 8 0 2, band 16 8 0 3, band 16 8 0 4, band 16 8 0 5, band 16 8 0 6, band 16 8 0 7, band 16 8 0 8]) = true
  rw [b5n0x0Eq, b5n0x1Eq, b5n0x2Eq, b5n0x3Eq, b5n0x4Eq, b5n0x5Eq, b5n0x6Eq, b5n0x7Eq, b5n0x8Eq]
  decide +kernel
#print axioms b5n0Pass
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
