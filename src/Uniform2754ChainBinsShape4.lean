import Uniform2754ChainBinsB4N0
import Uniform2754ChainBinsB4N1
import Uniform2754ChainBinsB4N2
import Uniform2754ChainBinsB4N3
import Uniform2754ChainBinsB4N4
import Uniform2754ChainBinsB4N5
import Uniform2754ChainBinsB4N6
import Uniform2754ChainBinsB4N7
import Uniform2754ChainBinsB4N8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem shape4 : Uniform2754.Small.Digits.RowShape 4 := by
  apply rowShape
  intro n hn
  interval_cases n
  · exact b4n0Pass
  · exact b4n1Pass
  · exact b4n2Pass
  · exact b4n3Pass
  · exact b4n4Pass
  · exact b4n5Pass
  · exact b4n6Pass
  · exact b4n7Pass
  · exact b4n8Pass
#print axioms shape4
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
