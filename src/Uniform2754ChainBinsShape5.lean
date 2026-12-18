import Uniform2754ChainBinsB5N0
import Uniform2754ChainBinsB5N1
import Uniform2754ChainBinsB5N2
import Uniform2754ChainBinsB5N3
import Uniform2754ChainBinsB5N4
import Uniform2754ChainBinsB5N5
import Uniform2754ChainBinsB5N6
import Uniform2754ChainBinsB5N7
import Uniform2754ChainBinsB5N8
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits
set_option maxHeartbeats 220000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 2100000
theorem shape5 : Uniform2754.Small.Digits.RowShape 5 := by
  apply rowShape
  intro n hn
  interval_cases n
  · exact b5n0Pass
  · exact b5n1Pass
  · exact b5n2Pass
  · exact b5n3Pass
  · exact b5n4Pass
  · exact b5n5Pass
  · exact b5n6Pass
  · exact b5n7Pass
  · exact b5n8Pass
#print axioms shape5
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
