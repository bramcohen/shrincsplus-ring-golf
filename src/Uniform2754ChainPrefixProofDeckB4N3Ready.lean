-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N3E0X0
import Uniform2754ChainPrefixProofDeckB4N3E0X2
import Uniform2754ChainPrefixProofDeckB4N3E1X0
import Uniform2754ChainPrefixProofDeckB4N3E1X2
import Uniform2754ChainPrefixProofDeckB4N3E2X1
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N3
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
theorem checked : Agrees table 3 16 2 := by
  intro e l h
  have he : e≤3 := by omega
  change Correct e l
  interval_cases e
  · have hl : l≤3 := by omega
    interval_cases l
    · exact cell0x0
    · exact cell0x1
    · exact cell0x2
    · exact cell0x3
  · have hl : l≤2 := by omega
    interval_cases l
    · exact cell1x0
    · exact cell1x1
    · exact cell1x2
  · have hl : l≤1 := by omega
    interval_cases l
    · exact cell2x0
    · exact cell2x1
  · have hl : l≤0 := by omega
    interval_cases l
    · exact cell3x0
#print axioms checked
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N3
