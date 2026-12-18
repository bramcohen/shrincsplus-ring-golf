-- LowDeck
import Uniform2754ChainPrefixProofDeckB5N6E0X0
import Uniform2754ChainPrefixProofDeckB5N6E0X2
import Uniform2754ChainPrefixProofDeckB5N6E0X4
import Uniform2754ChainPrefixProofDeckB5N6E0X6
import Uniform2754ChainPrefixProofDeckB5N6E1X1
import Uniform2754ChainPrefixProofDeckB5N6E1X3
import Uniform2754ChainPrefixProofDeckB5N6E1X5
import Uniform2754ChainPrefixProofDeckB5N6E2X1
import Uniform2754ChainPrefixProofDeckB5N6E2X3
import Uniform2754ChainPrefixProofDeckB5N6E3X0
import Uniform2754ChainPrefixProofDeckB5N6E3X2
import Uniform2754ChainPrefixProofDeckB5N6E4X0
import Uniform2754ChainPrefixProofDeckB5N6E4X2
import Uniform2754ChainPrefixProofDeckB5N6E5X1
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block5N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
theorem checked : Agrees table 6 16 8 := by
  intro e l h
  have he : e≤6 := by omega
  change Correct e l
  interval_cases e
  · have hl : l≤6 := by omega
    interval_cases l
    · exact cell0x0
    · exact cell0x1
    · exact cell0x2
    · exact cell0x3
    · exact cell0x4
    · exact cell0x5
    · exact cell0x6
  · have hl : l≤5 := by omega
    interval_cases l
    · exact cell1x0
    · exact cell1x1
    · exact cell1x2
    · exact cell1x3
    · exact cell1x4
    · exact cell1x5
  · have hl : l≤4 := by omega
    interval_cases l
    · exact cell2x0
    · exact cell2x1
    · exact cell2x2
    · exact cell2x3
    · exact cell2x4
  · have hl : l≤3 := by omega
    interval_cases l
    · exact cell3x0
    · exact cell3x1
    · exact cell3x2
    · exact cell3x3
  · have hl : l≤2 := by omega
    interval_cases l
    · exact cell4x0
    · exact cell4x1
    · exact cell4x2
  · have hl : l≤1 := by omega
    interval_cases l
    · exact cell5x0
    · exact cell5x1
  · have hl : l≤0 := by omega
    interval_cases l
    · exact cell6x0
#print axioms checked
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block5N6
