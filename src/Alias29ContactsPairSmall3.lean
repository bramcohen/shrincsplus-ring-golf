import Alias29ContactsPairSmall3W0
import Alias29ContactsPairSmall3W1
import Alias29ContactsPairSmall3W2
import Alias29ContactsPairRegistryEq
import Alias29ContactsPairTapeMemo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Capped
open RapidRank _root_.Alias29.PairLite
theorem checkedSmall3 (k : Fin 3) : Checked k 3 false := by
  apply resultChecked registered registered_ok 3 8 k false
  rw [←Tape.smallTotalEq]
  fin_cases k
  · exact Tape.calc3W0
  · exact Tape.calc3W1
  · exact Tape.calc3W2
#print axioms checkedSmall3
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Capped
