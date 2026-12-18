import Alias29ContactsPairSmall4W0
import Alias29ContactsPairSmall4W1
import Alias29ContactsPairSmall4W2
import Alias29ContactsPairRegistryEq
import Alias29ContactsPairTapeMemo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Capped
open RapidRank _root_.Alias29.PairLite
theorem checkedSmall4 (k : Fin 3) : Checked k 4 false := by
  apply resultChecked registered registered_ok 4 8 k false
  rw [←Tape.smallTotalEq]
  fin_cases k
  · exact Tape.calc4W0
  · exact Tape.calc4W1
  · exact Tape.calc4W2
#print axioms checkedSmall4
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Capped
