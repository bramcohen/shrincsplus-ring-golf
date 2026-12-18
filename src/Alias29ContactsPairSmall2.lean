import Alias29ContactsPairSmall2W0
import Alias29ContactsPairSmall2W1
import Alias29ContactsPairSmall2W2
import Alias29ContactsPairRegistryEq
import Alias29ContactsPairTapeMemo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Capped
open RapidRank _root_.Alias29.PairLite
theorem checkedSmall2 (k : Fin 3) : Checked k 2 false := by
  apply resultChecked registered registered_ok 2 8 k false
  rw [←Tape.smallTotalEq]
  fin_cases k
  · exact Tape.calc2W0
  · exact Tape.calc2W1
  · exact Tape.calc2W2
#print axioms checkedSmall2
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Capped
