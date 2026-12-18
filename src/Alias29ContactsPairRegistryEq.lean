import Alias29ContactsPairRegistry
import Alias29ContactsPairGatherLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open _root_.Alias29.PairLite
theorem registered_ok : Complete registered := by
  intro a e l h i o
  fin_cases a
  · exact block0_ok e l h i o
  · exact block1_ok e l h i o
  · exact block2_ok e l h i o
  · exact block3_ok e l h i o
  · exact block4_ok e l h i o
  · exact block5_ok e l h i o
#print axioms registered_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
