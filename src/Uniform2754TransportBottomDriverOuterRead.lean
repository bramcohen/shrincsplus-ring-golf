import Alias29ColumnSplit
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open ShrincsGolf _root_.Alias29.Contest
open scoped Classical
set_option maxRecDepth 1200
set_option maxHeartbeats 85000

theorem value (D : Finset Query) (x : ↥D → BitVec 256) (j : ↥D) : extend D ∅ x j.val = x j := by
  simp [extend,j.property]
#print axioms value
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
