import Uniform2754ChainBinsPlane4
import ShrinkSmallPlane2752
open Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
set_option maxHeartbeats 90000000
namespace Uniform2754.Small.Packed.Dense.Trial4
set_option maxRecDepth 24000
def data : ℕ → ℕ → ℕ
  | 0, 0 => eval% packedPlane 16 2 10 0 0
  | 0, 1 => eval% packedPlane 16 2 10 0 1
  | 0, 2 => eval% packedPlane 16 2 10 0 2
  | 0, 3 => eval% packedPlane 16 2 10 0 3
  | 0, 4 => eval% packedPlane 16 2 10 0 4
  | 0, 5 => eval% packedPlane 16 2 10 0 5
  | 0, 6 => eval% packedPlane 16 2 10 0 6
  | 0, 7 => eval% packedPlane 16 2 10 0 7
  | 0, 8 => eval% packedPlane 16 2 10 0 8
  | 0, 9 => eval% packedPlane 16 2 10 0 9
  | 1, 0 => eval% packedPlane 16 2 10 1 0
  | 1, 1 => eval% packedPlane 16 2 10 1 1
  | 1, 2 => eval% packedPlane 16 2 10 1 2
  | 1, 3 => eval% packedPlane 16 2 10 1 3
  | 1, 4 => eval% packedPlane 16 2 10 1 4
  | 1, 5 => eval% packedPlane 16 2 10 1 5
  | 1, 6 => eval% packedPlane 16 2 10 1 6
  | 1, 7 => eval% packedPlane 16 2 10 1 7
  | 1, 8 => eval% packedPlane 16 2 10 1 8
  | 1, 9 => eval% packedPlane 16 2 10 1 9
  | 2, 0 => eval% packedPlane 16 2 10 2 0
  | 2, 1 => eval% packedPlane 16 2 10 2 1
  | 2, 2 => eval% packedPlane 16 2 10 2 2
  | 2, 3 => eval% packedPlane 16 2 10 2 3
  | 2, 4 => eval% packedPlane 16 2 10 2 4
  | 2, 5 => eval% packedPlane 16 2 10 2 5
  | 2, 6 => eval% packedPlane 16 2 10 2 6
  | 2, 7 => eval% packedPlane 16 2 10 2 7
  | 2, 8 => eval% packedPlane 16 2 10 2 8
  | 2, 9 => eval% packedPlane 16 2 10 2 9
  | 3, 0 => eval% packedPlane 16 2 10 3 0
  | 3, 1 => eval% packedPlane 16 2 10 3 1
  | 3, 2 => eval% packedPlane 16 2 10 3 2
  | 3, 3 => eval% packedPlane 16 2 10 3 3
  | 3, 4 => eval% packedPlane 16 2 10 3 4
  | 3, 5 => eval% packedPlane 16 2 10 3 5
  | 3, 6 => eval% packedPlane 16 2 10 3 6
  | 3, 7 => eval% packedPlane 16 2 10 3 7
  | 3, 8 => eval% packedPlane 16 2 10 3 8
  | 3, 9 => eval% packedPlane 16 2 10 3 9
  | 4, 0 => eval% packedPlane 16 2 10 4 0
  | 4, 1 => eval% packedPlane 16 2 10 4 1
  | 4, 2 => eval% packedPlane 16 2 10 4 2
  | 4, 3 => eval% packedPlane 16 2 10 4 3
  | 4, 4 => eval% packedPlane 16 2 10 4 4
  | 4, 5 => eval% packedPlane 16 2 10 4 5
  | 4, 6 => eval% packedPlane 16 2 10 4 6
  | 4, 7 => eval% packedPlane 16 2 10 4 7
  | 4, 8 => eval% packedPlane 16 2 10 4 8
  | 4, 9 => eval% packedPlane 16 2 10 4 9
  | 5, 0 => eval% packedPlane 16 2 10 5 0
  | 5, 1 => eval% packedPlane 16 2 10 5 1
  | 5, 2 => eval% packedPlane 16 2 10 5 2
  | 5, 3 => eval% packedPlane 16 2 10 5 3
  | 5, 4 => eval% packedPlane 16 2 10 5 4
  | 5, 5 => eval% packedPlane 16 2 10 5 5
  | 5, 6 => eval% packedPlane 16 2 10 5 6
  | 5, 7 => eval% packedPlane 16 2 10 5 7
  | 5, 9 => eval% packedPlane 16 2 10 5 9
  | 6, 0 => eval% packedPlane 16 2 10 6 0
  | 6, 1 => eval% packedPlane 16 2 10 6 1
  | 6, 2 => eval% packedPlane 16 2 10 6 2
  | 6, 3 => eval% packedPlane 16 2 10 6 3
  | 6, 4 => eval% packedPlane 16 2 10 6 4
  | 6, 5 => eval% packedPlane 16 2 10 6 5
  | 6, 6 => eval% packedPlane 16 2 10 6 6
  | 6, 9 => eval% packedPlane 16 2 10 6 9
  | 7, 0 => eval% packedPlane 16 2 10 7 0
  | 7, 1 => eval% packedPlane 16 2 10 7 1
  | 7, 2 => eval% packedPlane 16 2 10 7 2
  | 7, 3 => eval% packedPlane 16 2 10 7 3
  | 7, 4 => eval% packedPlane 16 2 10 7 4
  | 7, 5 => eval% packedPlane 16 2 10 7 5
  | 7, 9 => eval% packedPlane 16 2 10 7 9
  | 8, 0 => eval% packedPlane 16 2 10 8 0
  | 8, 1 => eval% packedPlane 16 2 10 8 1
  | 8, 2 => eval% packedPlane 16 2 10 8 2
  | 8, 3 => eval% packedPlane 16 2 10 8 3
  | 8, 4 => eval% packedPlane 16 2 10 8 4
  | 8, 9 => eval% packedPlane 16 2 10 8 9
  | 9, 0 => eval% packedPlane 16 2 10 9 0
  | 9, 1 => eval% packedPlane 16 2 10 9 1
  | 9, 2 => eval% packedPlane 16 2 10 9 2
  | 9, 3 => eval% packedPlane 16 2 10 9 3
  | 9, 4 => eval% packedPlane 16 2 10 9 4
  | 9, 5 => eval% packedPlane 16 2 10 9 5
  | 9, 6 => eval% packedPlane 16 2 10 9 6
  | 9, 7 => eval% packedPlane 16 2 10 9 7
  | 9, 8 => eval% packedPlane 16 2 10 9 8
  | 9, 9 => eval% packedPlane 16 2 10 9 9
  | _, _ => 0
end Uniform2754.Small.Packed.Dense.Trial4

namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxRecDepth 32000
theorem samePlane4 : Dense.Trial4.data = Dense.S4.data := rfl
theorem trialPlane4 : checkedPlane 4 Dense.Trial4.data = true := by
  rw [samePlane4]
  exact plane4
#print axioms samePlane4
#print axioms trialPlane4
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
