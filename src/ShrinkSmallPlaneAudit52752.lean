import Uniform2754ChainBinsPlane5
import ShrinkSmallPlane2752
open Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
set_option maxHeartbeats 90000000
namespace Uniform2754.Small.Packed.Dense.Trial5
set_option maxRecDepth 24000
def data : ℕ → ℕ → ℕ
  | 0, 0 => eval% packedPlane 16 8 9 0 0
  | 0, 1 => eval% packedPlane 16 8 9 0 1
  | 0, 2 => eval% packedPlane 16 8 9 0 2
  | 0, 3 => eval% packedPlane 16 8 9 0 3
  | 0, 4 => eval% packedPlane 16 8 9 0 4
  | 0, 5 => eval% packedPlane 16 8 9 0 5
  | 0, 6 => eval% packedPlane 16 8 9 0 6
  | 0, 7 => eval% packedPlane 16 8 9 0 7
  | 0, 8 => eval% packedPlane 16 8 9 0 8
  | 1, 0 => eval% packedPlane 16 8 9 1 0
  | 1, 1 => eval% packedPlane 16 8 9 1 1
  | 1, 2 => eval% packedPlane 16 8 9 1 2
  | 1, 3 => eval% packedPlane 16 8 9 1 3
  | 1, 4 => eval% packedPlane 16 8 9 1 4
  | 1, 5 => eval% packedPlane 16 8 9 1 5
  | 1, 6 => eval% packedPlane 16 8 9 1 6
  | 1, 7 => eval% packedPlane 16 8 9 1 7
  | 1, 8 => eval% packedPlane 16 8 9 1 8
  | 2, 0 => eval% packedPlane 16 8 9 2 0
  | 2, 1 => eval% packedPlane 16 8 9 2 1
  | 2, 2 => eval% packedPlane 16 8 9 2 2
  | 2, 3 => eval% packedPlane 16 8 9 2 3
  | 2, 4 => eval% packedPlane 16 8 9 2 4
  | 2, 5 => eval% packedPlane 16 8 9 2 5
  | 2, 6 => eval% packedPlane 16 8 9 2 6
  | 2, 7 => eval% packedPlane 16 8 9 2 7
  | 2, 8 => eval% packedPlane 16 8 9 2 8
  | 3, 0 => eval% packedPlane 16 8 9 3 0
  | 3, 1 => eval% packedPlane 16 8 9 3 1
  | 3, 2 => eval% packedPlane 16 8 9 3 2
  | 3, 3 => eval% packedPlane 16 8 9 3 3
  | 3, 4 => eval% packedPlane 16 8 9 3 4
  | 3, 5 => eval% packedPlane 16 8 9 3 5
  | 3, 6 => eval% packedPlane 16 8 9 3 6
  | 3, 7 => eval% packedPlane 16 8 9 3 7
  | 3, 8 => eval% packedPlane 16 8 9 3 8
  | 4, 0 => eval% packedPlane 16 8 9 4 0
  | 4, 1 => eval% packedPlane 16 8 9 4 1
  | 4, 2 => eval% packedPlane 16 8 9 4 2
  | 4, 3 => eval% packedPlane 16 8 9 4 3
  | 4, 4 => eval% packedPlane 16 8 9 4 4
  | 4, 5 => eval% packedPlane 16 8 9 4 5
  | 4, 6 => eval% packedPlane 16 8 9 4 6
  | 4, 7 => eval% packedPlane 16 8 9 4 7
  | 4, 8 => eval% packedPlane 16 8 9 4 8
  | 5, 0 => eval% packedPlane 16 8 9 5 0
  | 5, 1 => eval% packedPlane 16 8 9 5 1
  | 5, 2 => eval% packedPlane 16 8 9 5 2
  | 5, 3 => eval% packedPlane 16 8 9 5 3
  | 5, 4 => eval% packedPlane 16 8 9 5 4
  | 5, 5 => eval% packedPlane 16 8 9 5 5
  | 5, 6 => eval% packedPlane 16 8 9 5 6
  | 5, 7 => eval% packedPlane 16 8 9 5 7
  | 5, 8 => eval% packedPlane 16 8 9 5 8
  | 6, 0 => eval% packedPlane 16 8 9 6 0
  | 6, 1 => eval% packedPlane 16 8 9 6 1
  | 6, 2 => eval% packedPlane 16 8 9 6 2
  | 6, 3 => eval% packedPlane 16 8 9 6 3
  | 6, 4 => eval% packedPlane 16 8 9 6 4
  | 6, 5 => eval% packedPlane 16 8 9 6 5
  | 6, 6 => eval% packedPlane 16 8 9 6 6
  | 6, 8 => eval% packedPlane 16 8 9 6 8
  | 7, 0 => eval% packedPlane 16 8 9 7 0
  | 7, 1 => eval% packedPlane 16 8 9 7 1
  | 7, 2 => eval% packedPlane 16 8 9 7 2
  | 7, 3 => eval% packedPlane 16 8 9 7 3
  | 7, 4 => eval% packedPlane 16 8 9 7 4
  | 7, 5 => eval% packedPlane 16 8 9 7 5
  | 7, 8 => eval% packedPlane 16 8 9 7 8
  | 8, 0 => eval% packedPlane 16 8 9 8 0
  | 8, 1 => eval% packedPlane 16 8 9 8 1
  | 8, 2 => eval% packedPlane 16 8 9 8 2
  | 8, 3 => eval% packedPlane 16 8 9 8 3
  | 8, 4 => eval% packedPlane 16 8 9 8 4
  | 8, 5 => eval% packedPlane 16 8 9 8 5
  | 8, 6 => eval% packedPlane 16 8 9 8 6
  | 8, 7 => eval% packedPlane 16 8 9 8 7
  | 8, 8 => eval% packedPlane 16 8 9 8 8
  | _, _ => 0
end Uniform2754.Small.Packed.Dense.Trial5

namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxRecDepth 32000
theorem samePlane5 : Dense.Trial5.data = Dense.S5.data := rfl
theorem trialPlane5 : checkedPlane 5 Dense.Trial5.data = true := by
  rw [samePlane5]
  exact plane5
#print axioms samePlane5
#print axioms trialPlane5
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
