import RetainSplit2752
import RetainFourthBand062752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

/-- 0 states, 0 contributions. -/
def block5_0_0 : Batch Column := [
]

theorem block5_0_0_ok : Encodes 16 5 6 targets4_0 block5_0_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

def reduced5_0 : Batch Column := block5_0_0

theorem encoded5_0 : Encodes 16 5 6 targets4_0 reduced5_0 :=
  block5_0_0_ok

end RetainPacked2752.Check6
