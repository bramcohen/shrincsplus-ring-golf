import RetainSplit2752
import RetainThirdBand062752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

/-- 0 states, 0 contributions. -/
def block4_0_0 : Batch Column := [
]

theorem block4_0_0_ok : Encodes 16 4 6 targets3_0 block4_0_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

def reduced4_0 : Batch Column := block4_0_0

theorem encoded4_0 : Encodes 16 4 6 targets3_0 reduced4_0 :=
  block4_0_0_ok

end RetainPacked2752.Check6
