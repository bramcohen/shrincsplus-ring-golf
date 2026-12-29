import RetainSplit2752
import RetainFifthBand062752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

/-- 0 states, 0 contributions. -/
def block6_0_0 : Batch Column := [
]

theorem block6_0_0_ok : Encodes 16 6 6 targets5_0 block6_0_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

def reduced6_0 : Batch Column := block6_0_0

theorem encoded6_0 : Encodes 16 6 6 targets5_0 reduced6_0 :=
  block6_0_0_ok

end RetainPacked2752.Check6
