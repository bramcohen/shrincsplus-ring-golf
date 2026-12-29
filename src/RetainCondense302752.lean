import RetainCondense2752
import RetainSecondBand062752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

/-- 0 states, 0 ordinary contributions, 0 distinct columns. -/
def reduced3_0 : Batch Column := [
]

theorem encoded3_0 : Encodes 16 3 6 targets0 reduced3_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

end RetainPacked2752.Check6
