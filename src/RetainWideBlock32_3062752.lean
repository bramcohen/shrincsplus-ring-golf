import RetainSplit2752
import RetainWideBand32_2062752

namespace RetainPacked2752.Width32Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def block3_0_0 : Batch Column := [
]

theorem block3_0_0_eq : Encodes 32 3 6 targets2_0 block3_0_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

def reduced3_0 : Batch Column := block3_0_0

theorem encoded3_0 : Encodes 32 3 6 targets2_0 reduced3_0 :=
  block3_0_0_eq

end RetainPacked2752.Width32Q6
