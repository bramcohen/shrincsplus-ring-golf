import RetainSplit2752
import RetainWideBand32_3062752

namespace RetainPacked2752.Width32Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def block4_0_0 : Batch Column := [
]

theorem block4_0_0_eq : Encodes 32 4 6 targets3_0 block4_0_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

def reduced4_0 : Batch Column := block4_0_0

theorem encoded4_0 : Encodes 32 4 6 targets3_0 reduced4_0 :=
  block4_0_0_eq

end RetainPacked2752.Width32Q6
