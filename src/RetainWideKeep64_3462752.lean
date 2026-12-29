import RetainWideSeed6462752
import RetainStartParts2752

namespace RetainPacked2752.Width64Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def keep3_4 : Batch Output := [
]

theorem keep3_4_eq : keepBand 64 6 3 4 4 reduced = keep3_4 := by
  decide +kernel

end RetainPacked2752.Width64Q6
