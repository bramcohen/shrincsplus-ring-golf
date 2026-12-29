import RetainWideSeed6462752
import RetainStartParts2752

namespace RetainPacked2752.Width64Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def keep3_5 : Batch Output := [
]

theorem keep3_5_eq : keepBand 64 6 3 5 5 reduced = keep3_5 := by
  decide +kernel

end RetainPacked2752.Width64Q6
