import RetainWideSeed3262752
import RetainStartParts2752

namespace RetainPacked2752.Width32Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def keep4_5 : Batch Output := [
]

theorem keep4_5_eq : keepBand 32 6 4 5 5 reduced = keep4_5 := by
  decide +kernel

end RetainPacked2752.Width32Q6
