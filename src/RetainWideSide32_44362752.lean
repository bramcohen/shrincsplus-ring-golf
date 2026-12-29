import RetainColumnParts2752
import RetainWideData32_462752
import RetainSecondBand462752

namespace RetainPacked2752.Width32Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def part4_4_3 : Batch Output := [
]

theorem part4_4_3_eq : slice 32 4 6 (side 4 3) full4 = part4_4_3 := by
  rw [← Lookup.part_eq Check6.book4]
  decide +kernel

end RetainPacked2752.Width32Q6
