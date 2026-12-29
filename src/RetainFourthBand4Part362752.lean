import RetainColumnParts2752
import RetainFourthData62752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def part4_4_3 : Batch Output := [
]

theorem verify4_4_3 :
    Lookup.part book4 16 4 6 (side 4 3) full4 = part4_4_3 := by
  decide +kernel

theorem side4_4_3 : slice 16 4 6 (side 4 3) full4 = part4_4_3 := by
  rw [← Lookup.part_eq book4]
  exact verify4_4_3

end RetainPacked2752.Check6
