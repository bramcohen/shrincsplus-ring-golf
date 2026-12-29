import RetainColumnParts2752
import RetainSixthData62752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def part6_4_3 : Batch Output := [
]

theorem verify6_4_3 :
    Lookup.part book4 16 6 6 (side 4 3) full6 = part6_4_3 := by
  decide +kernel

theorem side6_4_3 : slice 16 6 6 (side 4 3) full6 = part6_4_3 := by
  rw [← Lookup.part_eq book4]
  exact verify6_4_3

end RetainPacked2752.Check6
