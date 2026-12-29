import RetainColumnParts2752
import RetainFifthData62752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def part5_4_3 : Batch Output := [
]

theorem verify5_4_3 :
    Lookup.part book4 16 5 6 (side 4 3) full5 = part5_4_3 := by
  decide +kernel

theorem side5_4_3 : slice 16 5 6 (side 4 3) full5 = part5_4_3 := by
  rw [← Lookup.part_eq book4]
  exact verify5_4_3

end RetainPacked2752.Check6
