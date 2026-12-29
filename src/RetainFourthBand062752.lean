import RetainFourthData62752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def targets4_0 : Batch Output := [
]

theorem verify4_0 :
    Lookup.part book0 16 4 6 (interval 0 0) full4 = targets4_0 := by
  decide +kernel

theorem targets4_0_eq : band4 0 0 = targets4_0 := by
  rw [band4, ← Lookup.part_eq book0]
  exact verify4_0

end RetainPacked2752.Check6
