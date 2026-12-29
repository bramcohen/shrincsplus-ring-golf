import RetainSixthData62752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def targets6_0 : Batch Output := [
]

theorem verify6_0 :
    Lookup.part book0 16 6 6 (interval 0 0) full6 = targets6_0 := by
  decide +kernel

theorem targets6_0_eq : band6 0 0 = targets6_0 := by
  rw [band6, ← Lookup.part_eq book0]
  exact verify6_0

end RetainPacked2752.Check6
