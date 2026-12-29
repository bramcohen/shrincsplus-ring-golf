import RetainThirdData62752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def targets3_0 : Batch Output := [
]

theorem verify3_0 :
    Lookup.part book0 16 3 6 (interval 0 0) full3 = targets3_0 := by
  decide +kernel

theorem targets3_0_eq : band3 0 0 = targets3_0 := by
  rw [band3, ← Lookup.part_eq book0]
  exact verify3_0

end RetainPacked2752.Check6
