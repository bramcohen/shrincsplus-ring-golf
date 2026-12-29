import RetainFifthData62752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def targets5_0 : Batch Output := [
]

theorem verify5_0 :
    Lookup.part book0 16 5 6 (interval 0 0) full5 = targets5_0 := by
  decide +kernel

theorem targets5_0_eq : band5 0 0 = targets5_0 := by
  rw [band5, ← Lookup.part_eq book0]
  exact verify5_0

end RetainPacked2752.Check6
