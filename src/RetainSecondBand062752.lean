import RetainSecondJoin62752
import RetainShared2752
import RetainRank0002752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

def book0 := (Lookup.Degree0From0To0.insert Lookup.empty)
def targets0 : Batch Output := [
]

theorem verify0 : Lookup.part book0 16 2 6 (interval 0 0) full2 = targets0 := by
  decide +kernel

theorem targets0_eq : band2 0 0 = targets0 := by
  rw [band2, ← Lookup.part_eq book0]
  exact verify0

end RetainPacked2752.Check6
