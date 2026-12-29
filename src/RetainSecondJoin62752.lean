import RetainSecond62752
import RetainFresh62752
import RetainColumnBands2752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxRecDepth 48000
set_option maxHeartbeats 10000000

def full2 := secondInputs ++ RetainBatch2752.scale (multiplier 16 6 2) fresh2

def band2 (lo hi : Nat) := Products.slice 16 2 6 (interval lo hi) full2

theorem in_range : (full2.filter fun x => interval 0 6 x.1) = full2 := by
  decide +kernel

theorem whole2 : band2 0 6 = radix stateIndex 27 (cachedRows 16 2 6 full2) := by
  rw [band2, Products.slice, in_range]

end RetainPacked2752.Check6
