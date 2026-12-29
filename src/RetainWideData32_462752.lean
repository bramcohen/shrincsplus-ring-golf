import RetainWideFresh32_462752
import RetainColumnBands2752
import RetainWideBlock32_4062752
import RetainWideBlock32_4162752
import RetainWideBlock32_4262752
import RetainWideBlock32_4362752
import RetainWideBlock32_4462752
import RetainWideBlock32_4562752
import RetainWideBlock32_4662752

namespace RetainPacked2752.Width32Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def inputs4 : Batch Column :=
  reduced4_0 ++ reduced4_1 ++ reduced4_2 ++ reduced4_3 ++ reduced4_4 ++ reduced4_5 ++ reduced4_6

def full4 := inputs4 ++ RetainBatch2752.scale (multiplier 32 6 4) fresh4

def band4 (lo hi : Nat) := Products.slice 32 4 6 (interval lo hi) full4

theorem range4 : (full4.filter fun x => interval 0 6 x.1) = full4 := by
  decide +kernel

theorem whole4 : band4 0 6 = radix stateIndex 27 (cachedRows 32 4 6 full4) := by
  rw [band4, Products.slice, range4]

end RetainPacked2752.Width32Q6
