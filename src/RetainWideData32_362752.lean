import RetainWideFresh32_362752
import RetainColumnBands2752
import RetainWideBlock32_3062752
import RetainWideBlock32_3162752
import RetainWideBlock32_3262752
import RetainWideBlock32_3362752
import RetainWideBlock32_3462752
import RetainWideBlock32_3562752
import RetainWideBlock32_3662752

namespace RetainPacked2752.Width32Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def inputs3 : Batch Column :=
  reduced3_0 ++ reduced3_1 ++ reduced3_2 ++ reduced3_3 ++ reduced3_4 ++ reduced3_5 ++ reduced3_6

def full3 := inputs3 ++ RetainBatch2752.scale (multiplier 32 6 3) fresh3

def band3 (lo hi : Nat) := Products.slice 32 3 6 (interval lo hi) full3

theorem range3 : (full3.filter fun x => interval 0 6 x.1) = full3 := by
  decide +kernel

theorem whole3 : band3 0 6 = radix stateIndex 27 (cachedRows 32 3 6 full3) := by
  rw [band3, Products.slice, range3]

end RetainPacked2752.Width32Q6
