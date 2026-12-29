import RetainWideStart32_0162752
import RetainWideStart32_2262752
import RetainWideStart32_3362752
import RetainWideStart32_4462752
import RetainWideStart32_5562752
import RetainWideStart32_6662752

namespace RetainPacked2752.Width32Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def checked : Batch Output := rows01 ++ rows22 ++ rows33 ++ rows44 ++ rows55 ++ rows66

theorem checked_eq (F : Output → Nat) :
    value F (common config6 2) = value F checked := by
  rw [first_eq, firstRows_eq]
  change value F (band 32 1 6 0 6 reduced) = _
  rw [join_band F 32 1 6 0 5 6 (by decide) (by decide) reduced, append_eq]
  rw [join_band F 32 1 6 0 4 5 (by decide) (by decide) reduced, append_eq]
  rw [join_band F 32 1 6 0 3 4 (by decide) (by decide) reduced, append_eq]
  rw [join_band F 32 1 6 0 2 3 (by decide) (by decide) reduced, append_eq]
  rw [join_band F 32 1 6 0 1 2 (by decide) (by decide) reduced, append_eq]
  simp only [checked, append_eq, Nat.reduceAdd, rows01_eq, rows22_eq, rows33_eq, rows44_eq, rows55_eq, rows66_eq, Nat.add_assoc]

end RetainPacked2752.Width32Q6
