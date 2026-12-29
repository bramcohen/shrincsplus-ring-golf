import RetainBands2752
import RetainStart6012752
import RetainStart6222752
import RetainStart6332752
import RetainStart6442752
import RetainStart6552752
import RetainStart6662752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def checked : Batch Output := exactRows01 ++ exactRows22 ++ exactRows33 ++ exactRows44 ++ exactRows55 ++ exactRows66

theorem checked_eq (F : Output → Nat) :
    value F (common s6 2) = value F checked := by
  rw [first_eq]
  change value F (band 16 1 6 0 6 b6) = _
  rw [join_band F 16 1 6 0 5 6 (by decide) (by decide) b6, append_eq]
  rw [join_band F 16 1 6 0 4 5 (by decide) (by decide) b6, append_eq]
  rw [join_band F 16 1 6 0 3 4 (by decide) (by decide) b6, append_eq]
  rw [join_band F 16 1 6 0 2 3 (by decide) (by decide) b6, append_eq]
  rw [join_band F 16 1 6 0 1 2 (by decide) (by decide) b6, append_eq]
  have e01 : band 16 1 6 0 1 b6 = exactRows01 := rows01
  have e22 : band 16 1 6 2 2 b6 = exactRows22 := rows22
  have e33 : band 16 1 6 3 3 b6 = exactRows33 := rows33
  have e44 : band 16 1 6 4 4 b6 = exactRows44 := by rw [reduced_eq]; exact rows44
  have e55 : band 16 1 6 5 5 b6 = exactRows55 := by rw [reduced_eq]; exact rows55
  have e66 : band 16 1 6 6 6 b6 = exactRows66 := by rw [reduced_eq]; exact rows66
  simp only [checked, append_eq, e01, e22, e33, e44, e55, e66, Nat.add_assoc]

end RetainPacked2752.Check6
