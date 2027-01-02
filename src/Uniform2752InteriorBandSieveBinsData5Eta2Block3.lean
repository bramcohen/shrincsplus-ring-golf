import Uniform2752InteriorBandSieveBinsData5Rows
import Uniform2752InteriorBandSieveBinsRect

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rect2_3_0 : goodRect 5 rows 2 3 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 3 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_3_1 : goodRect 5 rows 2 3 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 3 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_3_2 : goodRect 5 rows 2 3 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 3 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_4_0 : goodRect 5 rows 2 4 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 4 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_4_1 : goodRect 5 rows 2 4 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 4 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_4_2 : goodRect 5 rows 2 4 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 4 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_5_0 : goodRect 5 rows 2 5 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 5 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_5_1 : goodRect 5 rows 2 5 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 5 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_5_2 : goodRect 5 rows 2 5 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 5 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

end Uniform2752InteriorBandSieveBinsData5
