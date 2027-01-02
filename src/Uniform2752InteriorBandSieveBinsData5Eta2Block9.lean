import Uniform2752InteriorBandSieveBinsData5Rows
import Uniform2752InteriorBandSieveBinsRect

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rect2_9_0 : goodRect 5 rows 2 9 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 9 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_9_1 : goodRect 5 rows 2 9 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 9 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_9_2 : goodRect 5 rows 2 9 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 9 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_10_0 : goodRect 5 rows 2 10 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 10 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_10_1 : goodRect 5 rows 2 10 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 10 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_10_2 : goodRect 5 rows 2 10 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 10 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_11_0 : goodRect 5 rows 2 11 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 11 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_11_1 : goodRect 5 rows 2 11 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 11 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect2_11_2 : goodRect 5 rows 2 11 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 2 11 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

end Uniform2752InteriorBandSieveBinsData5
