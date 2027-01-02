import Uniform2752InteriorBandSieveBinsRect

/-! `bins(5)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 5`. -/

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRowsCached 5

open scoped FastLit in
noncomputable def packedWeights : List Nat := eval% weights 5

theorem packedWeights_eq : packedWeights = weights 5 := by
  decide +kernel

theorem checkRect (eta mBlock colBlock : Nat)
    (heta : eta < 3 := by decide)
    (h : cachedGoodRect 5 rows eta mBlock colBlock packedWeights = true := by decide +kernel) :
    goodRect 5 rows eta mBlock colBlock = true := by
  rw [← cachedGoodRect_eq 5 rows eta mBlock colBlock heta packedWeights packedWeights_eq]
  exact h

end Uniform2752InteriorBandSieveBinsData5
