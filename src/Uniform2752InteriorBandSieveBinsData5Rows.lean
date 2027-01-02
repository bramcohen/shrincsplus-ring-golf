import Uniform2752InteriorBandSieveBinsTab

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

end Uniform2752InteriorBandSieveBinsData5
