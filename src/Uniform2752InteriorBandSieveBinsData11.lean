import Uniform2752InteriorBandSieveBinsTab

/-! `bins(11)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 11`. -/

namespace Uniform2752InteriorBandSieveBinsData11
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRowsCached 11

open scoped FastLit in
private noncomputable def packedWeights : List Nat := eval% weights 11

theorem rows_good : good 11 rows := good_cached_of_9 11 rows packedWeights
end Uniform2752InteriorBandSieveBinsData11
