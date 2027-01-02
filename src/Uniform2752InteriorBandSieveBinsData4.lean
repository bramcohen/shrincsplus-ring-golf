import Uniform2752InteriorBandSieveBinsTab

/-! `bins(4)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 4`. -/

namespace Uniform2752InteriorBandSieveBinsData4
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRowsCached 4

open scoped FastLit in
private noncomputable def packedWeights : List Nat := eval% weights 4

theorem rows_good : good 4 rows := good_cached_of_9 4 rows packedWeights
end Uniform2752InteriorBandSieveBinsData4
