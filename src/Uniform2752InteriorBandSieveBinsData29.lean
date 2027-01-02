import Uniform2752InteriorBandSieveBinsTab

/-! `bins(29)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 29`. -/

namespace Uniform2752InteriorBandSieveBinsData29
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRowsCached 29

open scoped FastLit in
private noncomputable def packedWeights : List Nat := eval% weights 29

theorem rows_good : good 29 rows := good_cached_of_9 29 rows packedWeights
end Uniform2752InteriorBandSieveBinsData29
